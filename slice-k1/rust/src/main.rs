//! K1 send chunk ensemble (`proof:c1:l0:p1`: SEND seed, SEND answer between two cuts;
//! `Lane.Enc.K1Chunk.Inst.ensemble`). The harness is slice-k3's (same backend, modes and output);
//! this one runs the K1 export. Tables: the K1 kind's entry / step / exit rows on `chain:k1`, the
//! two round-fact rows (`round:SEND answer`, `round:SEND seed`), blake2b_f, blake2b_g, xor64,
//! bytes, byte_xor (FlashVerify/Lane/Enc/K1ChunkEnsemble.lean, `ensemble_soundness`, `chunkSoundR`;
//! the export: K1ChunkExport.lean, `exported_soundness`).
//!
//! The constraints and the witness generator live entirely in the generated file `../out/k1.rs`
//! (`lake env lean --tstack=262144 tools/k1_export.lean`). This harness only reads the input, calls
//! the backend and reports.
//!
//! Usage: k1-chunk [INPUT_JSON] [MODE]
//!   INPUT_JSON  default: <repo>/fixtures/k1/input-rows.json, `{"public": [u64...], "prover": [u64...]}`
//!               (written by tools/k1_fixture.lean from fixtures/k1/payload.json): the 98 public
//!               cells (commitment 32, prompt nP, output nO, digIn 32, digOut 32) and the 391 hint
//!               cells (hint table `k1chunk`; K1-Cr layout: cut-in 190, step hints 201).
//!   MODE (at most one; default: honest prove + verify):
//!   --tamper=C,R,K       change one trace cell (component C, row R, main column K) after honest
//!                        generation, then prove and verify. Expect: reject.
//!   --wrong-pub=I        honest proof, verified against the public input with cell I + 1. Expect: reject.
//!   --prove-wrong-pub=I  honest traces, proof made and checked for the public input with cell I + 1.
//!                        Expect: reject.
//!   --stats              rows per table, no proof.
//!
//! Config = the cost test's Goldilocks / SHA-256 settings (blowup 4, 64 queries, 16-bit query PoW,
//! degree-5 extension), as slice-narrow.
extern crate alloc;

#[cfg(not(feature = "placeholder"))]
#[allow(clippy::all)]
mod generated {
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../out/k1.rs"));
}

// Compile-only stand-in (BabyBear, one hint table "memoryValues" of width 1). It lets the harness
// build before narrow.rs exists; running it fails the public-input check, by design.
#[cfg(feature = "placeholder")]
#[allow(clippy::all)]
mod generated {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../vendor/clean/backends/plonky3/tests/generated/femtocairo_flat_air.rs"
    ));
}

use clean_backend::witness_generation::Program;
use clean_backend::{prove_ensemble, verify_ensemble, StarkConfig};
use p3_challenger::{HashChallenger, SerializingChallenger64};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_fri::{FriParameters, TwoAdicFriPcs};
use p3_goldilocks::Goldilocks;
use p3_matrix::Matrix;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_sha256::Sha256;
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};
use std::process::ExitCode;
use std::time::Instant;

type Val = Goldilocks;
type Challenge = BinomialExtensionField<Val, 5>;
type ByteHash = Sha256;
type FieldHash = SerializingHasher<ByteHash>;
type MyCompress = CompressionFunctionFromHasher<ByteHash, 2, 32>;
type ValMmcs = MerkleTreeMmcs<Val, u8, FieldHash, MyCompress, 2, 32>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type Dft = Radix2DitParallel<Val>;
type Challenger = SerializingChallenger64<Val, HashChallenger<u8, ByteHash, 32>>;
type MyPcs = TwoAdicFriPcs<Val, Dft, ValMmcs, ChallengeMmcs>;
type MyConfig = StarkConfig<MyPcs, Challenge, Challenger>;

const MIN_HEIGHT: usize = 4;

fn make_config(n: usize) -> MyConfig {
    let byte_hash = ByteHash {};
    let val_mmcs = ValMmcs::new(FieldHash::new(byte_hash), MyCompress::new(byte_hash), 0);
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());
    let fri = FriParameters {
        log_blowup: 2,
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: 64,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 16,
        mmcs: challenge_mmcs,
    };
    let pcs = MyPcs::new(Dft::default(), val_mmcs, fri);
    let seed = format!("flashprove-clean/k1-chunk/v1|n={n}").into_bytes();
    MyConfig::new(pcs, Challenger::from_hasher(seed, byte_hash))
}

fn read_input(path: &str) -> Result<(Vec<Val>, Vec<Val>), String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    let j: serde_json::Value = serde_json::from_str(&text).map_err(|e| format!("{path}: {e}"))?;
    let arr = |k: &str| -> Result<Vec<Val>, String> {
        j.get(k)
            .and_then(|x| x.as_array())
            .ok_or_else(|| format!("{path}: missing list \"{k}\""))?
            .iter()
            .map(|v| v.as_u64().map(Val::from_u64).ok_or_else(|| format!("{path}: {k}: not a u64")))
            .collect()
    };
    let public = arr("public")?;
    let prover = arr("prover")?;
    let np = <generated::Ensemble as Program<Val>>::PUBLIC_INPUTS;
    let nq = <generated::Ensemble as Program<Val>>::PROVER_INPUTS;
    if public.len() != np || prover.len() != nq {
        return Err(format!("{path}: {} public / {} prover cells, program wants {np} / {nq}", public.len(), prover.len()));
    }
    Ok((public, prover))
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Honest,
    Tamper(usize, usize, usize),
    WrongPub(usize),
    ProveWrongPub(usize),
    Stats,
}

fn parse_mode(args: &[String]) -> Result<Mode, String> {
    let mut mode = Mode::Honest;
    for a in args.iter().filter(|a| a.starts_with("--")) {
        let num = |s: &str| s.parse::<usize>().map_err(|e| format!("{a}: {e}"));
        let m = if let Some(spec) = a.strip_prefix("--tamper=") {
            let v: Vec<usize> = spec.split(',').map(num).collect::<Result<_, _>>()?;
            match v[..] {
                [c, r, k] => Mode::Tamper(c, r, k),
                _ => return Err(format!("{a}: expected C,R,K")),
            }
        } else if let Some(i) = a.strip_prefix("--wrong-pub=") {
            Mode::WrongPub(num(i)?)
        } else if let Some(i) = a.strip_prefix("--prove-wrong-pub=") {
            Mode::ProveWrongPub(num(i)?)
        } else if a == "--stats" {
            Mode::Stats
        } else {
            return Err(format!("unknown option {a}"));
        };
        if mode != Mode::Honest {
            return Err("give at most one mode".into());
        }
        mode = m;
    }
    Ok(mode)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let path = args.iter().find(|a| !a.starts_with("--")).cloned().unwrap_or_else(|| {
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/k1/input-rows.json").to_string()
    });
    let mode = match parse_mode(&args) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let mode_name = match mode {
        Mode::Honest => "honest".to_string(),
        Mode::Tamper(c, r, k) => format!("tamper={c},{r},{k}"),
        Mode::WrongPub(i) => format!("wrong-pub={i}"),
        Mode::ProveWrongPub(i) => format!("prove-wrong-pub={i}"),
        Mode::Stats => "stats".to_string(),
    };

    let run = || -> Result<bool, String> {
        let (public, prover) = read_input(&path)?;
        let mut wrong = public.clone();
        let wrong_cell = match mode {
            Mode::WrongPub(i) | Mode::ProveWrongPub(i) => {
                if i >= wrong.len() {
                    return Err(format!("public cell {i} out of range ({})", wrong.len()));
                }
                wrong[i] += Val::ONE;
                Some(i)
            }
            _ => None,
        };
        eprintln!("mode {mode_name}: {} public cells, {} prover cells", public.len(), prover.len());
        let t = Instant::now();
        let witness = generated::generate(&public, &prover, MIN_HEIGHT)
            .map_err(|e| format!("witness generation failed: {e:?}"))?;
        let mut traces = witness.into_traces().map_err(|e| format!("invalid traces: {e}"))?;
        let witness_s = t.elapsed().as_secs_f64();
        let names = <generated::Ensemble as Program<Val>>::COMPONENT_NAMES;
        if mode == Mode::Stats {
            let mut out = Vec::new();
            for (c, tr) in traces.iter().enumerate() {
                let w = tr.width();
                let mut counts: std::collections::HashMap<Vec<u64>, usize> = std::collections::HashMap::new();
                for r in 0..tr.height() {
                    let row: Vec<u64> = tr.values[r * w..(r + 1) * w].iter().map(|v| v.as_canonical_u64()).collect();
                    *counts.entry(row).or_insert(0) += 1;
                }
                let top = counts.values().copied().max().unwrap_or(0);
                out.push(serde_json::json!({"component": names[c], "height": tr.height(), "width": w, "distinct_rows": counts.len(), "most_frequent_row_count": top}));
            }
            println!("{}", serde_json::json!({"mode": "stats", "tables": out}));
            return Ok(true);
        }
        let heights: Vec<usize> = traces.iter().map(|m| m.height()).collect();
        let widths: Vec<usize> = traces.iter().map(|m| m.width()).collect();
        let main_cells: usize = heights.iter().zip(&widths).map(|(h, w)| h * w).sum();
        eprintln!("witness {witness_s:.3}s, heights {heights:?} main widths {widths:?} main cells {main_cells}");
        let mut tampered = None;
        if let Mode::Tamper(c, r, k) = mode {
            let tr = traces.get_mut(c).ok_or(format!("no component {c}"))?;
            let w = tr.width();
            if r >= tr.height() || k >= w {
                return Err(format!("tamper cell ({c},{r},{k}) outside trace {}x{w}", tr.height()));
            }
            let old = tr.values[r * w + k];
            tr.values[r * w + k] += Val::ONE;
            eprintln!("tampered: component {c} ({}) row {r} main column {k}: {old} -> {}", names[c], tr.values[r * w + k]);
            tampered = Some([c, r, k]);
        }
        let statement = generated::Statement::<Val>::new(&heights, MIN_HEIGHT)
            .map_err(|e| format!("statement shape: {e:?}"))?;
        let config = make_config(1);
        let prove_public = if matches!(mode, Mode::ProveWrongPub(_)) { &wrong } else { &public };
        let t = Instant::now();
        let proved = prove_ensemble(&config, &statement, traces, prove_public);
        let prove_s = t.elapsed().as_secs_f64();
        let verify_public = if matches!(mode, Mode::WrongPub(_)) { &wrong } else { prove_public };
        let (proof_bytes, verify_s, verified, error) = match proved {
            Ok(proof) => {
                let bytes = postcard::to_allocvec(&proof).map_err(|e| format!("serialize: {e}"))?.len();
                eprintln!("prove {prove_s:.3}s, proof {bytes} bytes");
                let t = Instant::now();
                let v = verify_ensemble(&config, &statement, &proof, verify_public);
                let s = t.elapsed().as_secs_f64();
                eprintln!("verify {s:.3}s: {}", if v.is_ok() { "accepted" } else { "rejected" });
                (Some(bytes), Some(s), v.is_ok(), v.err().map(|e| format!("verify: {e:?}")))
            }
            Err(e) => (None, None, false, Some(format!("prove: {e:?}"))),
        };
        let outcome = match (proof_bytes.is_some(), verified) {
            (true, true) => "accepted by verifier",
            (true, false) => "rejected by verifier",
            (false, _) => "refused before proving (prover)",
        };
        let expect_accept = mode == Mode::Honest;
        println!(
            "{}",
            serde_json::json!({
                "mode": mode_name, "public_inputs": public.len(), "prover_inputs": prover.len(),
                "components": names, "tampered_cell": tampered, "wrong_public_cell": wrong_cell,
                "heights": heights, "main_widths": widths, "main_cells": main_cells,
                "witness_s": witness_s, "prove_s": prove_s, "verify_s": verify_s,
                "proof_bytes": proof_bytes, "verified": verified, "outcome": outcome,
                "circuit_evidence": !expect_accept && proof_bytes.is_some() && !verified,
                "error": error,
            })
        );
        Ok(verified == expect_accept)
    };

    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => {
            eprintln!("FAIL: unexpected outcome for mode {mode_name}");
            ExitCode::FAILURE
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}
