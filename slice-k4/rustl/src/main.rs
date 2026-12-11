//! K4-C: the K4 PSC-round chunk ensemble (`Lane.Layers.K4C`): prove and verify the CLean-exported
//! `K4C.Export.exported` (VM tables chain:k4:entry, chain:k4:step (one row per round),
//! chain:k4:exit on the chain `chain:k4`; the "PSC round" round-fact row; blake2b_f, xor64,
//! blake2b_g, byte_xor, bytes; `exported_soundness`). Copied from slice-cnt; the step-value and
//! extra-step modes are dropped (they need the counter step's helper layout).
//!
//! The constraints and the witness generator live entirely in the generated file `../out/cnt.rs`
//! (`lake env lean tools/cnt_fixture.lean`). This harness only reads the input, calls the backend,
//! optionally edits the traces (negatives), and reports.
//!
//! Usage: cnt-chunk [INPUT_JSON] [MODE]
//!   INPUT_JSON  default: <repo>/fixtures/cnt/input.json, `{"public": [...], "prover": [...], "n": n}`
//!               (tools/cnt_fixture.lean): commitment 32, prompt nP, output nO, digIn 32, digOut 32;
//!               the entry row's 2 hint cells (v0, 0).
//!   MODE (at most one; default: honest prove + verify; every other mode expects reject):
//!   --tamper=C,R,K       add 1 to one trace cell (component C, row R, main column K).
//!   --set=C,R,K,V        set one trace cell to V.
//!   --step-value=R,V     step row R: value cell := V, its 32 range-check bits recomputed (only
//!                        the chain can catch it).
//!   --copy-row=C,A,B     row B of component C := row A (e.g. repeat a step).
//!   --extra-step         append one honest-looking step row after the last (k = n + 1, value + 1):
//!                        a chunk over the cap; the step table grows to the next power of two.
//!   --wrong-pub=I        honest proof, verified against the public input with cell I + 1.
//!   --prove-wrong-pub=I  honest traces, proof made and checked for public cell I + 1.
//!   --stats              rows per table, no proof.
//!
//! Step row layout (component 1, width 39): en 0, k 1, v 2, z 3, inv(k) 4, inv(k-(n+1)) 5,
//! inv(k-(n+2)) 6, bits of v 7..38.
//!
//! Config = the cost test's Goldilocks / SHA-256 settings (blowup 4, 64 queries, 16-bit query PoW,
//! degree-5 extension), as slice-narrow.
extern crate alloc;

#[cfg(not(feature = "placeholder"))]
#[allow(clippy::all)]
mod generated {
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../out/k4l.rs"));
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
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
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
    let seed = format!("flashprove-clean/k4-chunk/v1|n={n}").into_bytes();
    MyConfig::new(pcs, Challenger::from_hasher(seed, byte_hash))
}

fn read_input(path: &str) -> Result<(Vec<Val>, Vec<Val>, u64), String> {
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
    let n = j.get("n").and_then(|x| x.as_u64()).ok_or_else(|| format!("{path}: missing \"n\""))?;
    Ok((public, prover, n))
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Honest,
    Tamper(usize, usize, usize),
    Set(usize, usize, usize, u64),
    CopyRow(usize, usize, usize),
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
        } else if let Some(spec) = a.strip_prefix("--set=") {
            let v: Vec<usize> = spec.split(',').map(num).collect::<Result<_, _>>()?;
            match v[..] {
                [c, r, k, x] => Mode::Set(c, r, k, x as u64),
                _ => return Err(format!("{a}: expected C,R,K,V")),
            }
        } else if let Some(spec) = a.strip_prefix("--copy-row=") {
            let v: Vec<usize> = spec.split(',').map(num).collect::<Result<_, _>>()?;
            match v[..] {
                [c, x, y] => Mode::CopyRow(c, x, y),
                _ => return Err(format!("{a}: expected C,A,B")),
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

fn edit_traces(
    traces: &mut Vec<p3_matrix::dense::RowMajorMatrix<Val>>,
    mode: Mode,
    _n: u64,
) -> Result<Option<String>, String> {
    let get = |traces: &mut Vec<p3_matrix::dense::RowMajorMatrix<Val>>, c: usize, r: usize| -> Result<(usize, usize), String> {
        let tr = traces.get(c).ok_or(format!("no component {c}"))?;
        if r >= tr.height() {
            return Err(format!("row {r} outside component {c} (height {})", tr.height()));
        }
        Ok((tr.width(), r * tr.width()))
    };
    Ok(match mode {
        Mode::Set(c, r, k, v) => {
            let (w, o) = get(traces, c, r)?;
            if k >= w {
                return Err(format!("column {k} >= width {w}"));
            }
            let old = traces[c].values[o + k];
            traces[c].values[o + k] = Val::from_u64(v);
            Some(format!("component {c} row {r} column {k}: {old} -> {v}"))
        }
        Mode::CopyRow(c, a, b) => {
            let (w, oa) = get(traces, c, a)?;
            let (_, ob) = get(traces, c, b)?;
            let src: Vec<Val> = traces[c].values[oa..oa + w].to_vec();
            traces[c].values[ob..ob + w].copy_from_slice(&src);
            Some(format!("component {c}: row {b} := row {a}"))
        }
        _ => None,
    })
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let path = args.iter().find(|a| !a.starts_with("--")).cloned().unwrap_or_else(|| {
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/k4/input.json").to_string()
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
        Mode::Set(c, r, k, v) => format!("set={c},{r},{k},{v}"),
        Mode::CopyRow(c, a, b) => format!("copy-row={c},{a},{b}"),
        Mode::WrongPub(i) => format!("wrong-pub={i}"),
        Mode::ProveWrongPub(i) => format!("prove-wrong-pub={i}"),
        Mode::Stats => "stats".to_string(),
    };

    let run = || -> Result<bool, String> {
        let (public, prover, n) = read_input(&path)?;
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
        let edit = edit_traces(&mut traces, mode, n)?;
        if let Some(e) = &edit {
            eprintln!("edited: {e}");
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
                "components": names, "tampered_cell": tampered, "edit": edit, "n": n, "wrong_public_cell": wrong_cell,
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
