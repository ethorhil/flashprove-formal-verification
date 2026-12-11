//! Narrow vertex ensemble: prove and verify the CLean-exported `Narrow.NVertex.ensemble`
//! (vertex, blake2b_f, blake2b_g, xor64, bytes, byte_xor; docs/layout-narrow.md).
//!
//! The constraints and the witness generator live entirely in the generated file
//! `../out/narrow.rs` (`lake exe export_narrow 103`), printed by CLean's `Backends.lower` + `Backends.Plonky3.Print.programToRustFile`.
//! This harness only packs the input, calls the backend, and reports.
//!
//! Usage: vertex-narrow [VERTICES_JSON] [MODE]
//!   VERTICES_JSON  default: <repo>/fixtures/vertex/vertices.json. The public input is the first
//!                  n tuples of the file, n = PUBLIC_INPUTS / 128 of the generated program.
//!   MODE (at most one; default: honest prove + verify):
//!   --tamper[=C,R,K]  change one trace cell (component index C, row R, main column K; default: the
//!                     component named "vertex", row 0, middle column) after honest generation.
//!                     Expect: reject.
//!   --wrong-d         honest proof, then verify it against a public input with byte 0 of the
//!                     first tuple's d changed (xor 1). Expect: reject.
//!   --prove-wrong-d   honest traces, but prove and verify both with that wrong public input (the
//!                     prover claims a wrong d; transcript consistent). Expect: reject.
//!   --gen-wrong-d     run the witness generator on that wrong public input (no proof expected;
//!                     a refusal here is not circuit evidence). Gives up after GEN_TIMEOUT_S
//!                     seconds (env VERTEX_GEN_TIMEOUT_S, default 60) if the generator does not stop.
//!
//! Config = the cost test's Goldilocks / SHA-256 settings (blowup 4, 64 queries, 16-bit query PoW,
//! degree-5 extension).
extern crate alloc;

#[cfg(not(any(feature = "placeholder", feature = "n4")))]
#[allow(clippy::all)]
mod generated {
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../out/narrow.rs"));
}

// Small case: `export_narrow 4` (first 4 tuples), same components, 512 public inputs.
#[cfg(all(feature = "n4", not(feature = "placeholder")))]
#[allow(clippy::all)]
mod generated {
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../out/narrow_4.rs"));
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
    let seed = format!("flashprove-clean/vertex-narrow/v1|n={n}").into_bytes();
    MyConfig::new(pcs, Challenger::from_hasher(seed, byte_hash))
}

// ======================= PUBLIC INPUT LAYOUT (edit here if the Lean side changes) =======================
// The public input is n tuples, n = PUBLIC_INPUTS / 128, in file order. Each tuple is 128 cells:
//   cfg[0..32], l[0..32], r[0..32], d[0..32]  (FlashVerify/Slice/Ensemble.lean, `Msg`; the narrow ensemble reuses the slice's verifier),
// each byte one Goldilocks element (value 0..=255), in the order the bytes appear in the hex string.
// The generated `verifier::interactions` pulls row[128*i .. 128*i+128] as tuple i on channel "vertex".
// No hint tables, no prover input: the vertex rows are generated from the public input.
const TUPLE_WIDTH: usize = 128;

struct Vertex {
    cfg: [u8; 32],
    l: [u8; 32],
    r: [u8; 32],
    d: [u8; 32],
}

fn tuple_of(v: &Vertex) -> [u8; TUPLE_WIDTH] {
    let mut t = [0u8; TUPLE_WIDTH];
    t[0..32].copy_from_slice(&v.cfg);
    t[32..64].copy_from_slice(&v.l);
    t[64..96].copy_from_slice(&v.r);
    t[96..128].copy_from_slice(&v.d);
    t
}

/// Public input: the first n tuples of the file, flattened.
fn public_input(vertices: &[Vertex]) -> Result<(Vec<Val>, usize), String> {
    let total = <generated::Ensemble as Program<Val>>::PUBLIC_INPUTS;
    if total % TUPLE_WIDTH != 0 {
        return Err(format!("generated program has {total} public inputs, not a multiple of {TUPLE_WIDTH}"));
    }
    let n = total / TUPLE_WIDTH;
    if vertices.len() < n {
        return Err(format!("generated program expects {n} tuples, file has {}", vertices.len()));
    }
    let public = vertices[..n].iter().flat_map(tuple_of).map(Val::from_u8).collect();
    Ok((public, n))
}

/// Cell of the first tuple that `--wrong-d` / `--gen-wrong-d` changes: byte 0 of d.
const WRONG_D_CELL: usize = 96;
/// Component that `--tamper` changes by default, by name (row 0, middle main column).
const TAMPER_COMPONENT: &str = "vertex";
// ===========================================================================================================

fn hex32(s: &str, what: &str, i: usize) -> Result<[u8; 32], String> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    if s.len() != 64 {
        return Err(format!("vertex {i}: {what} has {} hex digits, expected 64", s.len()));
    }
    let mut out = [0u8; 32];
    for (k, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * k..2 * k + 2], 16)
            .map_err(|e| format!("vertex {i}: {what}: bad hex ({e})"))?;
    }
    Ok(out)
}

/// Reads `[{"cfg","l","r","d"}, ...]` (or `{"vertices": [...]}`), each a 32-byte hex string.
fn read_vertices(path: &str) -> Result<Vec<Vertex>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    let j: serde_json::Value = serde_json::from_str(&text).map_err(|e| format!("{path}: {e}"))?;
    let list = j
        .as_array()
        .or_else(|| j.get("vertices").and_then(|v| v.as_array()))
        .ok_or_else(|| format!("{path}: expected a JSON list of vertices"))?;
    list.iter()
        .enumerate()
        .map(|(i, v)| {
            let field = |k: &str| -> Result<[u8; 32], String> {
                let s = v
                    .get(k)
                    .and_then(|x| x.as_str())
                    .ok_or_else(|| format!("vertex {i}: missing string field \"{k}\""))?;
                hex32(s, k, i)
            };
            Ok(Vertex { cfg: field("cfg")?, l: field("l")?, r: field("r")?, d: field("d")? })
        })
        .collect()
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Honest,
    Tamper(Option<(usize, usize, usize)>),
    WrongD,
    ProveWrongD,
    GenWrongD,
    Stats,
}

fn parse_mode(args: &[String]) -> Result<Mode, String> {
    let mut mode = Mode::Honest;
    for a in args.iter().filter(|a| a.starts_with("--")) {
        let m = if a == "--tamper" {
            Mode::Tamper(None)
        } else if let Some(spec) = a.strip_prefix("--tamper=") {
            let v: Vec<usize> = spec
                .split(',')
                .map(|x| x.parse::<usize>().map_err(|e| format!("--tamper={spec}: {e}")))
                .collect::<Result<_, _>>()?;
            match v[..] {
                [c, r, k] => Mode::Tamper(Some((c, r, k))),
                _ => return Err(format!("--tamper={spec}: expected C,R,K")),
            }
        } else if a == "--wrong-d" {
            Mode::WrongD
        } else if a == "--prove-wrong-d" {
            Mode::ProveWrongD
        } else if a == "--stats" {
            Mode::Stats
        } else if a == "--gen-wrong-d" {
            Mode::GenWrongD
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
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/vertex/vertices.json").to_string()
    });
    let mode = match parse_mode(&args) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let mode_name = match mode {
        Mode::Honest => "honest",
        Mode::Tamper(_) => "tamper",
        Mode::WrongD => "wrong-d",
        Mode::ProveWrongD => "prove-wrong-d",
        Mode::GenWrongD => "gen-wrong-d",
        Mode::Stats => "stats",
    };

    // Ok(true): the outcome this mode expects (honest: verified; tamper / wrong-d: rejected by the
    // verifier). Ok(false): the opposite, or (gen-wrong-d) the generator accepted a wrong d.
    let run = || -> Result<bool, String> {
        let vertices = read_vertices(&path)?;
        let (honest_public, n) = public_input(&vertices)?;
        let mut wrong_public = honest_public.clone();
        wrong_public[WRONG_D_CELL] = Val::from_u8(vertices[0].d[0] ^ 1);
        let gen_public = if mode == Mode::GenWrongD { &wrong_public } else { &honest_public };
        // The public input the proof is made for.
        let prove_public = if mode == Mode::ProveWrongD { &wrong_public } else { gen_public };
        let prover_input: Vec<Val> = vec![Val::ZERO; <generated::Ensemble as Program<Val>>::PROVER_INPUTS];
        eprintln!("mode {mode_name}: {n} tuples (of {} in {path}), {} public inputs", vertices.len(), honest_public.len());

        let t = Instant::now();
        let witness = if mode == Mode::GenWrongD {
            // The backend's balance loop may not stop on an unbalanced demand (fuel 4e9); give up
            // after a timeout instead of waiting.
            let timeout: u64 = std::env::var("VERTEX_GEN_TIMEOUT_S").ok().and_then(|v| v.parse().ok()).unwrap_or(60);
            let (tx, rx) = std::sync::mpsc::channel();
            let public = gen_public.clone();
            let input = prover_input.clone();
            // The generated `complete` has a large stack frame at opt-level 0: give the thread the
            // main thread's room and more (the default 2 MB overflows).
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn(move || {
                    let _ = tx.send(generated::generate(&public, &input, MIN_HEIGHT));
                })
                .map_err(|e| format!("spawn: {e}"))?;
            match rx.recv_timeout(std::time::Duration::from_secs(timeout)) {
                Ok(w) => w,
                Err(_) => {
                    println!(
                        "{}",
                        serde_json::json!({
                            "mode": mode_name, "tuples": n, "wrong_d_cell": WRONG_D_CELL,
                            "witness_s": t.elapsed().as_secs_f64(),
                            "outcome": "refused before proving (witness generator did not finish)",
                            "circuit_evidence": false,
                            "error": format!("generate() still running after {timeout} s; gave up"),
                        })
                    );
                    std::process::exit(0);
                }
            }
        } else {
            generated::generate(gen_public, &prover_input, MIN_HEIGHT)
        };
        let witness_s = t.elapsed().as_secs_f64();
        let witness = match witness {
            Ok(w) => w,
            Err(e) if mode == Mode::GenWrongD => {
                let msg = format!("{e:?}");
                println!(
                    "{}",
                    serde_json::json!({
                        "mode": mode_name, "tuples": n, "witness_s": witness_s,
                        "outcome": "refused before proving (witness generator)",
                        "circuit_evidence": false, "error": msg,
                    })
                );
                return Ok(true);
            }
            Err(e) => return Err(format!("witness generation failed: {e:?}")),
        };
        let mut traces = witness.into_traces().map_err(|e| format!("invalid traces: {e}"))?;
        if mode == Mode::Stats {
            // Per component: height, number of distinct rows, and how often the most frequent row
            // occurs (padding rows are all equal). No proof.
            let names = <generated::Ensemble as Program<Val>>::COMPONENT_NAMES;
            let mut out = Vec::new();
            for (c, tr) in traces.iter().enumerate() {
                let w = tr.width();
                let mut counts: std::collections::HashMap<Vec<u64>, usize> = std::collections::HashMap::new();
                for r in 0..tr.height() {
                    let row: Vec<u64> = tr.values[r * w..(r + 1) * w].iter().map(|v| v.as_canonical_u64()).collect();
                    *counts.entry(row).or_insert(0) += 1;
                }
                let top = counts.values().copied().max().unwrap_or(0);
                out.push(serde_json::json!({"component": names[c], "height": tr.height(), "distinct_rows": counts.len(), "most_frequent_row_count": top}));
            }
            println!("{}", serde_json::json!({"mode": "stats", "tuples": n, "tables": out}));
            return Ok(true);
        }
        let witness_s = t.elapsed().as_secs_f64();
        let heights: Vec<usize> = traces.iter().map(|m| m.height()).collect();
        let widths: Vec<usize> = traces.iter().map(|m| m.width()).collect();
        let main_cells: usize = heights.iter().zip(&widths).map(|(h, w)| h * w).sum();
        eprintln!("witness {witness_s:.3}s, heights {heights:?} main widths {widths:?} main cells {main_cells}");
        let mut tampered = None;
        if let Mode::Tamper(at) = mode {
            let names = <generated::Ensemble as Program<Val>>::COMPONENT_NAMES;
            let (c, r, k) = match at {
                Some(at) => at,
                None => {
                    let c = names
                        .iter()
                        .position(|n| *n == TAMPER_COMPONENT)
                        .ok_or(format!("no component named {TAMPER_COMPONENT} in {names:?}"))?;
                    (c, 0, widths[c] / 2)
                }
            };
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
        if mode == Mode::GenWrongD {
            eprintln!("witness generator ACCEPTED a wrong d; proving it");
        }

        let statement = generated::Statement::<Val>::new(&heights, MIN_HEIGHT)
            .map_err(|e| format!("statement shape: {e:?}"))?;
        let config = make_config(n);
        let t = Instant::now();
        let proved = prove_ensemble(&config, &statement, traces, prove_public);
        let prove_s = t.elapsed().as_secs_f64();
        let verify_public = if mode == Mode::WrongD { &wrong_public } else { prove_public };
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
                "mode": mode_name, "tuples": n, "public_inputs": honest_public.len(),
                "components": <generated::Ensemble as Program<Val>>::COMPONENT_NAMES,
                "tampered_cell": tampered,
                "wrong_d_cell": if matches!(mode, Mode::WrongD | Mode::ProveWrongD | Mode::GenWrongD) { Some(WRONG_D_CELL) } else { None },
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
