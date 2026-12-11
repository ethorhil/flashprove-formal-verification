//! RC-2W harness: prove and verify the CLean-exported Merkle grid ensemble at depth 13
//! (`Lane.Head.MerkleGrid.Export.exported N H R`: tables mgReader (R route-B reader rows from the
//! prover's hint), mgRow (the grid, one slot per row, filled by `gridInput`), vertex (BLAKE2b vertex
//! facts), blake2b_f, xor64, blake2b_g, byte_xor, bytes; `exported_opened`).
//!
//! The constraints and the witness generator live in the generated file `../out/grid.rs`
//! (`lake env lean tools/rc2_fixture.lean`, then copy `slice-grid/out/grid-<tag>.rs` there). This
//! harness reads the input, calls the backend, optionally edits the traces (negatives), and reports.
//!
//! Usage: grid-harness INPUT_JSON [MODE]
//!   INPUT_JSON  `{"public": [], "prover": [...], "n": R, "slots": N, ...}` (tools/rc2_fixture.lean).
//!   MODE (at most one; default: honest prove + verify; every other mode expects reject):
//!   --tamper=C,R,K       add 1 to one trace cell (component C, row R, main column K).
//!   --set=C,R,K,V        set one trace cell to V.
//!   --copy-row=C,A,B     row B of component C := row A (e.g. a grid row into a padding row: a push
//!                        with no pull).
//!   --forge-sib=J,T      reader row 0, slot J: path entry T byte 0 += 1, and the same in every grid
//!                        row holding that slot's opening (consistent: only the vertex facts catch it).
//!   --forge-bit=J,T      reader row 0, slot J: position bit T flipped, and the same in its grid rows.
//!   --forge-root         reader row 0: root byte 0 += 1, and the same in the grid rows of its slots.
//!   --stats              rows per table, no proof.
//!
//! Layouts (N = slots per read, depth 13): grid row (component 1): cfg 0..31, R 32..63, bits 64..76,
//! leaf 77..108, siblings 109..524 (level t byte q at 109 + 32t + q), parents 525..940, link
//! 941..953, inv 954..966, sel 967, en 968, mult 969, mults 970. Reader row (component 0): slots
//! (present, key, pos, 3 words of (lo, hi)) 9 per slot, salts 4 per slot, bits 13 per slot, leaves 32
//! per slot, inverses N, paths 416 per slot, root 32, drawn positions N, their bits 13 N, matrix N²,
//! difference bits 13 N.
extern crate alloc;

#[allow(clippy::all)]
mod generated {
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../out/grid.rs"));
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
const READER: usize = 0;
const GRID: usize = 1;
const D: usize = 13;
// grid row columns
const G_R: usize = 32;
const G_B: usize = 64;
const G_LF: usize = 77;
const G_SIB: usize = 109;

fn make_config() -> MyConfig {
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
    let seed = b"flashprove-clean/rc2-grid/v1".to_vec();
    MyConfig::new(pcs, Challenger::from_hasher(seed, byte_hash))
}

fn read_input(path: &str) -> Result<(Vec<Val>, Vec<Val>, usize), String> {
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
    let n = j.get("slots").and_then(|x| x.as_u64()).ok_or_else(|| format!("{path}: missing \"slots\""))? as usize;
    Ok((public, prover, n))
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Honest,
    Tamper(usize, usize, usize),
    Set(usize, usize, usize, u64),
    CopyRow(usize, usize, usize),
    ForgeSib(usize, usize),
    ForgeBit(usize, usize),
    ForgeRoot,
    Stats,
}

fn parse_mode(args: &[String]) -> Result<Mode, String> {
    let mut mode = Mode::Honest;
    for a in args.iter().filter(|a| a.starts_with("--")) {
        let num = |s: &str| s.parse::<usize>().map_err(|e| format!("{a}: {e}"));
        let list = |s: &str| -> Result<Vec<usize>, String> { s.split(',').map(num).collect() };
        let m = if let Some(spec) = a.strip_prefix("--tamper=") {
            match list(spec)?[..] {
                [c, r, k] => Mode::Tamper(c, r, k),
                _ => return Err(format!("{a}: expected C,R,K")),
            }
        } else if let Some(spec) = a.strip_prefix("--set=") {
            match list(spec)?[..] {
                [c, r, k, x] => Mode::Set(c, r, k, x as u64),
                _ => return Err(format!("{a}: expected C,R,K,V")),
            }
        } else if let Some(spec) = a.strip_prefix("--copy-row=") {
            match list(spec)?[..] {
                [c, x, y] => Mode::CopyRow(c, x, y),
                _ => return Err(format!("{a}: expected C,A,B")),
            }
        } else if let Some(spec) = a.strip_prefix("--forge-sib=") {
            match list(spec)?[..] {
                [j, t] => Mode::ForgeSib(j, t),
                _ => return Err(format!("{a}: expected J,T")),
            }
        } else if let Some(spec) = a.strip_prefix("--forge-bit=") {
            match list(spec)?[..] {
                [j, t] => Mode::ForgeBit(j, t),
                _ => return Err(format!("{a}: expected J,T")),
            }
        } else if a == "--forge-root" {
            Mode::ForgeRoot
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

/// Reader row offsets for N slots.
struct RLay {
    b: usize,
    lf: usize,
    paths: usize,
    root: usize,
}

fn rlay(n: usize) -> RLay {
    let slots = 9 * n;
    let salts = slots + 4 * n;
    let b = salts;
    let lf = b + D * n;
    let inv = lf + 32 * n;
    let paths = inv + n;
    let root = paths + 32 * D * n;
    RLay { b, lf, paths, root }
}

type Traces = Vec<p3_matrix::dense::RowMajorMatrix<Val>>;

fn cell(tr: &Traces, c: usize, r: usize, k: usize) -> Val {
    tr[c].values[r * tr[c].width() + k]
}

fn bump(tr: &mut Traces, c: usize, r: usize, k: usize, f: impl Fn(Val) -> Val) -> (Val, Val) {
    let w = tr[c].width();
    let old = tr[c].values[r * w + k];
    let new = f(old);
    tr[c].values[r * w + k] = new;
    (old, new)
}

/// The grid rows (live, en = 1) whose bits and leaf are reader row 0's slot J's.
fn grid_rows_of_slot(tr: &Traces, n: usize, j: usize) -> Vec<usize> {
    let l = rlay(n);
    let h = tr[GRID].height();
    (0..h)
        .filter(|&r| cell(tr, GRID, r, 968) == Val::ONE)
        .filter(|&r| {
            (0..D).all(|t| cell(tr, GRID, r, G_B + t) == cell(tr, READER, 0, l.b + D * j + t))
                && (0..32).all(|q| cell(tr, GRID, r, G_LF + q) == cell(tr, READER, 0, l.lf + 32 * j + q))
        })
        .collect()
}

fn edit_traces(tr: &mut Traces, mode: Mode, n: usize) -> Result<Option<String>, String> {
    let check = |tr: &Traces, c: usize, r: usize, k: usize| -> Result<(), String> {
        let t = tr.get(c).ok_or(format!("no component {c}"))?;
        if r >= t.height() || k >= t.width() {
            return Err(format!("cell ({c},{r},{k}) outside trace {}x{}", t.height(), t.width()));
        }
        Ok(())
    };
    let l = rlay(n);
    Ok(match mode {
        Mode::Tamper(c, r, k) => {
            check(tr, c, r, k)?;
            let (o, x) = bump(tr, c, r, k, |v| v + Val::ONE);
            Some(format!("component {c} row {r} column {k}: {o} -> {x}"))
        }
        Mode::Set(c, r, k, v) => {
            check(tr, c, r, k)?;
            let (o, x) = bump(tr, c, r, k, |_| Val::from_u64(v));
            Some(format!("component {c} row {r} column {k}: {o} -> {x}"))
        }
        Mode::CopyRow(c, a, b) => {
            check(tr, c, a, 0)?;
            check(tr, c, b, 0)?;
            let w = tr[c].width();
            let src: Vec<Val> = tr[c].values[a * w..(a + 1) * w].to_vec();
            tr[c].values[b * w..(b + 1) * w].copy_from_slice(&src);
            Some(format!("component {c}: row {b} := row {a}"))
        }
        Mode::ForgeSib(j, t) => {
            let rows = grid_rows_of_slot(tr, n, j);
            if rows.is_empty() {
                return Err(format!("no grid row for reader slot {j}"));
            }
            bump(tr, READER, 0, l.paths + 32 * D * j + 32 * t, |v| v + Val::ONE);
            for &r in &rows {
                bump(tr, GRID, r, G_SIB + 32 * t, |v| v + Val::ONE);
            }
            Some(format!("reader slot {j} and grid rows {rows:?}: sibling level {t} byte 0 += 1"))
        }
        Mode::ForgeBit(j, t) => {
            let rows = grid_rows_of_slot(tr, n, j);
            if rows.is_empty() {
                return Err(format!("no grid row for reader slot {j}"));
            }
            bump(tr, READER, 0, l.b + D * j + t, |v| Val::ONE - v);
            for &r in &rows {
                bump(tr, GRID, r, G_B + t, |v| Val::ONE - v);
            }
            Some(format!("reader slot {j} and grid rows {rows:?}: bit {t} flipped"))
        }
        Mode::ForgeRoot => {
            let mut all = Vec::new();
            for j in 0..n {
                all.extend(grid_rows_of_slot(tr, n, j));
            }
            all.sort();
            all.dedup();
            bump(tr, READER, 0, l.root, |v| v + Val::ONE);
            for &r in &all {
                bump(tr, GRID, r, G_R, |v| v + Val::ONE);
            }
            Some(format!("reader row 0 root byte 0 and grid rows {all:?} root byte 0 += 1"))
        }
        _ => None,
    })
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let path = match args.iter().find(|a| !a.starts_with("--")) {
        Some(p) => p.clone(),
        None => {
            eprintln!("usage: grid-harness INPUT_JSON [MODE]");
            return ExitCode::from(2);
        }
    };
    let mode = match parse_mode(&args) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let mode_name = args.iter().find(|a| a.starts_with("--")).cloned().unwrap_or("honest".into());

    let run = || -> Result<bool, String> {
        let (public, prover, n) = read_input(&path)?;
        eprintln!("mode {mode_name}: {} public cells, {} prover cells", public.len(), prover.len());
        let t = Instant::now();
        let witness = generated::generate(&public, &prover, MIN_HEIGHT)
            .map_err(|e| format!("witness generation failed: {e:?}"))?;
        let mut traces = witness.into_traces().map_err(|e| format!("invalid traces: {e}"))?;
        let witness_s = t.elapsed().as_secs_f64();
        let names = <generated::Ensemble as Program<Val>>::COMPONENT_NAMES;
        let live_grid = (0..traces[GRID].height()).filter(|&r| cell(&traces, GRID, r, 968) == Val::ONE).count();
        if mode == Mode::Stats {
            let mut out = Vec::new();
            for (c, tr) in traces.iter().enumerate() {
                out.push(serde_json::json!({"component": names[c], "height": tr.height(), "width": tr.width()}));
            }
            println!("{}", serde_json::json!({"mode": "stats", "tables": out, "live_grid_rows": live_grid, "witness_s": witness_s}));
            return Ok(true);
        }
        let edit = edit_traces(&mut traces, mode, n)?;
        if let Some(e) = &edit {
            eprintln!("edited: {e}");
        }
        let heights: Vec<usize> = traces.iter().map(|m| m.height()).collect();
        let widths: Vec<usize> = traces.iter().map(|m| m.width()).collect();
        let main_cells: usize = heights.iter().zip(&widths).map(|(h, w)| h * w).sum();
        eprintln!("witness {witness_s:.3}s, live grid rows {live_grid}, heights {heights:?} main widths {widths:?} main cells {main_cells}");
        let statement = generated::Statement::<Val>::new(&heights, MIN_HEIGHT)
            .map_err(|e| format!("statement shape: {e:?}"))?;
        let config = make_config();
        let t = Instant::now();
        let proved = prove_ensemble(&config, &statement, traces, &public);
        let prove_s = t.elapsed().as_secs_f64();
        let (proof_bytes, verify_s, verified, error) = match proved {
            Ok(proof) => {
                let bytes = postcard::to_allocvec(&proof).map_err(|e| format!("serialize: {e}"))?.len();
                eprintln!("prove {prove_s:.3}s, proof {bytes} bytes");
                let t = Instant::now();
                let v = verify_ensemble(&config, &statement, &proof, &public);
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
                "mode": mode_name, "prover_inputs": prover.len(), "slots": n,
                "components": names, "edit": edit, "live_grid_rows": live_grid,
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
