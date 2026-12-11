//! Forest grid ensemble: prove and verify the CLean-exported `Merkle.ForestGen.ensembleFTG` for a
//! small forest (N = 2 slots, a = 3 position bits, depth 3, one tree): one opening of two leaves in
//! a depth-3 Merkle tree under FlashProve's vertex hash (FORMAT.md R7.7), with the real
//! configuration digest of examples/full-size (fixtures/vertex/vertices.json).
//!
//! Constraints and witness generator: `../out/forest.rs` (`lake exe export_forest`).
//! This harness builds the tree, lays out the public input and the hint table, and reports.
//!
//! Usage: forest-grid [MODE]
//!   (none)          honest prove + verify. Expect: accept.
//!   --tamper[=C,R,K] change one trace cell after honest generation (default: component "levelG1",
//!                   row 0, middle column). Expect: reject.
//!   --wrong-root    honest proof, verified against a public input with byte 0 of the root
//!                   changed. Expect: reject.
//!   --prove-wrong-root  honest traces, proved and verified with that wrong public input.
//!                   Expect: reject.
extern crate alloc;

#[allow(clippy::all)]
mod generated {
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../out/forest.rs"));
}

use blake2::digest::Mac;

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
    let seed = format!("flashprove-clean/forest-grid/v1|n={n}").into_bytes();
    MyConfig::new(pcs, Challenger::from_hasher(seed, byte_hash))
}


// ======================= PUBLIC INPUT AND HINT LAYOUT (FlashVerify/Merkle/ExportForest.lean) =======================
// Public (134 cells): cfg[0..32] | b[k][0..3] for k = 0, 1 (position bits, low first) |
//   lf[k][0..32] for k = 0, 1 | R[0][0..32] (the root). One byte or bit per Goldilocks element.
// Prover input: hint table "walk", 6 rows of 64: row t*2 + k = slot k's value at level t (32 bytes),
//   then its sibling's value at level t (32 bytes); level 0 = the leaves.
const DEPTH: usize = 3;
const POSITIONS: [usize; 2] = [2, 5];
const ROOT_CELL: usize = 32 + 6 + 64;
const TAMPER_COMPONENT: &str = "levelG1";
// =====================================================================================================================

/// FlashProve's vertex hash: BLAKE2b-256(u64le(166) ++ u64le(0) ++ l ++ r), salt cfg[0:16],
/// persona cfg[16:32].
fn vertex(cfg: &[u8; 32], l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    // Unkeyed BLAKE2b with salt and persona. (`Blake2bMac` with an empty key is not the unkeyed
    // hash: it did not reproduce the fixture.)
    use blake2::digest::core_api::{Buffer, UpdateCore, VariableOutputCore};
    let mut core = blake2::Blake2bVarCore::new_with_params(&cfg[0..16], &cfg[16..32], 0, 32);
    let mut buf = Buffer::<blake2::Blake2bVarCore>::default();
    let mut msg = Vec::with_capacity(80);
    msg.extend_from_slice(&166u64.to_le_bytes());
    msg.extend_from_slice(&0u64.to_le_bytes());
    msg.extend_from_slice(l);
    msg.extend_from_slice(r);
    buf.digest_blocks(&msg, |blocks| core.update_blocks(blocks));
    let mut out = Default::default();
    core.finalize_variable_core(&mut buf, &mut out);
    let mut d = [0u8; 32];
    d.copy_from_slice(&out[..32]);
    d
}

fn hex32(s: &str) -> Result<[u8; 32], String> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    if s.len() != 64 {
        return Err(format!("{} hex digits, expected 64", s.len()));
    }
    let mut out = [0u8; 32];
    for (k, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * k..2 * k + 2], 16).map_err(|e| format!("bad hex ({e})"))?;
    }
    Ok(out)
}

struct Fixture {
    cfg: [u8; 32],
    leaves: Vec<[u8; 32]>,
}

/// The real cfg and 8 real digests (the `l` of the first 8 vertices) of the fixture; checks the
/// vertex hash against the fixture's first vertex.
fn read_fixture(path: &str) -> Result<Fixture, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    let j: serde_json::Value = serde_json::from_str(&text).map_err(|e| format!("{path}: {e}"))?;
    let list = j
        .as_array()
        .or_else(|| j.get("vertices").and_then(|v| v.as_array()))
        .ok_or_else(|| format!("{path}: expected a JSON list of vertices"))?;
    let get = |i: usize, k: &str| -> Result<[u8; 32], String> {
        hex32(list[i].get(k).and_then(|x| x.as_str()).ok_or(format!("vertex {i}: no {k}"))?)
            .map_err(|e| format!("vertex {i} {k}: {e}"))
    };
    let cfg = get(0, "cfg")?;
    if vertex(&cfg, &get(0, "l")?, &get(0, "r")?) != get(0, "d")? {
        return Err("the harness's vertex hash does not reproduce the fixture's first vertex".into());
    }
    let leaves = (0..(1 << DEPTH)).map(|i| get(i, "l")).collect::<Result<Vec<_>, _>>()?;
    Ok(Fixture { cfg, leaves })
}

/// levels[e] = the 2^e vertices at depth e (levels[DEPTH] = the leaves).
fn build_tree(f: &Fixture) -> Vec<Vec<[u8; 32]>> {
    let mut levels = vec![Vec::new(); DEPTH + 1];
    levels[DEPTH] = f.leaves.clone();
    for e in (0..DEPTH).rev() {
        let below = &levels[e + 1];
        levels[e] = (0..(1 << e)).map(|i| vertex(&f.cfg, &below[2 * i], &below[2 * i + 1])).collect();
    }
    levels
}

fn public_input(f: &Fixture, levels: &[Vec<[u8; 32]>]) -> Vec<Val> {
    let mut out: Vec<Val> = f.cfg.iter().map(|&b| Val::from_u8(b)).collect();
    for &x in &POSITIONS {
        for i in 0..DEPTH {
            out.push(Val::from_u8(((x >> i) & 1) as u8));
        }
    }
    for &x in &POSITIONS {
        out.extend(levels[DEPTH][x].iter().map(|&b| Val::from_u8(b)));
    }
    out.extend(levels[0][0].iter().map(|&b| Val::from_u8(b)));
    out
}

fn prover_input(levels: &[Vec<[u8; 32]>]) -> Vec<Val> {
    let mut out = Vec::new();
    for t in 0..DEPTH {
        for &x in &POSITIONS {
            let place = x >> t;
            let row = &levels[DEPTH - t];
            out.extend(row[place].iter().map(|&b| Val::from_u8(b)));
            out.extend(row[place ^ 1].iter().map(|&b| Val::from_u8(b)));
        }
    }
    out
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Honest,
    Tamper(Option<(usize, usize, usize)>),
    WrongRoot,
    ProveWrongRoot,
}

fn parse_mode(args: &[String]) -> Result<Mode, String> {
    let mut mode = Mode::Honest;
    for a in args {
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
        } else if a == "--wrong-root" {
            Mode::WrongRoot
        } else if a == "--prove-wrong-root" {
            Mode::ProveWrongRoot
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

fn run(mode: Mode) -> Result<bool, String> {
    let mode_name = match mode {
        Mode::Honest => "honest",
        Mode::Tamper(_) => "tamper",
        Mode::WrongRoot => "wrong-root",
        Mode::ProveWrongRoot => "prove-wrong-root",
    };
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/vertex/vertices.json");
    let f = read_fixture(path)?;
    let levels = build_tree(&f);
    let public = public_input(&f, &levels);
    let hints = prover_input(&levels);
    let n_pub = <generated::Ensemble as Program<Val>>::PUBLIC_INPUTS;
    let n_prv = <generated::Ensemble as Program<Val>>::PROVER_INPUTS;
    if public.len() != n_pub || hints.len() != n_prv {
        return Err(format!("layout: {} public (program {n_pub}), {} prover (program {n_prv})",
            public.len(), hints.len()));
    }
    let mut wrong = public.clone();
    wrong[ROOT_CELL] = Val::from_u8(levels[0][0][0] ^ 1);
    let prove_public = if mode == Mode::ProveWrongRoot { &wrong } else { &public };
    eprintln!("mode {mode_name}: positions {POSITIONS:?}, root {:02x?}", &levels[0][0][..4]);

    let t = Instant::now();
    let witness = generated::generate(&public, &hints, MIN_HEIGHT)
        .map_err(|e| format!("witness generation failed: {e:?}"))?;
    let mut traces = witness.into_traces().map_err(|e| format!("invalid traces: {e}"))?;
    let witness_s = t.elapsed().as_secs_f64();
    let heights: Vec<usize> = traces.iter().map(|m| m.height()).collect();
    let widths: Vec<usize> = traces.iter().map(|m| m.width()).collect();
    eprintln!("witness {witness_s:.3}s, heights {heights:?}, widths {widths:?}");
    let names = <generated::Ensemble as Program<Val>>::COMPONENT_NAMES;
    let mut tampered = None;
    if let Mode::Tamper(at) = mode {
        let (c, r, k) = match at {
            Some(at) => at,
            None => {
                let c = names.iter().position(|n| *n == TAMPER_COMPONENT)
                    .ok_or(format!("no component named {TAMPER_COMPONENT} in {names:?}"))?;
                (c, 0, widths[c] / 2)
            }
        };
        let tr = traces.get_mut(c).ok_or(format!("no component {c}"))?;
        let w = tr.width();
        if r >= tr.height() || k >= w {
            return Err(format!("tamper cell ({c},{r},{k}) outside trace {}x{w}", tr.height()));
        }
        tr.values[r * w + k] += Val::ONE;
        eprintln!("tampered: component {c} ({}) row {r} column {k}", names[c]);
        tampered = Some([c, r, k]);
    }
    let statement = generated::Statement::<Val>::new(&heights, MIN_HEIGHT)
        .map_err(|e| format!("statement shape: {e:?}"))?;
    let config = make_config(1);
    let t = Instant::now();
    let proved = prove_ensemble(&config, &statement, traces, prove_public);
    let prove_s = t.elapsed().as_secs_f64();
    let verify_public = if mode == Mode::WrongRoot { &wrong } else { prove_public };
    let (proof_bytes, verify_s, verified, error) = match proved {
        Ok(proof) => {
            let bytes = postcard::to_allocvec(&proof).map_err(|e| format!("serialize: {e}"))?.len();
            let t = Instant::now();
            let v = verify_ensemble(&config, &statement, &proof, verify_public);
            let s = t.elapsed().as_secs_f64();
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
    println!("{}", serde_json::json!({
        "mode": mode_name, "positions": POSITIONS, "components": names, "tampered_cell": tampered,
        "heights": heights, "main_widths": widths, "witness_s": witness_s, "prove_s": prove_s,
        "verify_s": verify_s, "proof_bytes": proof_bytes, "verified": verified, "outcome": outcome,
        "circuit_evidence": !expect_accept && proof_bytes.is_some() && !verified, "error": error,
    }));
    Ok(verified == expect_accept)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mode = match parse_mode(&args) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    // The generated code has large stack frames at opt-level 0.
    let r = std::thread::Builder::new().stack_size(512 << 20).spawn(move || run(mode))
        .expect("spawn").join().expect("join");
    match r {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => {
            eprintln!("FAIL: unexpected outcome");
            ExitCode::FAILURE
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}
