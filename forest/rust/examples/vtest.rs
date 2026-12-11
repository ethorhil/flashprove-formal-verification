use blake2::digest::core_api::{Buffer, UpdateCore, VariableOutputCore};
use blake2::Blake2bVarCore;
fn vertex(cfg: &[u8; 32], l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    let mut core = Blake2bVarCore::new_with_params(&cfg[0..16], &cfg[16..32], 0, 32);
    let mut buf = Buffer::<Blake2bVarCore>::default();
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
fn h(s: &str) -> [u8; 32] { let mut o = [0u8; 32]; for k in 0..32 { o[k] = u8::from_str_radix(&s[2*k..2*k+2], 16).unwrap(); } o }
fn main() {
    let t = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/vertex/vertices.json")).unwrap();
    let j: serde_json::Value = serde_json::from_str(&t).unwrap();
    let l = j.as_array().or_else(|| j.get("vertices").and_then(|v| v.as_array())).unwrap();
    let mut ok = 0;
    for v in l { let g = |k: &str| h(v[k].as_str().unwrap()); if vertex(&g("cfg"), &g("l"), &g("r")) == g("d") { ok += 1; } }
    println!("{ok} of {} vertices match", l.len());
}
