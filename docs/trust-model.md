# Trust model: what is proved, what is tested, what is trusted

The goal is a proof that people can trust without reading our code line by line.
CLean helps because the circuit and its meaning live in Lean, and Lean checks
the proof that they match. Even so, part of the system will always be trusted.
This file lists every part, so nothing hides.

## The chain, from Ethereum down

| Link | How we make it trustworthy | Status at start |
|---|---|---|
| FlashProve itself is sound (its verifier only accepts honest inference) | Anthropic's design and review. Not our job. | Trusted |
| FlashProve's `leanVerifier` is sound | FlashProve's own Lean theorem (`lean/THEOREM.md`), and `executableVerifier = leanVerifier` (`ExecutableVerifierIsLeanVerifier.lean`). The C++ `cp_verify` is not on our trusted path at all. | Proved upstream |
| The proof parser (outside Lean upstream) | Not needed: the parsed proof is the circuit's private input. Upstream argues (by reading, not proof) that the parser needs no trust for soundness (`lean/LIMITS.md` V0). | Argued upstream |
| Our theorem and upstream's live in one Lean environment | Backport the CLean parts we need to FlashProve's Lean v4.29.1 and Mathlib pin, inside FlashProve's Lake project. One kernel checks the whole chain. | Done: 185/208 CLean files incl. AIR layer compile (docs/lean-probe-results.md), and both build in one project (commit 1e0c836) |
| The policy is exact match | Fixed in our statement; upstream proves soundness only for exact match. | By construction |
| Lean spec = our **circuit** (if the circuit accepts, the spec accepts) | Lean theorem: CLean `FormalEnsemble` soundness, plus completeness for honest proofs. | To do |
| Lean circuit = the **Rust AIR** that the prover runs | CLean's printer/exporter (`Clean/Backends`). Trusted, plus differential tests. **No hand-written adapters** in between. | Trusted code (CLean's) |
| The Plonky3 prover/verifier and LogUp are sound at our settings | Standard library, with a written security estimate for our exact parameters. | Trusted, estimate to do |
| The wrapper (STARK → SNARK) and the Solidity verifier | Stock Plonky3 verifier run as an SP1 guest; SP1's audited Groth16 and its setup ceremony; the existing mainnet gateway. | Trusted |
| Lean kernel and any extra axioms | Lean kernel. Avoid `native_decide` and `bv_decide` (`Lean.ofReduceBool`) where we can. Print `#print axioms` for every top theorem. | Trusted |

## Rules

- Every top-level theorem prints its axioms in CI. A new axiom is a review event.
- Channels have real `Guarantees` and `Requirements`. `True` placeholders are not allowed outside throwaway experiments.
- Nothing hand-written sits between the Lean circuit and the prover. If the exporter is too slow, fix or extend the exporter in CLean (and upstream it). Do not patch around it.
- Tests never count as proofs. Reports keep three columns apart: proved in Lean, tested, trusted.
- A negative test counts as circuit evidence only if a proof was produced and the verifier rejected it. A refusal by the parser or the witness generator does not count.
