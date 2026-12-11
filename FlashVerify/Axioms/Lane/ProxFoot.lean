import FlashVerify.Lane.Prox.K12Base
import FlashVerify.Lane.Prox.K12FoldRound

/-! Axiom audit: the `K12Base` / `K12FoldRound` declarations whose only `#print axioms` line was at
their source file's foot, which no gate reads (register list `docs/lane-notes/foot-of-file-audit-gap.txt`,
47 names, measured on main `f594cf05`).

Full names, so the gate's tail match cannot credit them from another namespace. This file carries
38 of the 47. The other 9 (`K12Base.row_soundness`, `row_completeness`, `rows_soundness`,
`rows_completeness`, `point_soundness`, `point_completeness`; `K12FoldRound.tw_word`, `spec_iff`,
`localLength`) are already printed by full name in infra's `Axioms/Sweep/FullNameBacklog.lean`
(`infra/fullname-backlog` `da655f4c`) and are not repeated here. If that file does not land, those
9 are unaudited again. The foot lines stay in place: they are harmless. -/

#print axioms FlashVerify.Lane.Prox.K12Base.baseDecide_of_spec
#print axioms FlashVerify.Lane.Prox.K12Base.baseDecide_of_checks
#print axioms FlashVerify.Lane.Prox.K12Base.guarded_base_of_decide
#print axioms FlashVerify.Lane.Prox.K12Base.row_words
#print axioms FlashVerify.Lane.Prox.K12Base.eval_row
#print axioms FlashVerify.Lane.Prox.K12Base.eval_ext_at
#print axioms FlashVerify.Lane.Prox.K12Base.dot_soundness
#print axioms FlashVerify.Lane.Prox.K12Base.dot_completeness
#print axioms FlashVerify.Lane.Prox.K12Base.dotL_append
#print axioms FlashVerify.Lane.Prox.K12Base.dot_result
#print axioms FlashVerify.Lane.Prox.K12Base.horner_soundness
#print axioms FlashVerify.Lane.Prox.K12Base.horner_completeness
#print axioms FlashVerify.Lane.Prox.K12Base.horner_of_steps
#print axioms FlashVerify.Lane.Prox.K12Base.horner_result
#print axioms FlashVerify.Lane.Prox.K12Base.pointFrom_steps
#print axioms FlashVerify.Lane.Prox.K12Base.point_result
#print axioms FlashVerify.Lane.Prox.K12Base.linear_soundness
#print axioms FlashVerify.Lane.Prox.K12Base.linear_completeness
#print axioms FlashVerify.Lane.Prox.K12Base.linear_of_dots
#print axioms FlashVerify.Lane.Prox.K12Base.symbol_of_horner
#print axioms FlashVerify.Lane.Prox.K12Base.pointFrom_ok
#print axioms FlashVerify.Lane.Prox.K12Base.point_words
#print axioms FlashVerify.Lane.Prox.K12Base.symbol_soundness
#print axioms FlashVerify.Lane.Prox.K12Base.symbol_completeness
#print axioms FlashVerify.Lane.Prox.K12Base.symbol_result
#print axioms FlashVerify.Lane.Prox.K12Base.eval_symbol_at
#print axioms FlashVerify.Lane.Prox.K12Base.symbols_soundness
#print axioms FlashVerify.Lane.Prox.K12Base.symbols_completeness
#print axioms FlashVerify.Lane.Prox.K12Base.eval_ext_append
#print axioms FlashVerify.Lane.Prox.K12Base.sent_parts
#print axioms FlashVerify.Lane.Prox.K12Base.symbols_of_spec
#print axioms FlashVerify.Lane.Prox.K12Base.baseChecks_of_spec
#print axioms FlashVerify.Lane.Prox.K12FoldRound.tw_foldClaimRound
#print axioms FlashVerify.Lane.Prox.K12FoldRound.roundM_plain
#print axioms FlashVerify.Lane.Prox.K12FoldRound.foldClaimRound_psc
#print axioms FlashVerify.Lane.Prox.K12FoldRound.heard_of_shape
#print axioms FlashVerify.Lane.Prox.K12FoldRound.rounds_one
#print axioms FlashVerify.Lane.Prox.K12FoldRound.rounds_one_of_spec
