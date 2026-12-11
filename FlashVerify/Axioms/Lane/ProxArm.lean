import FlashVerify.Lane.Prox.K12OpensSplit
import FlashVerify.Lane.Prox.K12ValsBelow

/-! Focused axiom audit, lane Prox: route (A)'s `opensOK` split.
Kept apart from `Axioms.Lane.Prox` (338-module closure) so that only this chain is built. -/

#print axioms FlashVerify.Lane.Prox.K12OpensSplit.opensOK_of_forall₂'
#print axioms FlashVerify.Lane.Prox.K12OpensSplit.opensOK_append
#print axioms FlashVerify.Lane.Prox.K12OpensSplit.opensOK_nil_rounds

-- The r.vals third on the cell route (K12ValsBelow).
#print axioms FlashVerify.Lane.Prox.K12ValsBelow.viewWordsBelowPrime_eq
#print axioms FlashVerify.Lane.Prox.K12ValsBelow.zero_lt_fieldPrimeWord
#print axioms FlashVerify.Lane.Prox.K12ValsBelow.getD_below
#print axioms FlashVerify.Lane.Prox.K12ValsBelow.decodeItem_below
#print axioms FlashVerify.Lane.Prox.K12ValsBelow.decodeItems_below
#print axioms FlashVerify.Lane.Prox.K12ValsBelow.wordOf_below
#print axioms FlashVerify.Lane.Prox.K12ValsBelow.rvals_below
