import FlashVerify.Front.IdWords
import FlashVerify.Front.TokRange

/-! Axiom audit for `Front/IdWords.lean` (the `idOk` chain as words) and `Front/TokRange.lean` (the token range check),
Front 4.4, step 4.6, ruling 235 (needed by the run stack's `front_exported` chunk). Every theorem and def of both files, on the
`Cut353.lean` focused-audit pattern. Not imported by `FlashVerify/Axioms.lean` (a shared file); the integrator may add it. -/

#print axioms FlashVerify.Front.IdWords.keyOf
#print axioms FlashVerify.Front.IdWords.digWords
#print axioms FlashVerify.Front.IdWords.tripleWords
#print axioms FlashVerify.Front.IdWords.idWords
#print axioms FlashVerify.Front.IdWords.cat_append
#print axioms FlashVerify.Front.IdWords.size_cat_u64
#print axioms FlashVerify.Front.IdWords.digest_words
#print axioms FlashVerify.Front.IdWords.ext_words
#print axioms FlashVerify.Front.IdWords.catExt_words
#print axioms FlashVerify.Front.IdWords.length_flatMap_triple
#print axioms FlashVerify.Front.IdWords.published_words
#print axioms FlashVerify.Front.IdWords.idBytesS_mk
#print axioms FlashVerify.Front.IdWords.shapeF_consts
#print axioms FlashVerify.Front.IdWords.idBytesS_key
#print axioms FlashVerify.Front.IdWords.idBytesS_words
#print axioms FlashVerify.Front.IdWords.geTriple
#print axioms FlashVerify.Front.IdWords.triple_writeE
#print axioms FlashVerify.Front.IdWords.geTriple_toNat
#print axioms FlashVerify.Front.IdWords.seedCells
#print axioms FlashVerify.Front.IdWords.ansCells
#print axioms FlashVerify.Front.IdWords.seed_triples
#print axioms FlashVerify.Front.IdWords.ans_triples
#print axioms FlashVerify.Front.IdWords.frS_v
#print axioms FlashVerify.Front.IdWords.length_seedCells
#print axioms FlashVerify.Front.IdWords.length_ansCells
#print axioms FlashVerify.Front.IdWords.idBytesS_cells
#print axioms FlashVerify.Front.IdWords.length_idWords
#print axioms FlashVerify.Front.IdWords.size_idBytes
#print axioms FlashVerify.Front.IdWords.hDom_179
#print axioms FlashVerify.Front.IdWords.oracle_oStr
#print axioms FlashVerify.Front.IdWords.hDom_key
#print axioms FlashVerify.Front.IdWords.idDig_words
#print axioms FlashVerify.Front.TokRange.ltMain
#print axioms FlashVerify.Front.TokRange.LtV
#print axioms FlashVerify.Front.TokRange.allMain
#print axioms FlashVerify.Front.TokRange.AllLtV
