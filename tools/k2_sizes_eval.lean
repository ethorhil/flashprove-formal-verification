import FlashVerify.Lane.Enc.K2Sizes
/-! K2-SZ: print the per-switch sizes (compiled `#eval`, not kernel). Run from the repo root:
`lake env lean tools/k2_sizes_eval.lean`. -/
open FlashVerify.Lane.Enc.K2Sizes FlashVerify.Lane.Enc

#eval (List.range 25).map fun j =>
  (j, s!"members={membersOld j} kept={keptOld j} msgs={(msgs j).length} k={(grp j).k} h={(grp j).h} partsA={partsA j} m1={ownAt j 1} m2={ownAt j 2} lives={(msgs j).map (·.life)} moments={(msgs j).map (·.moment)} classes={(msgs j).map (·.leafClass)}")

#eval (List.range 25).map fun i =>
  (i + 1, s!"K={(K2Plan.target (i+1)).kept.size} own={(K2Plan.ownNotices (i+1)).size} notices={(K2Plan.notices (i+1)).size} answers={(K2Plan.notices (i+1)).toList.map (·.shape.answers)}")
