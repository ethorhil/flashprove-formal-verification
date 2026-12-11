import FlashVerify.Lane.Prox.K12CoinCheck
import FlashVerify.Lane.Prox.K12StageClaim

/-!
# K12-COIN: a K12 stage chunk meets `claimTie_stage`'s coin premise

A K12 stage chunk that includes `K12CoinCheck.stageCheck` gives `hco` of 4.4's `claimTie_stage`
(`stageCoins st = stageAt declC h.stages.length`), and with K12-T's `tied_stage` it moves Prox's
value tie `Tied` across the stage with the **declared** coins although upstream ran the stage with
the **drawn** ones.

**LOCAL COPY.** 4.4's `ClaimTie` (`FlashVerify/Serial/ClaimTie.lean`, github/lane/front44 164065d,
UNCHECKED) is not on this branch. `StagePrem` copies the premise shape of `claimTie_stage`
(`hco`, `hrun`, `hp`, `hA`, `ho`), with the K12 instance's coin types concrete
(`StageC := K12Coins.StageC`, `stageCoins := K12Coins.coins`, the declC stage blob a function
`declStages d : Nat → StageC`, as Batch's `StageSplit.byIndex`) and the other four premises as
abstract propositions. Swap for 4.4's statement when ClaimTie is checked.

Premise kinds:
* `CellEq …` (the check's spec): (a), owner Prox (this card's gadget in the stage chunk).
* `hdecl` (the chunk's declC cells are blob 0's, read by `stageAt`): ~~(b), owner 4.4 (`declH`
  handle and cut layout; Prox's `Layout` gives the offsets inside the K12 block).~~ **STRUCK 15 Nov
  (Lead 5 ruling 192, on ruling 158 and Front run stack (2)'s written answer): (a), owner Prox.**
  There is no separate `declH`: every chain-1 cut is `ArmCut.claimRelD` (`encD w.declC = R.decl`,
  `R` the state's `RunCtx`), and the LAST chunk of each K12 stage block (`K12CoinCheck.stageCheck`)
  opens that cut's `CutW` handle (`WitSplit.handleC_open`) to read `w.declC` in its own cells. That
  chunk concludes `ClaimTie.claimTie_stage`'s `hco` (`Serial/ClaimTie.lean:307-309`, run stack).
* `hdrawn` (the recorded stage's coins are the chunk's drawn-coin cells): (a), owner Prox K12-C
  (the stage chunk's transcript cells).
* `hn` (hist stage count = plan stage index `j`): (b), owner 4.4/Prox (one push per stage chunk).
* `hrun` (b) Batch (`ClaimIfaceInst.stage_hrun`); `hp` (b) Batch (`pend = noPend` at K12 entry,
  K12 lays no door rows); `hA` (b) 4.4 / Enc-SW; `ho` Enc-SW (θ check `OtherOk`).
-/

namespace FlashVerify.Lane.Prox.K12CoinTie

open FlashVerify.E3
open FlashVerify.Lane.Prox.K12Coins
open FlashVerify.Lane.Prox.K12CoinCheck
open FlashVerify.Lane.Prox.K12StageClaim

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- **LOCAL COPY of `claimTie_stage`'s premises** (4.4, `Serial/ClaimTie.lean:307`), K12 coin
types concrete, the rest abstract. To be replaced by 4.4's statement. -/
structure StagePrem {DeclC : Type} (declStages : DeclC → Nat → StageC) (d : DeclC) (n : Nat)
    (st : StageH) (Hrun Hp HA Ho : Prop) : Prop where
  hco : coins st = declStages d n
  hrun : Hrun
  hp : Hp
  hA : HA
  ho : Ho

/-- **The coin premise from the chunk's check.** -/
theorem stage_hco {DeclC : Type} {declStages : DeclC → Nat → StageC} {d : DeclC}
    {L : Layout} {j N dOff cOff n : Nat} (hf : Fits L j N dOff cOff) (xs : Vector (F P) N)
    (hchk : CellEq N (width L j) (drawnIdx L j N dOff cOff hf) (declIdx L j N dOff cOff hf) xs)
    (hdecl : ∀ i, declStages d i = stageAt L (cellsOf xs cOff) i)
    (st : StageH) (hdrawn : coins st = drawnAt L.ks (cellsOf xs dOff) j) (hn : n = j) :
    coins st = declStages d n := by
  rw [hdrawn, hn, hdecl j]
  exact stage_of_check hf xs hchk

/-- **A K12 stage chunk meets `claimTie_stage`'s premises** (local copy): the coin premise from
the check, the other four passed through with their owners. -/
theorem stage_meets {DeclC : Type} {declStages : DeclC → Nat → StageC} {d : DeclC}
    {L : Layout} {j N dOff cOff n : Nat} (hf : Fits L j N dOff cOff) (xs : Vector (F P) N)
    (hchk : CellEq N (width L j) (drawnIdx L j N dOff cOff hf) (declIdx L j N dOff cOff hf) xs)
    (hdecl : ∀ i, declStages d i = stageAt L (cellsOf xs cOff) i)
    (st : StageH) (hdrawn : coins st = drawnAt L.ks (cellsOf xs dOff) j) (hn : n = j)
    {Hrun Hp HA Ho : Prop} (hrun : Hrun) (hp : Hp) (hA : HA) (ho : Ho) :
    StagePrem declStages d n st Hrun Hp HA Ho :=
  ⟨stage_hco hf xs hchk hdecl st hdrawn hn, hrun, hp, hA, ho⟩

/-! ## The value tie across the stage -/

/-- Plan data of one stage's moves of the old claim (`K12StageClaim.stageSteps`). -/
structure StagePlan where
  vars : Nat
  cut : OnBytes.RowCut
  trb : Nat
  tb : Nat
  a : Nat
  k : Nat
  first : Nat

/-- The stage's moves with coin record `sc` (its `γ`s and `ε`). -/
def stepsOf (sp : StagePlan) (sc : StageC) : List Step :=
  stageSteps sc.gamma sc.eps sp.vars sp.cut sp.trb sp.tb sp.a sp.k sp.first

/-- **Declared-coin tie across a stage.** `T` is tied to `c` with the declared stage coins;
upstream ran the stage with the drawn ones (`hG`, `hc'`); the coin premise `hco` makes them the
same, so `T + Ψ n` is tied to the new claim form. -/
theorem stage_tied {DeclC : Type} {declStages : DeclC → Nat → StageC} {d : DeclC} {n : Nat}
    {st : StageH} (hco : coins st = declStages d n) (sp : StagePlan) (rest : List Step)
    (T : V) (c c' : OnBytes.Form) (nv : V)
    (hT : Tied (stepsOf sp (declStages d n) ++ rest) T c)
    (hG : Guards (stepsOf sp (coins st)) c)
    (hc' : read c' = fun i => read (runAll (stepsOf sp (coins st)) c) i + nv i) :
    Tied rest (fun i => T i + psi rest nv i) c' := by
  rw [← hco] at hT
  exact tied_stage _ rest T c c' nv hT hG hc'

/-- **The stage chunk, both halves**: from the check (with its wiring premises) the coin premise
of `claimTie_stage`, and Prox's value tie moved across the stage. -/
theorem stage_chunk {DeclC : Type} {declStages : DeclC → Nat → StageC} {d : DeclC}
    {L : Layout} {j N dOff cOff n : Nat} (hf : Fits L j N dOff cOff) (xs : Vector (F P) N)
    (hchk : CellEq N (width L j) (drawnIdx L j N dOff cOff hf) (declIdx L j N dOff cOff hf) xs)
    (hdecl : ∀ i, declStages d i = stageAt L (cellsOf xs cOff) i)
    (st : StageH) (hdrawn : coins st = drawnAt L.ks (cellsOf xs dOff) j) (hn : n = j)
    (sp : StagePlan) (rest : List Step) (T : V) (c c' : OnBytes.Form) (nv : V)
    (hT : Tied (stepsOf sp (declStages d n) ++ rest) T c)
    (hG : Guards (stepsOf sp (coins st)) c)
    (hc' : read c' = fun i => read (runAll (stepsOf sp (coins st)) c) i + nv i) :
    coins st = declStages d n ∧ Tied rest (fun i => T i + psi rest nv i) c' :=
  have hco := stage_hco hf xs hchk hdecl st hdrawn hn
  ⟨hco, stage_tied hco sp rest T c c' nv hT hG hc'⟩

/-- Stage 0's batching coin: the drawn `x_bat` is the declared one (BAT's `x` in the entry tie). -/
theorem bat_eq {DeclC : Type} {declStages : DeclC → Nat → StageC} {d : DeclC} {st : StageH}
    (hco : coins st = declStages d 0) : (coins st).bat = (declStages d 0).bat := by
  rw [hco]

end FlashVerify.Lane.Prox.K12CoinTie
