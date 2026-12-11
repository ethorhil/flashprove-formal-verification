import Johnson.Top.Fire.Code.VerifyVFastD
import OnBytes.Tie.TraceStrict
import OnBytes.TypedOracleCompiler.Run.ChainERead

/-!
# Seat L, W-L-2: the entry string `piLE` from the link chain's witnesses

`piLE e` (`Johnson/Top/Fire/Code/VerifyVFastD.lean:100`) is `assembleW (ckP .two) ds frS.P.T.a xs dec
e.cfg e.o e.tab e.tx` (`Johnson/RunOne/StrictLinkW.lean:52`). It is `some` exactly when the chain as
read has a run value and its rounds' plain parts can be typed; then every field is fixed.

* `assembleW_eq`: at `o.run = some run` and `plainsSL C ds o.rounds.toList = some pl`, `assembleW` is
  `some` of the written record.
* `assembleW_some`: the same as an existence with the field equations (salt, roots, plains, ext,
  rtreq, slot, path, rsalt, own opens).
* `assembleW_inv`: conversely, a `some π` comes only from those two conditions, and `π` is the record.
* `piLE_some`, `piLE_inv`: the two at `piLE` (by definition `piLE` is `assembleW`), the forms
  `armLAt_of`'s premise `hπ` takes.
* `piLE_of_read`: the run value from one yes of the strict reader `Fmt.readChainX` (upstream
  `OnBytes.Tie.readX_run`) at a chain description with random bytes; with the typed plain parts this
  gives `piLE e = some πL`. The two hypotheses `hread`, `hpl` are literally the fields `read` and
  `plains` of upstream's `TypedOracleCompiler.Run.PQ.ReadE … pls S e.o` (`ChainERead.lean:101`), the
  bundle `chain_one_read` consumes, so the same `pls` feeds the chain fact and `πL.plains`.
-/

set_option autoImplicit false

noncomputable section

namespace Johnson.RunOne.StrictW
open Rom Prob _root_.Compile TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run.PQ (View SgX weX CK XO)
open _root_.Run (bytesToBits bytesToDig rootsB)
open TypedOracleCompiler.Slice
open OnBytes.Flat (linkSkeletonOfRoundData)
open Johnson.RunOne.StrictB

section
variable (C : CK) (ds : List PQ.RD) (a : ℕ) (xs : List XO) {X : Type} (dec : X → View → Bool)

/-- **`assembleW` at its two `some` conditions** is the written record. By unfolding. -/
theorem assembleW_eq (cfg : ByteArray) (o : _root_.Fmt.ChainOut) (tab tx : Tab) (run : ByteArray)
    (pl : _) (hr : o.run = some run) (hp : PQ.plainsSL C ds o.rounds.toList = some pl) :
    assembleW C ds a xs dec cfg o tab tx =
      some ({ salt := bytesToBits run
              roots := (rootsB o).map bytesToDig
              plains := ((), pl)
              opens := fun p => match p with
                | .inl e => e.elim
                | .inr q => opLS C (lookE run tab) 0 ds q
              ext := extE a cfg tx
              rtreq := fun _ => false
              slot := 0
              path := []
              rsalt := [] } : OneProtocolProof 256 (linkSkeletonOfRoundData C ds a xs dec).up) := by
  unfold assembleW
  rw [hr, hp]
  rfl

/-- **`assembleW` is `some`, with its fields**, at its two conditions: the chain as read has a run
value, and its rounds' plain parts are typed. -/
theorem assembleW_some (cfg : ByteArray) (o : _root_.Fmt.ChainOut) (tab tx : Tab) (run : ByteArray)
    (pl : _) (hr : o.run = some run) (hp : PQ.plainsSL C ds o.rounds.toList = some pl) :
    ∃ π : OneProtocolProof 256 (linkSkeletonOfRoundData C ds a xs dec).up,
      assembleW C ds a xs dec cfg o tab tx = some π ∧
      π.salt = bytesToBits run ∧ π.roots = (rootsB o).map bytesToDig ∧ π.plains = ((), pl) ∧
      π.ext = extE a cfg tx ∧ π.rtreq = (fun _ => false) ∧
      π.slot = 0 ∧ π.path = [] ∧ π.rsalt = [] ∧
      (∀ q, π.opens (.inr q) = opLS C (lookE run tab) 0 ds q) :=
  ⟨_, assembleW_eq C ds a xs dec cfg o tab tx run pl hr hp,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Conversely**: `assembleW` gives `some π` only at the two conditions, and `π` is the record. -/
theorem assembleW_inv (cfg : ByteArray) (o : _root_.Fmt.ChainOut) (tab tx : Tab)
    (π : OneProtocolProof 256 (linkSkeletonOfRoundData C ds a xs dec).up)
    (h : assembleW C ds a xs dec cfg o tab tx = some π) :
    ∃ run pl, o.run = some run ∧ PQ.plainsSL C ds o.rounds.toList = some pl ∧
      assembleW C ds a xs dec cfg o tab tx =
        some ({ salt := bytesToBits run
                roots := (rootsB o).map bytesToDig
                plains := ((), pl)
                opens := fun p => match p with
                  | .inl e => e.elim
                  | .inr q => opLS C (lookE run tab) 0 ds q
                ext := extE a cfg tx
                rtreq := fun _ => false
                slot := 0
                path := []
                rsalt := [] } : OneProtocolProof 256 (linkSkeletonOfRoundData C ds a xs dec).up) := by
  have h' := h
  unfold assembleW at h'
  split at h'
  · refine ⟨_, _, by assumption, by assumption, ?_⟩
    exact assembleW_eq C ds a xs dec cfg o tab tx _ _ (by assumption) (by assumption)
  · cases h'

end
end Johnson.RunOne.StrictW

namespace VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
  TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (bodyS SOf)

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull)
  (sB : Params.LinBindingShape) (early : X → X)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → PQ.View → Bool)

local notation "LKe" => linkProtocolOfRoundData (ckP _root_.Fmt.Fld.two) ds frS.P.T.a xs dec
local notation "ALe" => _root_.Run.Twin.allLo (SOf (ckP _root_.Fmt.Fld.two) ds)
local notation "LV" => LvOf DK DP runK runP rK rP sB.logLeaves early LKe

/-- **W-L-2: the entry string exists, with its fields.** At the chain's run value
(`e.o.run = some run`) and typed plain parts, `piLE e = some πL`, where `πL`'s salt is the run
value's bits, its roots the chain's roots, its plains `((), pl)`, its slot `0`, and its path and slot
salt empty. -/
theorem piLE_some (e : EntryIn) (run : ByteArray) (pl : _) (hr : e.o.run = some run)
    (hp : TypedOracleCompiler.Run.PQ.plainsSL (ckP .two) ds e.o.rounds.toList = some pl) :
    ∃ πL : OneProtocolProof 256 (batLV LV ALe),
      piLE DK DP runK runP rK rP sB early ds xs dec e = some πL ∧
      πL.salt = bytesToBits run ∧ πL.roots = (rootsB e.o).map bytesToDig ∧ πL.plains = ((), pl) ∧
      πL.ext = TypedOracleCompiler.Slice.extE frS.P.T.a e.cfg e.tx ∧ πL.rtreq = (fun _ => false) ∧
      πL.slot = 0 ∧ πL.path = [] ∧ πL.rsalt = [] :=
  let ⟨π, h, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    Johnson.RunOne.StrictW.assembleW_some (ckP .two) ds frS.P.T.a xs dec e.cfg e.o e.tab e.tx run pl
      hr hp
  ⟨π, h, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The entry string's fields from `hπ`**: `piLE e = some πL` only at a run value and typed plain
parts, and then `πL` has the fields of `piLE_some`. -/
theorem piLE_inv (e : EntryIn) (πL : OneProtocolProof 256 (batLV LV ALe))
    (hπ : piLE DK DP runK runP rK rP sB early ds xs dec e = some πL) :
    ∃ run pl, e.o.run = some run ∧
      TypedOracleCompiler.Run.PQ.plainsSL (ckP .two) ds e.o.rounds.toList = some pl ∧
      πL.salt = bytesToBits run ∧ πL.roots = (rootsB e.o).map bytesToDig ∧ πL.plains = ((), pl) ∧
      πL.ext = TypedOracleCompiler.Slice.extE frS.P.T.a e.cfg e.tx ∧ πL.rtreq = (fun _ => false) ∧
      πL.slot = 0 ∧ πL.path = [] ∧ πL.rsalt = [] := by
  obtain ⟨run, pl, hr, hp, -⟩ :=
    Johnson.RunOne.StrictW.assembleW_inv (ckP .two) ds frS.P.T.a xs dec e.cfg e.o e.tab e.tx πL hπ
  obtain ⟨π, h, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    Johnson.RunOne.StrictW.assembleW_some (ckP .two) ds frS.P.T.a xs dec e.cfg e.o e.tab e.tx run pl
      hr hp
  have hπ' : πL = π := Option.some.inj (hπ.symm.trans h)
  subst hπ'
  exact ⟨run, pl, hr, hp, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **W-L-2 from the link chain's witnesses.** Premises:
* `hread` — (b) the read chain's guarantee: one yes of the strict reader `Fmt.readChainX` returned the
  entry's chain `e.o` (field `read` of upstream's `ReadE … pls S e.o`);
* `hR` — (c) a public-file fact, the link chain's description has random bytes (`S.base.rand ≠
  .none`): plan-decidable; at an abstract description a named hypothesis;
* `hpl` — (b) the read chain's guarantee: the rounds read have typed plain parts `pls` (field
  `plains` of the same `ReadE`).
Then `piLE e = some πL` with the fields of `piLE_some` at `pls` and some run value `run`. -/
theorem piLE_of_read (h : _root_.Run.HId) (S : _root_.Fmt.SpecX) (e : EntryIn) (pls : _)
    (hread : ∃ seen b i j, _root_.Fmt.readChainX (m := Id) h S seen b i = some (e.o, j))
    (hR : S.base.rand ≠ .none)
    (hpl : TypedOracleCompiler.Run.PQ.plainsSL (ckP .two) ds e.o.rounds.toList = some pls) :
    ∃ (run : ByteArray) (πL : OneProtocolProof 256 (batLV LV ALe)),
      e.o.run = some run ∧
      piLE DK DP runK runP rK rP sB early ds xs dec e = some πL ∧
      πL.salt = bytesToBits run ∧ πL.roots = (rootsB e.o).map bytesToDig ∧ πL.plains = ((), pls) ∧
      πL.ext = TypedOracleCompiler.Slice.extE frS.P.T.a e.cfg e.tx ∧ πL.rtreq = (fun _ => false) ∧
      πL.slot = 0 ∧ πL.path = [] ∧ πL.rsalt = [] := by
  obtain ⟨seen, b, i, j, hx⟩ := hread
  obtain ⟨run, hr⟩ := OnBytes.Tie.readX_run h S seen b i e.o j hx hR
  obtain ⟨πL, H⟩ := piLE_some DK DP runK runP rK rP sB early ds xs dec e run pls hr hpl
  exact ⟨run, πL, hr, H⟩

/-- **W-L-2 from upstream's one-chain bundle.** The same as `piLE_of_read`, with `hread` and `hpl`
read off `A : ReadE … pls S e.o` (the hypothesis `chain_one_read` consumes, so the chain fact and
`πL.plains` share `pls`). Premises: `A` — (b) the read chain's guarantee; `hR` — (c) a public-file
fact, plan-decidable (the link chain's description has random bytes); a named hypothesis at an
abstract description. -/
theorem piLE_of_readE (S : _root_.Fmt.SpecX) (e : EntryIn) {I Y : Type}
    {Lf : Unit → TypedOracleCompiler.Iop.BatchProtocolWithLeafBody I Y} {K g early' late t cms x salt O
      embP pls}
    (A : TypedOracleCompiler.Run.PQ.ReadE Lf (ckP .two) K g early' late t cms x salt O ds embP pls S
      e.o)
    (hR : S.base.rand ≠ .none) :
    ∃ (run : ByteArray) (πL : OneProtocolProof 256 (batLV LV ALe)),
      e.o.run = some run ∧
      piLE DK DP runK runP rK rP sB early ds xs dec e = some πL ∧
      πL.salt = bytesToBits run ∧ πL.roots = (rootsB e.o).map bytesToDig ∧ πL.plains = ((), pls) ∧
      πL.ext = TypedOracleCompiler.Slice.extE frS.P.T.a e.cfg e.tx ∧ πL.rtreq = (fun _ => false) ∧
      πL.slot = 0 ∧ πL.path = [] ∧ πL.rsalt = [] :=
  piLE_of_read DK DP runK runP rK rP sB early ds xs dec (_root_.Fmt.HO O) S e pls A.read hR A.plains

end VerifiableInference.OnPublicFiles.SlotsBehindCutD

