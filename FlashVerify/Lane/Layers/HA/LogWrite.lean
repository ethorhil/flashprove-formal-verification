import FlashVerify.Pilot.LogTable
import FlashVerify.Pilot.K3Cells

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G1: `LogWrite`, slot writes absorbed into the running log handle

**MS-1 r2 (Fable review, lead 6e0e842) changes G1:** inside a chunk the ledger is **write-only**.
There is no ledger table and no pull-to-read. A writer absorbs its writes `(slot, v, factor)` into
the running log handle that the chunk carries in `C` (digest, open tail), in 10-cell blocks
through the pilot's `LogAppend`/`LogTable.Pull`. A value read later in the same chunk rides in the
carried cells `C` (or is a premise from an entry blob); the next chunk gets the handle at the cut.

A write is coded as the pilot's `K3Log.Ev.write j v f`: **8 cells** `[0, j, v, f]` (tag 0, the
slot, the shown value, the factor), so the log's stream is the events' `Ser` codes, as in the K3
pilot (`K3Log.kStream`).

* `WCell`: one write's cells; `WIn n`: the handle, `n` writes, the claimed new handle (a hint).
* **`LogWrite t n`** (`10 ≤ t + 8 n`, at least one block closes): one `LogTable.Pull t (8 n)`,
  no other cells. `Spec t`: `LogAppend.Spec` of the handle, the tail length `t` (a plan constant
  per position, MS-1 `aux`) and the writes' cells. Sound with no assumption.
* **`LogWriteTail t n`** (`t + 8 n < 10`, nothing closes): no cell, no constraint; the new tail is
  wiring. Same `Spec t`, sound when the handle's digest words are `Ok` (the carried handle's are).
* Spec side:
  - `view_append`: for any `Log.splitOf` state whose stream grows by the written cells, the
    `LogAppend.Spec` gives the new state's digest, closed-block count (`+ (t + L) / 10`) and tail:
    the cut cells' log fields.
  - `evF_enc`: cells that mean upstream's writes `(j, y, m)` are exactly the `Ser` codes of
    `K3Log.Ev.write j y m` (via `K3Cells.write_cells`), so the stream grows by
    `(ws.map evOfW).flatMap Ser.enc`, and `K3Log.writesOf` reads the writes back
    (`writesOf_map`).
  - `take_eq`: K5's `take n` on free slots is the run `runW F.next v 1` (factor 1) at the counter.
    End values (factor β) are `hideRun sEnd v β` = `runW sEnd v β` by `K3Tie.hideRun_eq`.
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3 (Ext toE)
open FlashVerify.Narrow (Word)
open FlashVerify.Draw (P P_eq)
open FlashVerify.Pilot
open FlashVerify.Pilot.LogAppend (Out cat)
open FlashVerify.Log (chunks10 blockBytes splitOf)
open FlashVerify.Contract (logDigest)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Round (tw)

/-! ## 1. Cells -/

/-- **One slot write**: the slot, the shown value, the factor. -/
structure WCell (F : Type) where
  j : F
  v : Ext F
  f : Ext F
deriving ProvableStruct

/-- A write's 8 log cells (as expressions): tag 0, slot, value, factor. -/
def wV (w : Var WCell (F P)) : Vector (Expression (F P)) 8 :=
  #v[0, w.j, w.v.c0, w.v.c1, w.v.c2, w.f.c0, w.f.c1, w.f.c2]

/-- A write's 8 log cells (as values). -/
def wF (w : WCell (F P)) : Vector (F P) 8 :=
  #v[0, w.j, w.v.c0, w.v.c1, w.v.c2, w.f.c0, w.f.c1, w.f.c2]

/-- The cells of `n` writes, in order. -/
def evV {n : ℕ} (ws : Vector (Var WCell (F P)) n) : Vector (Expression (F P)) (n * 8) :=
  (ws.map wV).flatten

def evF {n : ℕ} (ws : Vector (WCell (F P)) n) : Vector (F P) (n * 8) := (ws.map wF).flatten

theorem eval_wV (env : Environment (F P)) (w : Var WCell (F P)) :
    (wV w).map (Expression.eval env) = wF (ProvableStruct.eval env w) := by
  simp [wV, wF, circuit_norm, explicit_provable_type]

theorem eval_evV {n : ℕ} (env : Environment (F P)) (ws : Vector (Var WCell (F P)) n) :
    (evV ws).map (Expression.eval env) = evF (ws.map (ProvableStruct.eval env)) := by
  unfold evV evF
  rw [Vector.map_flatten, Vector.map_map, Vector.map_map]
  congr 1
  apply Vector.map_congr_left
  intro w _
  exact eval_wV env w

theorem eval_ws {n : ℕ} (env : Environment (F P)) (ws : Var (ProvableVector WCell n) (F P)) :
    (eval env ws : Vector (WCell (F P)) n) = ws.map (ProvableStruct.eval env) := by
  rw [eval_vector]
  congr 1
  funext w
  exact ProvableStruct.eval_eq_eval env w

/-! ## 2. The circuits -/

/-- The input: the running handle, the writes, the claimed new handle (the prover's hint). -/
structure WIn (n : ℕ) (F : Type) where
  h : Out F
  ws : Vector (WCell F) n
  o : Out F
deriving ProvableStruct

variable (t n : ℕ)

/-- **What a write leaves**: `LogAppend.Spec` of the handle with the writes' cells appended. -/
def Spec (i : WIn n (F P)) (o : Out (F P)) : Prop :=
  LogAppend.Spec t ⟨i.h.dig, i.h.tl, evF i.ws⟩ o

/-- The digest words are `Ok` (what the carried handle has). -/
def OkH (h : Out (F P)) : Prop := ∀ k : Fin 4, h.dig[k].Ok

namespace LogWrite

def main (x : Var (WIn n) (F P)) : Circuit (F P) (Var Out (F P)) :=
  LogTable.Pull.circuit t (n * 8) ⟨⟨x.h.dig, x.h.tl, evV x.ws⟩, x.o⟩

instance elaborated : ElaboratedCircuit (F P) (WIn n) Out (main t n) := by
  elaborate_circuit

theorem soundness : GeneralFormalCircuit.Soundness (Input := WIn n) (Output := Out) (F P)
    (main t n) (fun _ _ => True) (fun i o _ => Spec t n i o) := by
  circuit_proof_start [main, LogTable.Pull.circuit, LogTable.Pull.main, LogTable.logChannel]
  obtain ⟨⟨hd, htl⟩, hws, ⟨hod, hotl⟩⟩ := h_input
  have e : Vector.map (Expression.eval env) (evV input_var_ws) = evF input_ws := by
    rw [eval_evV, ← hws, eval_ws]
  simp only [e] at h_holds
  exact h_holds

theorem completeness : GeneralFormalCircuit.Completeness (Input := WIn n) (Output := Out) (F P)
    (main t n) (fun i _ _ => Spec t n i i.o) (fun i o _ => Spec t n i o) := by
  circuit_proof_start [main, LogTable.Pull.circuit, LogTable.Pull.main, LogTable.logChannel]
  obtain ⟨⟨hd, htl⟩, hws, ⟨hod, hotl⟩⟩ := h_input
  have e : Vector.map (Expression.eval env.toEnvironment) (evV input_var_ws) = evF input_ws := by
    rw [eval_evV, ← hws, eval_ws]
  simp only [e]
  exact ⟨h_assumptions, h_assumptions⟩

end LogWrite

/-- **G1 `LogWrite t n`**: `n` slot writes absorbed into the running handle, with `(t + 8 n) / 10`
blocks closed (one `LogTable.Pull`; for `10 ≤ t + 8 n`). Sound with no assumption; the honest
prover's hint is the true update. -/
def LogWrite : GeneralFormalCircuit (F P) (WIn n) Out where
  main := LogWrite.main t n
  elaborated := LogWrite.elaborated t n
  Spec i o _ := Spec t n i o
  ProverAssumptions i _ _ := Spec t n i i.o
  ProverSpec i o _ := Spec t n i o
  soundness := LogWrite.soundness t n
  completeness := LogWrite.completeness t n

namespace LogWriteTail

/-- The new open tail: the old tail's `t` cells, then the writes' cells, zeros after. -/
def tlV (x : Var (WIn n) (F P)) : Vector (Expression (F P)) 10 :=
  Vector.ofFn fun k => if k.val < t + n * 8 then (cat t x.h.tl (evV x.ws)).getD k.val 0 else 0

def main (x : Var (WIn n) (F P)) : Circuit (F P) (Var Out (F P)) :=
  return ⟨x.h.dig, tlV t n x⟩

instance elaborated : ElaboratedCircuit (F P) (WIn n) Out (main t n) := by
  elaborate_circuit

variable {t n}

theorem spec_tail (hs : t + n * 8 < 10) (i : WIn n (F P)) (hok : OkH i.h) (tl : Vector (F P) 10)
    (htl : ∀ k : Fin 10, k.val < t + n * 8 → tl[k] = (cat t i.h.tl (evF i.ws)).getD k.val 0) :
    Spec t n i ⟨i.h.dig, tl⟩ := by
  have hlen := LogAppend.cat_length t (by omega) i.h.tl (evF i.ws)
  have hch := LogAppend.chunks10_lt (cat t i.h.tl (evF i.ws)) (by omega)
  refine ⟨hok, ?_, ?_⟩
  · rw [hch]; rfl
  · rw [hch, Nat.mod_eq_of_lt hs]
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro k h1 h2
      have hk : k < t + n * 8 := by simp at h1; omega
      simp only [List.getElem_take, Vector.getElem_toList]
      have e := htl ⟨k, by omega⟩ hk
      simp only [Fin.getElem_fin] at e
      rw [e, List.getD_eq_getElem _ _ (by omega)]

theorem eval_cat (env : Environment (F P)) (tl : Vector (Expression (F P)) 10)
    (ws : Vector (Var WCell (F P)) n) (k : ℕ) :
    Expression.eval env ((cat t tl (evV ws)).getD k 0) =
      (cat t (tl.map (Expression.eval env)) (evF (ws.map (ProvableStruct.eval env)))).getD k 0 := by
  rw [← eval_evV, ← LogAppend.cat_map, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases (cat t tl (evV ws))[k]? <;> rfl

theorem soundness (hs : t + n * 8 < 10) :
    GeneralFormalCircuit.Soundness (Input := WIn n) (Output := Out) (F P)
    (main t n) (fun i _ => OkH i.h) (fun i o _ => Spec t n i o) := by
  circuit_proof_start [main]
  obtain ⟨⟨hd, htl⟩, hws, -⟩ := h_input
  refine spec_tail hs ⟨⟨input_h_dig, input_h_tl⟩, input_ws, ⟨input_o_dig, input_o_tl⟩⟩ h_assumptions _ ?_
  intro k hk
  simp only [tlV, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [if_pos hk, eval_cat, htl, ← eval_ws, hws]

theorem completeness (hs : t + n * 8 < 10) :
    GeneralFormalCircuit.Completeness (Input := WIn n) (Output := Out) (F P)
    (main t n) (fun i _ _ => OkH i.h) (fun i o _ => Spec t n i o) := by
  circuit_proof_start [main]
  obtain ⟨⟨hd, htl⟩, hws, -⟩ := h_input
  refine spec_tail hs ⟨⟨input_h_dig, input_h_tl⟩, input_ws, ⟨input_o_dig, input_o_tl⟩⟩ h_assumptions _ ?_
  intro k hk
  simp only [tlV, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [if_pos hk, eval_cat, htl, ← eval_ws, hws]

end LogWriteTail

/-- **G1 `LogWriteTail t n`** (`t + 8 n < 10`): the writes join the open tail; no block closes, so
no cell and no constraint. Sound when the carried digest is `Ok`. -/
def LogWriteTail (hs : t + n * 8 < 10) : GeneralFormalCircuit (F P) (WIn n) Out where
  main := LogWriteTail.main t n
  elaborated := LogWriteTail.elaborated t n
  Assumptions i _ := OkH i.h
  Spec i o _ := Spec t n i o
  ProverAssumptions i _ _ := OkH i.h
  ProverSpec i o _ := Spec t n i o
  soundness := LogWriteTail.soundness hs
  completeness := LogWriteTail.completeness hs

/-! ## 3. Spec side: the log view after the writes -/

variable {t n}

/-- **The log view after an append** (any `Log.splitOf` state): if the handle is the state's view
(digest of the closed blocks, open tail of `t` cells) and the stream grows by the cells `ev`, then
`LogAppend.Spec` gives the new state's view: the new digest, `(t + L) / 10` more closed blocks, the
new tail of `(t + L) % 10` cells. These are the cut cells' log fields (MS-1 `C`). -/
theorem view_append {S C : Type} (compact : S → Option C) (stream : S → List (F P))
    (hinj : ∀ s s' c, compact s = some c → compact s' = some c → stream s = stream s' → s = s')
    (s s' : S) {L : ℕ} (ht : t < 10) (h : Out (F P)) (ev : Vector (F P) L) (o : Out (F P))
    (hs : stream s' = stream s ++ ev.toList)
    (hdig : wordsBA (h.dig.toList.map Word.toU) = logDigest ((splitOf compact stream hinj).closed s 0))
    (htail : (splitOf compact stream hinj).tail s 0 = h.tl.toList.take t)
    (hlog : LogAppend.Spec t ⟨h.dig, h.tl, ev⟩ o) :
    wordsBA (o.dig.toList.map Word.toU) = logDigest ((splitOf compact stream hinj).closed s' 0) ∧
      ((splitOf compact stream hinj).closed s' 0).length =
        ((splitOf compact stream hinj).closed s 0).length + (t + L) / 10 ∧
      (splitOf compact stream hinj).tail s' 0 = o.tl.toList.take ((t + L) % 10) := by
  obtain ⟨hc, htl⟩ := LogAppend.split_append compact stream hinj s s' ev.toList hs
  have hcat : (splitOf compact stream hinj).tail s 0 ++ ev.toList = cat t h.tl ev := by
    rw [htail]; rfl
  rw [hcat] at hc htl
  obtain ⟨-, hd, htl2⟩ := hlog
  have hlen := LogAppend.cat_length t ht h.tl ev
  have hch := LogAppend.chunks10_slices ((t + L) / 10) (cat t h.tl ev) (by rw [hlen]; omega)
    (by rw [hlen]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, LogAppend.logDigest_append, ← hdig]
    exact hd
  · rw [hc, List.length_append, List.length_map, hch]
    simp [LogAppend.slices]
  · rw [htl]
    exact htl2.symm

/-! ## 4. Spec side: the writes' cells are the events' codes -/

open FlashVerify.Pilot.K3Log (Ev evOfW writesOf writesOf_map)
open FlashVerify.Pilot.K3Tie (W)

/-- A write's cells mean the upstream write `(j, y, m)`. -/
def Means (c : WCell (F P)) (w : W) : Prop :=
  c.j = (w.1 : F P) ∧ toE c.v = tw w.2.1 ∧ toE c.f = tw w.2.2

theorem wF_enc (c : WCell (F P)) (w : W) (h : Means c w) :
    (wF c).toList = (Ser.enc (evOfW w)).map (fun (n : ℕ) => (n : F P)) := by
  obtain ⟨hj, hv, hf⟩ := h
  rw [show evOfW w = Ev.write w.1 w.2.1 w.2.2 from rfl, K3Cells.write_cellsP w.1 hv hf, ← hj]
  rfl

theorem toList_flat {α : Type} {m k : ℕ} (xss : Vector (Vector α k) m) :
    xss.flatten.toList = (xss.toList.map Vector.toList).flatten := by
  rcases xss with ⟨xs, h⟩
  simp [Vector.toList, Array.toList_flatten, Function.comp_def]
  rfl

theorem evF_toList {n : ℕ} (ws : Vector (WCell (F P)) n) :
    (evF ws).toList = ws.toList.flatMap fun c => (wF c).toList := by
  rw [evF, toList_flat, Vector.toList_map, List.map_map, List.flatMap]
  rfl

/-- **The writes' cells are the events' codes**: cells meaning the upstream writes `us` (in order)
are the stream cells of `us.map evOfW`; `K3Log.writesOf` reads `us` back. -/
theorem evF_enc {n : ℕ} (ws : Vector (WCell (F P)) n) (us : List W)
    (h : List.Forall₂ Means ws.toList us) :
    (evF ws).toList = ((us.map evOfW).flatMap Ser.enc).map (fun (n : ℕ) => (n : F P)) := by
  rw [evF_toList]
  generalize ws.toList = l at h
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, List.map_append, wF_enc _ _ hm, ih]

theorem writesOf_enc (us : List W) : writesOf (us.map evOfW) = us := writesOf_map us

end FlashVerify.Lane.Layers.HA
