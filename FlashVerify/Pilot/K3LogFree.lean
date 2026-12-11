import FlashVerify.Pilot.K3S

/-!
# Step 4.5 pilot: the tie's steps never read the side log (the one-consumer rule, on the model)

The forward `Compose.ChunkSpecR` asks a writing or carrying chunk for its segment **for every**
state behind its input digest, i.e. for every content of the closed log (contract.md section 14.9;
4.1's review of `2e165fa`). That holds when the sequence's steps never read the log: they depend on
the state only through its core and **append** to the log. Stated once on the model:

* `q3_step_log`: a step of `K3S.q3` from `s` is the step from `s` with an empty log, with `s`'s log
  put in front of what the step appended.
* `q3_runFrom_log`: the same for any run (so for every `Segment`); `q3_segment_log`: a segment from
  the empty-log state gives one from every log content, ending with that content followed by the
  appended events.
-/

namespace FlashVerify.Pilot.K3S

/-- The state with another log. -/
def withEv (s : K3S) (ev : List K3Log.Ev) : K3S := ⟨s.next, s.claim, s.eps, s.last, s.rho, s.r, s.fac, ev⟩

theorem tieStep_log (k : ℕ) (s : K3S) (c : Fmt.Chain) (msg : List UInt64) (d : Fmt.Drawn) :
    tieStep k s c msg d = (tieStep k (withEv s []) c msg d).map fun s' => withEv s' (s.ev ++ s'.ev) := by
  rcases d with ⟨el, ps, ts, dg⟩
  rcases k with _ | _ | _ | k <;> rcases el with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> unfold tieStep <;> dsimp only <;>
    (try split_ifs) <;>
    first
    | rfl
    | (simp only [Option.map_some, withEv, List.nil_append, List.append_assoc]; done)
    | (simp only [Option.map_some, withEv, List.nil_append, List.append_assoc]; rfl)

/-- **A step never reads the log**: it is the empty-log step with the log in front. -/
theorem q3_step_log (lab : ℕ) (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ) (k : ℕ) (s : K3S)
    (w : List UInt64 × ℕ) :
    (q3 lab kd wk Kb).step k s w =
      ((q3 lab kd wk Kb).step k (withEv s []) w).map fun s' => withEv s' (s.ev ++ s'.ev) := by
  show (match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.r⟩ (Transcript.Call.wordsBA w.1)
      (kd k) (wk k) w.2 (Kb k) with
    | none => none
    | some (c, blocks) => tieStep k s c w.1 _) =
    (match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.r⟩ (Transcript.Call.wordsBA w.1)
      (kd k) (wk k) w.2 (Kb k) with
    | none => none
    | some (c, blocks) => tieStep k (withEv s []) c w.1 _).map _
  split
  · rfl
  · exact tieStep_log _ _ _ _ _

theorem withEv_withEv (s : K3S) (a b : List K3Log.Ev) : withEv (withEv s a) b = withEv s b := rfl

/-- **A run never reads the log.** -/
theorem q3_runFrom_log (lab : ℕ) (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ)
    (ws : ∀ j, (q3 lab kd wk Kb).ω j) : ∀ (n k : ℕ) (s : K3S),
    (q3 lab kd wk Kb).runFrom ws k n s =
      ((q3 lab kd wk Kb).runFrom ws k n (withEv s [])).map fun s' => withEv s' (s.ev ++ s'.ev)
  | 0, k, s => by
    show some s = Option.map _ (some (withEv s []))
    cases s; simp [withEv]
  | n + 1, k, s => by
    simp only [Contract.SeqSpec.runFrom]
    rw [q3_step_log lab kd wk Kb k s (ws k)]
    cases h : (q3 lab kd wk Kb).step k (withEv s []) (ws k) with
    | none => rfl
    | some s1 =>
      show (q3 lab kd wk Kb).runFrom ws (k + 1) n (withEv s1 (s.ev ++ s1.ev)) =
        Option.map (fun s' => withEv s' (s.ev ++ s'.ev)) ((q3 lab kd wk Kb).runFrom ws (k + 1) n s1)
      rw [q3_runFrom_log lab kd wk Kb ws n (k + 1) (withEv s1 (s.ev ++ s1.ev)),
        q3_runFrom_log lab kd wk Kb ws n (k + 1) s1, withEv_withEv]
      rw [Option.map_map]
      congr 1
      funext t
      simp only [Function.comp, withEv, List.append_assoc]

/-- **The one-consumer rule on the model**: a segment from a state with an empty log gives a segment
from the same core with **any** log content, which ends with that content followed by the same
appended events. So a chunk of `q3` proves its segment for every closed-log content. -/
theorem q3_segment_log (lab : ℕ) (kd : ℕ → Fmt.Kind) (wk Kb : ℕ → ℕ) (k₁ k₂ : ℕ) (s s' : K3S)
    (h : (q3 lab kd wk Kb).Segment k₁ k₂ (withEv s []) s') (ev : List K3Log.Ev) :
    (q3 lab kd wk Kb).Segment k₁ k₂ (withEv s ev) (withEv s' (ev ++ s'.ev)) := by
  obtain ⟨ws, hw⟩ := h
  refine ⟨ws, ?_⟩
  rw [q3_runFrom_log, withEv_withEv, hw]
  rfl

end FlashVerify.Pilot.K3S
