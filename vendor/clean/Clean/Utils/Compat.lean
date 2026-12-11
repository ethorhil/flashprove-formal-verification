/-! Lemmas that Lean core has in v4.35 but not in v4.29.1, copied from v4.35 `Init`. -/
universe u
theorem dite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t : c → α} {e : ¬ c → α} : (dite c t e) = t hc :=
  match h with
  | isTrue  _   => rfl
  | isFalse hnc => absurd hc hnc
theorem dite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t : c → α} {e : ¬ c → α} : (dite c t e) = e hnc :=
  match h with
  | isTrue hc   => absurd hc hnc
  | isFalse _   => rfl
theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t e : α} : (ite c t e) = e :=
  match h with
  | isTrue hc   => absurd hc hnc
  | isFalse _   => rfl
theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} : (ite c t e) = t :=
  match h with
  | isTrue  _   => rfl
  | isFalse hnc => absurd hc hnc
@[simp] theorem Vector.foldlM_toList {m : Type _ → Type _} {α β : Type _} {n : Nat} [Monad m]
    {f : β → α → m β} {init : β} {xs : Vector α n} :
    xs.toList.foldlM f init = xs.foldlM f init := by
  rcases xs with ⟨arr, h⟩
  first
  | exact Array.foldlM_toList
  | simp [Vector.foldlM, Vector.toList, Array.foldlM_toList]
  | rfl
