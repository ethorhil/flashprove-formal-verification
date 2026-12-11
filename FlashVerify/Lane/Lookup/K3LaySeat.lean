import FlashVerify.Lane.Lookup.K3ForK4
import Johnson.Stored.HeadSeatAt
import Johnson.Desc.First.Look.K3Seat

/-!
# K3-lay: the seat K6 reads, and K3's exit position facts

K6 (Head lane, `K6Hear.FromK3Lay6`) needs at its entry record `s` the seat
`∃ g, Head.given p L s = .ok g`. This file gives that seat from K3's decide at the calls' seat
(`seatCalls`), and the position facts of the 4.7 join table at K3's exit.

1. `decideVia_calls`: the K3 decide at `seatCalls claim` passes its four tests (a ledger `F`;
   nothing heard yet; no rows owed, `noneWaits`; `F.next = p.first`) and lays
   `(s.putFork G).hearLook fo` for a `hearVia` return `(fo, G)`. `put_calls`: that record has
   ledger `G`, heard `fo`, and keeps `rowsOwed`, `out` and `failed`. `decideVia_lay` (layers' link:
   `here = .lay {a with F := G, fo := some fo, lookHeard := some fo}`) and `decideVia_head` (head's
   link, opened: `here = .head {a with F := G, lookHeard := some fo}`).
2. The seat: `given_ok` (any `Head.Seat`: the lookup's points are the record's, a token was heard,
   and the plan test `seatSh`), `given_mkHeard` (at a record K3 lays), `given_seatAt` (at the stored
   head seat `Head.seatAt`), `given_decide` (from K3's decide).
3. The form (answer to the brief's item 3): a spec fact over K3's segment; no circuit check.
   `Entry3` must contain `s.out.reply.isSome` (laid by the reply block at the head's link's first
   place: premise (b), its exit) and the decide's success on the segment; the plan test
   `seatSh p h₀` at the stored head plan and K3's head place shape is premise (c).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Lookup.K3LaySeat

open OnBytes (E)
open OnBytes.Model (Aff Fork)
open OnBytes.Model.Forest (Shape Heard)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K3 (seatCalls faceOf)
open VerifiableInference.Desc.K3.Law (hearVia decideVia)

/-! ## 1. The K3 decide at the calls' seat -/

theorem need_true {n : String} {b : Bool} {u : Unit}
    (h : VerifiableInference.Desc.need n b = .ok u) : b = true := by
  cases b
  · simp [VerifiableInference.Desc.need] at h
  · rfl

/-- **The K3 decide at the calls' seat**: its four tests pass, and it lays `hearLook` of a
`hearVia` return behind `putFork`. -/
theorem decideVia_calls {Cl : Type} (claim : Aff → Cl) (p : VerifiableInference.Desc.First.Look.P)
    (s s' : S) (rs : List Fmt.RoundView) (h : decideVia (seatCalls claim) p s rs = .ok s') :
    ∃ (F G : Fork) (fo : Heard), s.fork? = some F ∧ s.lookHeard? = none ∧
      VerifiableInference.Desc.First.Tape.RowsOwed.noneWaits s.rowsOwed = true ∧
      F.next = p.first ∧ hearVia p F rs = some (fo, G) ∧ s' = (s.putFork G).hearLook fo := by
  unfold decideVia at h
  obtain ⟨F, hF, h⟩ := K3ForK4.bind_ok h
  obtain ⟨_, h1, h⟩ := K3ForK4.bind_ok h
  obtain ⟨_, h2, h⟩ := K3ForK4.bind_ok h
  obtain ⟨_, h3, h⟩ := K3ForK4.bind_ok h
  obtain ⟨x, hx, h⟩ := K3ForK4.bind_ok h
  refine ⟨F, x.2, x.1, K3ForK4.named_ok hF, Option.isNone_iff_eq_none.1 (need_true h1),
    need_true h2, beq_iff_eq.1 (need_true h3), K3ForK4.named_ok hx, (Except.ok.inj h).symm⟩

/-- **What the calls' seat's put leaves**, at a record with a ledger and nothing heard: ledger `G`,
heard `fo`; `rowsOwed`, `out` and `failed` kept. -/
theorem put_calls (s : S) (F G : Fork) (fo : Heard) (hF : s.fork? = some F)
    (hn : s.lookHeard? = none) :
    ((s.putFork G).hearLook fo).fork? = some G ∧ ((s.putFork G).hearLook fo).lookHeard? = some fo ∧
      ((s.putFork G).hearLook fo).rowsOwed = s.rowsOwed ∧ ((s.putFork G).hearLook fo).out = s.out ∧
      ((s.putFork G).hearLook fo).failed = s.failed := by
  cases hh : s.here with
  | between => simp [S.fork?, hh] at hF
  | fin _ => simp [S.fork?, hh] at hF
  | mem _ => simp [S.fork?, hh] at hF
  | lay a =>
    simp only [S.lookHeard?, hh] at hn
    simp [S.putFork, S.hearLook, S.fork?, S.lookHeard?, hh, hn]
  | att a =>
    simp only [S.lookHeard?, hh] at hn
    simp [S.putFork, S.hearLook, S.fork?, S.lookHeard?, hh, hn]
  | head a =>
    by_cases ho : a.opened
    · simp only [S.lookHeard?, hh, ho, if_true] at hn
      simp [S.putFork, S.hearLook, S.fork?, S.lookHeard?, hh, hn, ho]
    · simp [S.fork?, hh, ho] at hF

/-- **K3's decide in a layers' link** (the 4.7 join table's position facts): the record stands at
`.lay {a with F := G, fo := some fo, lookHeard := some fo}` for a `hearVia` return from `a.F`,
with `rowsOwed` kept and no rows owed. -/
theorem decideVia_lay {Cl : Type} (claim : Aff → Cl) (p : VerifiableInference.Desc.First.Look.P)
    (s s' : S) (rs : List Fmt.RoundView) (a : VerifiableInference.Desc.First.LayOwn)
    (ha : s.here = .lay a) (h : decideVia (seatCalls claim) p s rs = .ok s') :
    ∃ (G : Fork) (fo : Heard), hearVia p a.F rs = some (fo, G) ∧ a.F.next = p.first ∧
      a.lookHeard = none ∧
      s'.here = .lay { a with F := G, fo := some fo, lookHeard := some fo } ∧
      s'.rowsOwed = s.rowsOwed ∧ s'.out = s.out ∧
      VerifiableInference.Desc.First.Tape.RowsOwed.noneWaits s'.rowsOwed = true := by
  obtain ⟨F, G, fo, hF, hn, hw, hnx, hv, rfl⟩ := decideVia_calls claim p s s' rs h
  have hFa : F = a.F := by simp [S.fork?, ha] at hF; exact hF.symm
  subst hFa
  have hn' : a.lookHeard = none := by simpa [S.lookHeard?, ha] using hn
  obtain ⟨-, -, hr, ho, -⟩ := put_calls s a.F G fo hF hn
  refine ⟨G, fo, hv, hnx, hn', ?_, hr, ho, hr ▸ hw⟩
  simp [S.putFork, S.hearLook, ha, hn']

/-- **K3's decide in the head's link**: the link is opened and the record stands at
`.head {a with F := G, lookHeard := some fo}`, with `rowsOwed` kept. -/
theorem decideVia_head {Cl : Type} (claim : Aff → Cl) (p : VerifiableInference.Desc.First.Look.P)
    (s s' : S) (rs : List Fmt.RoundView) (a : VerifiableInference.Desc.First.HeadOwn)
    (ha : s.here = .head a) (h : decideVia (seatCalls claim) p s rs = .ok s') :
    ∃ (G : Fork) (fo : Heard), a.opened = true ∧ hearVia p a.F rs = some (fo, G) ∧
      a.F.next = p.first ∧ a.lookHeard = none ∧
      s'.here = .head { a with F := G, lookHeard := some fo } ∧
      s'.rowsOwed = s.rowsOwed ∧ s'.out = s.out ∧
      VerifiableInference.Desc.First.Tape.RowsOwed.noneWaits s'.rowsOwed = true := by
  obtain ⟨F, G, fo, hF, hn, hw, hnx, hv, rfl⟩ := decideVia_calls claim p s s' rs h
  have ho : a.opened = true := by
    by_contra hc
    simp [S.fork?, ha, hc] at hF
  have hFa : F = a.F := by simp [S.fork?, ha, ho] at hF; exact hF.symm
  subst hFa
  have hn' : a.lookHeard = none := by simpa [S.lookHeard?, ha, ho] using hn
  obtain ⟨-, -, hr, hout, -⟩ := put_calls s a.F G fo hF hn
  refine ⟨G, fo, ho, hv, hnx, hn', ?_, hr, hout, hr ▸ hw⟩
  simp [S.putFork, S.hearLook, ha, hn', ho]

/-! ## 2. The seat K6 reads -/

open VerifiableInference.Desc.Kinds in
/-- **The plan test behind the seat's third test** (class c: the head plan `p` and K3's place
shape `h` alone): the lookup's point keeps its last `ls + lt` coordinates, and each of the head's
six calls `c` is a call of the place whose key point has `lJ p.floor (callList c) + lt`
coordinates (`|zk[c]| = rK - (rK - iota c) + dT` at a laid record). -/
def seatSh (p : Head.Par) (h : Shape) : Bool :=
  letI := p.sizes
  decide (Norm.ls + Norm.lt ≤ h.dT) &&
    Head.callList.zipIdx.all fun c => decide (c.2 < h.NC) &&
      (h.rK - (h.rK - h.iota.getD c.2 0) + h.dT == Head.lJ p.floor c.1 + Norm.lt)

theorem mem_zipIdx_of_lt {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) :
    (l[i], i) ∈ l.zipIdx :=
  List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp [List.getElem_zipIdx]⟩

theorem fst_of_mem_zipIdx {α : Type} (l : List α) (c : α × ℕ) (hc : c ∈ l.zipIdx) :
    ∃ hi : c.2 < l.length, c.1 = l[c.2] := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < l.length := by simpa using hi
  exact ⟨by simpa [List.getElem_zipIdx] using hi', by simp [List.getElem_zipIdx]⟩

open VerifiableInference.Desc.Kinds in
/-- The calls' keys that `fromLookup` hands on are the head's call list, at any points. -/
theorem calls_snd [Head.Sizes] (fl : ℕ) (zx : Point) (zk : ℕ → Point) :
    (Head.fromLookup fl zx zk).calls.map (·.2) = Head.callList := by
  rfl

theorem named_some {α : Type} (n : String) (a : α) :
    VerifiableInference.Desc.named n (some a) = .ok a := rfl

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl

theorem need_bind_ok {α : Type} {n : String} {b : Bool} (hb : b = true)
    (f : Unit → Except String α) : (VerifiableInference.Desc.need n b >>= f) = f () := by
  subst hb; rfl

open VerifiableInference.Desc.Kinds in
/-- **The seat, at any `Head.Seat`**: the lookup's points are laid, a next token was heard, and
for each of the six calls the key point has `lJ + lt` coordinates and ends as the lookup's point. -/
theorem given_ok {T : Type} (p : Head.Par) (L : Head.Seat T) (t : T) (zx : Point)
    (zk : ℕ → Point) (hL : L.lookup t = some (zx, zk))
    (hy : (Reply.token L.toSeat t).isSome = true)
    (hc : ∀ c, c < 6 → letI := p.sizes;
      (zk c).size = Head.lJ p.floor (Head.callList.getD c []) + Norm.lt ∧
        (zk c).last (Norm.ls + Norm.lt) = zx.last (Norm.ls + Norm.lt)) :
    ∃ g, Head.given p L t = .ok g := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
  letI := p.sizes
  have key : ∀ c ∈ (Head.fromLookup p.floor zx zk).calls.zipIdx,
      c.1.2 = Head.callList.getD c.2 [] ∧ c.2 < 6 := by
    intro c hc'
    obtain ⟨hi, he⟩ := fst_of_mem_zipIdx _ c hc'
    have hl : (Head.fromLookup p.floor zx zk).calls.length = 6 := by
      have := congrArg List.length (calls_snd p.floor zx zk)
      simpa [Head.callList] using this
    refine ⟨?_, hl ▸ hi⟩
    rw [he]
    have e : ((Head.fromLookup p.floor zx zk).calls.map (·.2))[c.2]? = Head.callList[c.2]? := by
      rw [calls_snd p.floor zx zk]
    rw [List.getElem?_map, List.getElem?_eq_getElem hi] at e
    rw [List.getD_eq_getElem?_getD, ← e]
    rfl
  have hall : ((Head.fromLookup p.floor zx zk).calls.zipIdx.all fun c =>
      (zk c.2).size == Head.lJ p.floor c.1.2 + Norm.lt &&
        (zk c.2).last (Norm.ls + Norm.lt) == zx.last (Norm.ls + Norm.lt)) = true := by
    rw [List.all_eq_true]
    intro c hc'
    obtain ⟨h1, h2⟩ := key c hc'
    obtain ⟨h3, h4⟩ := hc c.2 h2
    rw [h1, h3, h4]
    simp
  unfold Head.given
  rw [hL, hy]
  simp only [named_some, ok_bind]
  exact ⟨_, need_bind_ok hall _⟩

/-- The laid record's lookup point has `dT` coordinates. -/
theorem zx_size (h : Shape) (g : VerifiableInference.Desc.K3.HeardG) (point : Array E) (form : Aff)
    (hp : point.size = h.v) : (K3Bridge.mkHeard h g point form).zx.size = h.dT := by
  show (point.extract 0 h.dT).size = h.dT
  rw [Array.size_extract, hp]
  unfold OnBytes.Model.Forest.Shape.v
  omega

/-- The laid record's call point `c < NC` is a front part of `rK - (rK - iota c)` coordinates
followed by the lookup point. -/
theorem zk_mkHeard (h : Shape) (g : VerifiableInference.Desc.K3.HeardG) (point : Array E)
    (form : Aff) (hp : point.size = h.v) (c : ℕ) (hc : c < h.NC) :
    ∃ A : Array E, (K3Bridge.mkHeard h g point form).zk.getD c #[] =
      A ++ (K3Bridge.mkHeard h g point form).zx ∧ A.size = h.rK - (h.rK - h.iota.getD c 0) := by
  refine ⟨(point.extract h.dT point.size).extract (h.rK - h.iota.getD c 0)
    (point.extract h.dT point.size).size, ?_, ?_⟩
  · show ((Array.range h.NC).map fun c =>
        (point.extract h.dT point.size).extract (h.rK - h.iota.getD c 0)
          (point.extract h.dT point.size).size ++ point.extract 0 h.dT).getD c #[] =
        _ ++ point.extract 0 h.dT
    simp [Array.getD, hc]
  · simp only [Array.size_extract, hp]
    unfold OnBytes.Model.Forest.Shape.v
    omega

open VerifiableInference.Desc.Kinds in
/-- **The seat at a record K3 laid** (any `Head.Seat` that reads the record `fo` as the lookup's
points): from the plan test `seatSh` and a heard token. -/
theorem given_mkHeard {T : Type} (p : Head.Par) (L : Head.Seat T) (t : T) (h : Shape)
    (g : VerifiableInference.Desc.K3.HeardG) (point : Array E) (form : Aff) (hp : point.size = h.v)
    (hL : L.lookup t = some ((K3Bridge.mkHeard h g point form).zx,
      fun c => (K3Bridge.mkHeard h g point form).zk.getD c #[]))
    (hy : (Reply.token L.toSeat t).isSome = true) (hP : seatSh p h = true) :
    ∃ g', Head.given p L t = .ok g' := by
  apply given_ok p L t _ _ hL hy
  intro c hc
  letI := p.sizes
  unfold seatSh at hP
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hP
  obtain ⟨hls, hcalls⟩ := hP
  have hcl : c < Head.callList.length := by simpa [Head.callList] using hc
  have hm := hcalls _ (mem_zipIdx_of_lt Head.callList c hcl)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨hNC, hsz⟩ := hm
  obtain ⟨A, hA, hAs⟩ := zk_mkHeard h g point form hp c hNC
  have hzx := zx_size h g point form hp
  refine ⟨?_, ?_⟩
  · rw [hA, Array.size_append, hAs, hzx, hsz, List.getD_eq_getElem _ _ hcl]
  · rw [hA]
    unfold Point.last
    exact K3ForK4.extract_append_last A _ _ (by rw [hzx]; exact hls)

open VerifiableInference.Desc.Kinds in
/-- **The seat at the stored head seat** (`Head.seatAt`, the proof file's): the record's heard
lookup value is a laid record, the next token was heard (`out.reply`), and the plan test. -/
theorem given_seatAt (p : Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ) (s : S) (h : Shape)
    (g : VerifiableInference.Desc.K3.HeardG) (point : Array E) (form : Aff) (hp : point.size = h.v)
    (hL : s.lookHeard? = some (K3Bridge.mkHeard h g point form)) (hy : s.out.reply.isSome = true)
    (hP : seatSh p h = true) :
    ∃ g', Head.given p (Head.seatAt h6 iU3) s = .ok g' := by
  apply given_mkHeard p _ s h g point form hp _ _ hP
  · show s.lookHeard?.map _ = _
    rw [hL]; rfl
  · show (s.out.reply.map _).isSome = true
    simpa using hy

open VerifiableInference.Desc.Kinds in
/-- **K3's decide at the calls' seat leaves the seat K6 reads**, at the stored head seat: from the
decide's success, a heard token at its entry (`out.reply`, laid at the head link's first place), the
place's shape `h` with `0 < h.v`, and the plan test `seatSh p h`. -/
theorem given_decide {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P)
    (p : Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ) (s s' : S) (rs : List Fmt.RoundView)
    (h : Shape) (hs : p3.shape = some h) (hv0 : 0 < h.v) (hP : seatSh p h = true)
    (hy : s.out.reply.isSome = true) (hd : decideVia (seatCalls claim) p3 s rs = .ok s') :
    ∃ g', Head.given p (Head.seatAt h6 iU3) s' = .ok g' := by
  obtain ⟨F, G, fo, hF, hn, -, -, hv, rfl⟩ := decideVia_calls claim p3 s s' rs hd
  obtain ⟨-, hL, -, hout, -⟩ := put_calls s F G fo hF hn
  obtain ⟨h', hs', -, -, g, hc, point, form, hk, -, rfl⟩ := (K3Place.hearVia_iff p3 F rs fo G).1 hv
  have hh : h' = h := Option.some.inj (hs'.symm.trans hs)
  subst hh
  obtain ⟨hp, -⟩ := K3ForK4.course_cEnd hv0 hc hk
  exact given_seatAt p h6 iU3 _ h' _ point form hp hL (by rw [hout]; exact hy) hP


end FlashVerify.Lane.Lookup.K3LaySeat
