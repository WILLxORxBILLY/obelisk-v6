
/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/Measurement.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/

/-
Obelisk Stage 3, Slice 2: `canon/measurement.md`, order, algebra and reading-validity
contracts.

Lean 4.34.0 core, no dependencies.

What is proved here:

* measurement 3.5: `G = vol(S \ C) ≥ 0`, with the additivity of volume taken as a hypothesis.
  Volume and measurability are not constructed in Lean core.
* measurement 5.3: for the candidate `L2_ext`, `L1 = 0` gives `L2_ext = 0`.
* measurement 8.1 to 8.3: `D_G = -ΔG`, and `D_G` is positive exactly when the gap shrinks.
* measurement 8.5: a strictly increasing function on the whole line with values between
  `-1` and `1` never takes the value `1` or `-1`. The hypothesis is the closed range
  `-1 ≤ n(x) ≤ 1`, which is how the proof in canon reads; with the open range of 8.4 the
  conclusion is immediate.
* The sign of `R_G` follows the sign of `D_G`. This follows from 8.4 (strictly increasing,
  `n(0) = 0`). It is not a numbered statement of canon.
* measurement 9.3 and 9.4: `0 ≤ L2_ext · G ≤ G`, and the product is not one-to-one.
* measurement 4.4, 8.7 and 10.2: operativity over the closed span `[t', t]` includes the
  earlier endpoint; operativity over the half-open window `(t', t]` does not give it.
* measurement 10.2 to 10.7 for a two-endpoint comparison: the categories as propositions
  over a record of inputs.

Two points that canon leaves open are not settled here:

* Whether a given candidate reading requires operativity is a field of the input record
  (`requiresOperativity`), as measurement 10.2 item 4 leaves it to the candidate.
* `SignUndetermined` encodes only the example of measurement 10.6, missing endpoint values.
  Nothing is asserted about what 10.6 is a subcase of in general.

The category theorems are about this record of inputs. Measurement 10.8 says the categories
are not a universal mandatory enumeration and set no precedence, and nothing here says
otherwise.
-/

namespace ObeliskV3

open Lean.Grind

/-! ### measurement 3.4, 3.5, 5.3, 8, 9: order and algebra -/

section Algebra

variable {α : Type} [CommRing α]

/-- measurement 3.5, item 1: if `vol(S) = vol(C) + vol(S \ C)` then `G = vol(S \ C)`. -/
theorem gap_eq_volume_outside_cone (volS volC volRest : α) (additive : volS = volC + volRest) :
    volS - volC = volRest := by grind

/-- measurement 3.5, item 2: `G = 0` exactly when `vol(S \ C) = 0`. -/
theorem gap_eq_zero_iff (volS volC volRest : α) (additive : volS = volC + volRest) :
    volS - volC = 0 ↔ volRest = 0 := by grind

/-- measurement 8.1: the forward difference `ΔQ(t', t) = Q(t) - Q(t')`. -/
def forwardDifference {T : Type} (Q : T → α) (t' t : T) : α := Q t - Q t'

/-- measurement 8.2: `D_G(t', t) = G(t') - G(t)`. -/
def dG {T : Type} (G : T → α) (t' t : T) : α := G t' - G t

/-- measurement 8.3: `D_G(t', t) = -ΔG(t', t)`. -/
theorem dG_eq_neg_forwardDifference {T : Type} (G : T → α) (t' t : T) :
    dG G t' t = - forwardDifference G t' t := by
  simp only [dG, forwardDifference]; grind

/-- measurement 8.2: exchanging the two moments reverses the sign of `D_G`. -/
theorem dG_swap {T : Type} (G : T → α) (t' t : T) : dG G t t' = - dG G t' t := by
  simp only [dG]; grind

/-- measurement 9.2: the candidate `V_product = L2 × L3`. -/
def vProduct (l2 l3 : α) : α := l2 * l3

end Algebra

section Order

variable {α : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- measurement 3.5, item 1: the gap is not negative. -/
theorem gap_nonneg (volS volC volRest : α) (additive : volS = volC + volRest)
    (rest_nonneg : 0 ≤ volRest) : 0 ≤ volS - volC := by grind

/-- measurement 5.3: for `L2_ext ∈ [0, 1]` with `L2_ext > 0` exactly when `L1 = 1`, `L1 = 0`
gives `L2_ext = 0`. -/
theorem l2ext_eq_zero_of_inoperative (l2ext : α) (l1 : Bool) (range : 0 ≤ l2ext ∧ l2ext ≤ 1)
    (positive_iff : 0 < l2ext ↔ l1 = true) (inoperative : l1 = false) : l2ext = 0 := by
  grind

/-- measurement 8.2: `D_G` is positive exactly when the later gap is smaller, zero exactly
when the two gaps are equal, negative exactly when the later gap is larger. -/
theorem dG_sign {T : Type} (G : T → α) (t' t : T) :
    (0 < dG G t' t ↔ G t < G t') ∧ (dG G t' t = 0 ↔ G t' = G t) ∧
    (dG G t' t < 0 ↔ G t' < G t) := by
  simp only [dG]; grind

/-- measurement 8.5: a strictly increasing `n` on the whole line with `-1 ≤ n(x) ≤ 1` never
takes the value `1` or `-1`. -/
theorem normalizer_never_reaches_bounds (n : α → α) (increasing : ∀ x y, x < y → n x < n y)
    (range : ∀ x, -1 ≤ n x ∧ n x ≤ 1) (x : α) : -1 < n x ∧ n x < 1 := by
  have h1 := increasing x (x + 1) (by grind)
  have h2 := increasing (x - 1) x (by grind)
  have r1 := range (x + 1)
  have r2 := range (x - 1)
  grind

/-- From measurement 8.4: a strictly increasing `n` with `n(0) = 0` has the sign of its
argument. Not a numbered statement of canon. -/
theorem normalizer_sign (n : α → α) (increasing : ∀ x y, x < y → n x < n y) (zero : n 0 = 0)
    (x : α) : (0 < n x ↔ 0 < x) ∧ (n x = 0 ↔ x = 0) ∧ (n x < 0 ↔ x < 0) := by
  have h1 := increasing 0 x
  have h2 := increasing x 0
  grind

/-- measurement 8.4, 8.5: `-1 < R_G(t', t) < 1`. -/
theorem rG_bounds {T : Type} (n : α → α) (increasing : ∀ x y, x < y → n x < n y)
    (range : ∀ x, -1 ≤ n x ∧ n x ≤ 1) (G : T → α) (t' t : T) :
    -1 < n (dG G t' t) ∧ n (dG G t' t) < 1 :=
  normalizer_never_reaches_bounds n increasing range _

/-- From measurement 8.4: `R_G(t', t) = 0` exactly when `G(t') = G(t)`, and `R_G` is positive
exactly when the gap shrinks. Not a numbered statement of canon. -/
theorem rG_sign {T : Type} (n : α → α) (increasing : ∀ x y, x < y → n x < n y)
    (zero : n 0 = 0) (G : T → α) (t' t : T) :
    (0 < n (dG G t' t) ↔ G t < G t') ∧ (n (dG G t' t) = 0 ↔ G t' = G t) := by
  have s := normalizer_sign n increasing zero (dG G t' t)
  have d := dG_sign G t' t
  grind

/-- measurement 9.3: with `0 ≤ L2 ≤ 1` and `L3 = G ≥ 0`, the product satisfies
`0 ≤ L2 × G ≤ G`. It is not signed and does not indicate contraction. -/
theorem vProduct_bounds (l2 g : α) (h0 : 0 ≤ l2) (h1 : l2 ≤ 1) (g0 : 0 ≤ g) :
    0 ≤ vProduct l2 g ∧ vProduct l2 g ≤ g := by
  simp only [vProduct]
  have a := OrderedRing.mul_nonneg h0 g0
  have b : l2 * g ≤ 1 * g := OrderedRing.mul_le_mul_of_nonneg_right h1 g0
  grind

end Order

/-- measurement 9.4: the map `(x, y) ↦ x·y` is not one-to-one, so the product loses
information relative to the ordered pair. -/
theorem product_not_injective :
    ∃ a b c d : Int, (a, b) ≠ (c, d) ∧ a * b = c * d := ⟨1, 2, 2, 1, by decide⟩

/-! ### measurement 4.4, 8.7, 10.2: closed span and half-open window -/

section Windows

variable {T : Type} [LE T] [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T]

/-- `L1 = 1` at every moment of the closed span `[t', t]` (measurement 4.4). -/
def OperativeOnClosedSpan (l1 : T → Bool) (t' t : T) : Prop :=
  ∀ s, t' ≤ s → s ≤ t → l1 s = true

/-- `L1 = 1` at every moment of the half-open window `(t', t]`. -/
def OperativeOnHalfOpenWindow (l1 : T → Bool) (t' t : T) : Prop :=
  ∀ s, t' < s → s ≤ t → l1 s = true

/-- measurement 4.4: operativity over the closed span includes both endpoints, the earlier
one too. -/
theorem closedSpan_includes_endpoints (l1 : T → Bool) (t' t : T) (ht : t' < t)
    (h : OperativeOnClosedSpan l1 t' t) : l1 t' = true ∧ l1 t = true :=
  ⟨h t' (Std.le_refl _) (Std.le_of_lt ht), h t (Std.le_of_lt ht) (Std.le_refl _)⟩

omit [Std.IsLinearOrder T] in
/-- Operativity over the closed span gives operativity over the half-open window. -/
theorem closedSpan_implies_halfOpenWindow (l1 : T → Bool) (t' t : T)
    (h : OperativeOnClosedSpan l1 t' t) : OperativeOnHalfOpenWindow l1 t' t :=
  fun s hs1 hs2 => h s (Std.le_of_lt hs1) hs2

/-- measurement 4.4, 8.7: the closed span is the half-open window together with the earlier
endpoint. -/
theorem closedSpan_iff_halfOpenWindow_and_early (l1 : T → Bool) (t' t : T) (ht : t' ≤ t) :
    OperativeOnClosedSpan l1 t' t ↔ (OperativeOnHalfOpenWindow l1 t' t ∧ l1 t' = true) := by
  constructor
  · intro h
    exact ⟨closedSpan_implies_halfOpenWindow l1 t' t h, h t' (Std.le_refl _) ht⟩
  · intro ⟨hw, he⟩ s hs1 hs2
    by_cases hlt : t' < s
    · exact hw s hlt hs2
    · have hle : s ≤ t' := Std.not_lt.mp hlt
      have heq : s = t' := Std.le_antisymm hle hs1
      rw [heq]; exact he

/-- measurement 10.2, item 1: the requirement `t' < t` fails exactly when `t ≤ t'`. -/
theorem not_before_iff (t' t : T) : ¬ (t' < t) ↔ t ≤ t' := Std.not_lt

end Windows

/-- measurement 4.4, 8.7: operativity over the half-open window does not give operativity
over the closed span. Here `L1 = 0` at the earlier endpoint only. -/
theorem halfOpenWindow_does_not_imply_closedSpan :
    ∃ (l1 : Nat → Bool) (t' t : Nat), t' < t ∧ OperativeOnHalfOpenWindow l1 t' t ∧
      ¬ OperativeOnClosedSpan l1 t' t := by
  refine ⟨fun s => decide (s ≠ 0), 0, 1, by decide, ?_, ?_⟩
  · intro s hs1 _
    simp only [decide_eq_true_eq]
    omega
  · intro h
    have h0 := h 0 (Nat.le_refl 0) (by decide)
    simp at h0

/-! ### measurement 10.2 to 10.7: a two-endpoint comparison -/

/-- What a two-endpoint temporal comparison is given (measurement 10.2). -/
structure TwoEndpointInput (T : Type) (α : Type) where
  /-- Whether the required reference `A` has been supplied (measurement 10.3). -/
  aSupplied : Bool
  /-- The earlier moment `t'`. -/
  early : T
  /-- The later moment `t`. -/
  late : T
  /-- `L1` at each moment (measurement 4.1). -/
  l1 : T → Bool
  /-- Whether this candidate reading requires operativity (measurement 10.2, item 4). -/
  requiresOperativity : Bool
  /-- `Q(t')`, when it is available. -/
  qEarly : Option α
  /-- `Q(t)`, when it is available. -/
  qLate : Option α
  /-- Whether every additional required quantity is available (measurement 10.2, item 3). -/
  othersAvailable : Bool

section Readings

variable {T : Type} [LE T] [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T] {α : Type}

/-- measurement 10.3: the required reference `A` has not been supplied. -/
def Absent (i : TwoEndpointInput T α) : Prop := i.aSupplied = false

/-- measurement 10.4: `A` is present, the reading requires operativity, and `L1 = 0`
somewhere in the closed span `[t', t]`. -/
def Inoperative (i : TwoEndpointInput T α) : Prop :=
  i.aSupplied = true ∧ i.requiresOperativity = true ∧
    ∃ s, i.early ≤ s ∧ s ≤ i.late ∧ i.l1 s = false

/-- measurement 10.5, first example: the two moments do not satisfy `t' < t`. -/
def MalformedDomain (i : TwoEndpointInput T α) : Prop := ¬ (i.early < i.late)

/-- measurement 10.5: a required value is not available. -/
def MissingData (i : TwoEndpointInput T α) : Prop :=
  i.qEarly = none ∨ i.qLate = none ∨ i.othersAvailable = false

/-- measurement 10.5: a required quantity or domain condition is absent or unsatisfied. -/
def Underspecified (i : TwoEndpointInput T α) : Prop := MalformedDomain i ∨ MissingData i

/-- measurement 10.6, its example: an endpoint value is unavailable, so a signed reading has
no determined sign. -/
def SignUndetermined (i : TwoEndpointInput T α) : Prop := i.qEarly = none ∨ i.qLate = none

/-- measurement 10.2: `A` is supplied and the four requirements hold. -/
def Evaluable (i : TwoEndpointInput T α) : Prop :=
  i.aSupplied = true ∧ i.early < i.late ∧
    (∃ a b, i.qEarly = some a ∧ i.qLate = some b) ∧ i.othersAvailable = true ∧
    (i.requiresOperativity = true → OperativeOnClosedSpan i.l1 i.early i.late)

omit [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T] in
/-- measurement 10.3, 10.4: Absent and Inoperative are different cases and never hold
together. -/
theorem absent_inoperative_exclusive (i : TwoEndpointInput T α) :
    ¬ (Absent i ∧ Inoperative i) := by
  simp only [Absent, Inoperative]; grind

omit [Std.IsLinearOrder T] [Std.LawfulOrderLT T] in
/-- For this record: the reading is evaluable exactly when it is not Absent, not Inoperative
and not Underspecified. -/
theorem evaluable_iff (i : TwoEndpointInput T α) :
    Evaluable i ↔ (¬ Absent i ∧ ¬ Inoperative i ∧ ¬ Underspecified i) := by
  simp only [Evaluable, Absent, Inoperative, Underspecified, MalformedDomain, MissingData,
    OperativeOnClosedSpan]
  constructor
  · intro ⟨ha, hlt, ⟨a, b, hqa, hqb⟩, ho, hop⟩
    refine ⟨by simp [ha], ?_, ?_⟩
    · intro ⟨_, hreq, s, hs1, hs2, hs3⟩
      have := hop hreq s hs1 hs2
      simp [this] at hs3
    · intro h
      rcases h with h | h | h | h
      · exact h hlt
      · simp [hqa] at h
      · simp [hqb] at h
      · simp [ho] at h
  · intro ⟨ha, hin, hun⟩
    have hsup : i.aSupplied = true := by
      cases hs : i.aSupplied with
      | true => rfl
      | false => exact absurd hs ha
    have hlt : i.early < i.late := Classical.byContradiction fun h => hun (Or.inl h)
    have hqa : ∃ a, i.qEarly = some a := by
      cases hq : i.qEarly with
      | some a => exact ⟨a, rfl⟩
      | none => exact absurd (Or.inr (Or.inl hq)) hun
    have hqb : ∃ b, i.qLate = some b := by
      cases hq : i.qLate with
      | some b => exact ⟨b, rfl⟩
      | none => exact absurd (Or.inr (Or.inr (Or.inl hq))) hun
    have ho : i.othersAvailable = true := by
      cases hq : i.othersAvailable with
      | true => rfl
      | false => exact absurd (Or.inr (Or.inr (Or.inr hq))) hun
    obtain ⟨a, hqa⟩ := hqa
    obtain ⟨b, hqb⟩ := hqb
    refine ⟨hsup, hlt, ⟨a, b, hqa, hqb⟩, ho, ?_⟩
    intro hreq s hs1 hs2
    cases hl : i.l1 s with
    | true => rfl
    | false => exact absurd ⟨hsup, hreq, s, hs1, hs2, hl⟩ hin

/-- measurement 10.2 item 1, 10.5: with `t ≤ t'`, which covers `t' = t` and `t' > t`, the
comparison is Underspecified by a malformed domain and is not evaluable. -/
theorem not_before_is_malformed (i : TwoEndpointInput T α) (h : i.late ≤ i.early) :
    MalformedDomain i ∧ Underspecified i ∧ ¬ Evaluable i := by
  have hm : MalformedDomain i := Std.not_lt.mpr h
  exact ⟨hm, Or.inl hm, fun he => hm he.2.1⟩

/-- measurement 4.4, 10.2, 10.4: `L1 = 0` at the earlier endpoint `t'` makes the reading
Inoperative, although the window is conventionally written `(t', t]`. -/
theorem inoperative_at_early_endpoint (i : TwoEndpointInput T α) (ha : i.aSupplied = true)
    (hreq : i.requiresOperativity = true) (hlt : i.early < i.late)
    (hl : i.l1 i.early = false) : Inoperative i ∧ ¬ Evaluable i := by
  have hin : Inoperative i := ⟨ha, hreq, i.early, Std.le_refl _, Std.le_of_lt hlt, hl⟩
  exact ⟨hin, fun he => ((evaluable_iff i).mp he).2.1 hin⟩

omit [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T] in
/-- measurement 10.4: only the closed span matters. Two operativity records that agree on
`[t', t]` give the same answer. -/
theorem inoperative_depends_on_span_only (i : TwoEndpointInput T α) (l1' : T → Bool)
    (agree : ∀ s, i.early ≤ s → s ≤ i.late → l1' s = i.l1 s) :
    Inoperative { i with l1 := l1' } ↔ Inoperative i := by
  simp only [Inoperative]
  constructor
  · intro ⟨ha, hr, s, h1, h2, h3⟩
    exact ⟨ha, hr, s, h1, h2, by rw [← agree s h1 h2]; exact h3⟩
  · intro ⟨ha, hr, s, h1, h2, h3⟩
    exact ⟨ha, hr, s, h1, h2, by rw [agree s h1 h2]; exact h3⟩

omit [Std.IsLinearOrder T] [Std.LawfulOrderLT T] in
/-- measurement 10.6: with an endpoint value unavailable the reading is not evaluable, and
in this record that is also a case of missing data. -/
theorem signUndetermined_not_evaluable (i : TwoEndpointInput T α) (h : SignUndetermined i) :
    MissingData i ∧ ¬ Evaluable i := by
  simp only [SignUndetermined, MissingData, Evaluable] at *
  refine ⟨by grind, ?_⟩
  intro ⟨_, _, ⟨a, b, hqa, hqb⟩, _, _⟩
  rcases h with h | h
  · simp [hqa] at h
  · simp [hqb] at h

end Readings

/-- The value of the comparison `D_G` when both endpoint values are available. -/
def readingDG {T : Type} (i : TwoEndpointInput T Int) : Option Int :=
  match i.qEarly, i.qLate with
  | some a, some b => some (a - b)
  | _, _ => none

/-- measurement 10.7: a valid reading can equal zero. This input is evaluable, its value is
`0`, and it is not Absent, Inoperative or Underspecified. -/
theorem valid_numerical_zero :
    ∃ i : TwoEndpointInput Nat Int, Evaluable i ∧ readingDG i = some 0 ∧
      ¬ Absent i ∧ ¬ Inoperative i ∧ ¬ Underspecified i := by
  let i : TwoEndpointInput Nat Int :=
    ⟨true, 0, 1, fun _ => true, true, some 5, some 5, true⟩
  have he : Evaluable i :=
    ⟨rfl, by decide, ⟨5, 5, rfl, rfl⟩, rfl, fun _ _ _ _ => rfl⟩
  exact ⟨i, he, rfl, (evaluable_iff i).mp he⟩

/-- measurement 10.4: Inoperative is not a numerical reading of zero. In this input the two
endpoint values are equal, so their difference is `0`, and the reading is still Inoperative
and not evaluable. -/
theorem inoperative_is_not_zero :
    ∃ i : TwoEndpointInput Nat Int, readingDG i = some 0 ∧ Inoperative i ∧ ¬ Evaluable i := by
  let i : TwoEndpointInput Nat Int :=
    ⟨true, 0, 1, fun s => decide (s ≠ 0), true, some 5, some 5, true⟩
  have hin : Inoperative i := ⟨rfl, rfl, 0, Nat.le_refl 0, by decide, by decide⟩
  exact ⟨i, rfl, hin, fun he => ((evaluable_iff i).mp he).2.1 hin⟩

/-- measurement 10.8: several reasons can hold at once, and nothing ranks them. This input is
Absent, has a malformed domain and has missing data. -/
theorem reasons_can_hold_together :
    ∃ i : TwoEndpointInput Nat Int, Absent i ∧ MalformedDomain i ∧ MissingData i ∧
      SignUndetermined i := by
  let i : TwoEndpointInput Nat Int :=
    ⟨false, 3, 3, fun _ => true, true, none, some 1, true⟩
  exact ⟨i, rfl, Nat.lt_irrefl 3, Or.inl rfl, Or.inl rfl⟩

/-- measurement 10.8: Inoperative and Underspecified can hold together. -/
theorem inoperative_and_underspecified_together :
    ∃ i : TwoEndpointInput Nat Int, Inoperative i ∧ Underspecified i := by
  let i : TwoEndpointInput Nat Int :=
    ⟨true, 0, 1, fun _ => false, true, none, none, true⟩
  exact ⟨i, ⟨rfl, rfl, 0, Nat.le_refl 0, by decide, rfl⟩, Or.inr (Or.inl rfl)⟩

end ObeliskV3
