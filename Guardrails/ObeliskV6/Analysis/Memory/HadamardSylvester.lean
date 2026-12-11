import ObeliskV6.Analysis.Memory.HadamardSylvester

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardSylvester`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardSylvester — `ObeliskV6/Analysis/Memory/HadamardSylvester.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.HadamardSylvester.chi : Bool × Bool × Bool → Bool × Bool × Bool → ℝ :=
fun (u x : Bool × Bool × Bool) =>
  ((if (u.1 && x.1) = true then -1 else 1) * if (u.2.1 && x.2.1) = true then -1 else 1) *
    if (u.2.2 && x.2.2) = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardSylvester.chi

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSylvester.sq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSylvester.sq_one

/--
info: ObeliskV6.Analysis.Memory.HadamardSylvester.sq_one {h : Fin 8 → Fin 8 → ℝ}
  (hpm : ∀ (i c : Fin 8), h i c = 1 ∨ h i c = -1) (i c : Fin 8) : h i c * h i c = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSylvester.sq_one

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSylvester.row_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSylvester.row_inj

/--
info: ObeliskV6.Analysis.Memory.HadamardSylvester.row_inj {h : Fin 8 → Fin 8 → ℝ}
  (hpm : ∀ (i c : Fin 8), h i c = 1 ∨ h i c = -1) (hrow : ∀ (i j : Fin 8), i ≠ j → ∑ c : Fin 8, h i c * h j c = 0)
  {i j : Fin 8} (e : ∀ (c : Fin 8), h i c = h j c) : i = j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSylvester.row_inj

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSylvester.triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSylvester.triple

/--
info: ObeliskV6.Analysis.Memory.HadamardSylvester.triple {h : Fin 8 → Fin 8 → ℝ}
  (hpm : ∀ (i c : Fin 8), h i c = 1 ∨ h i c = -1) (h0 : ∀ (c : Fin 8), h 0 c = 1)
  (hrow : ∀ (i j : Fin 8), i ≠ j → ∑ c : Fin 8, h i c * h j c = 0) {i j m : Fin 8} (hi : i ≠ 0) (hj : j ≠ 0)
  (hm : m ≠ 0) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
  ∑ c : Fin 8, h i c * h j c * h m c = -8 ∨
    ∑ c : Fin 8, h i c * h j c * h m c = 0 ∨ ∑ c : Fin 8, h i c * h j c * h m c = 8
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSylvester.triple

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSylvester.parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSylvester.parseval

/--
info: ObeliskV6.Analysis.Memory.HadamardSylvester.parseval {h : Fin 8 → Fin 8 → ℝ}
  (hpm : ∀ (i c : Fin 8), h i c = 1 ∨ h i c = -1) (hcol : ∀ (c d : Fin 8), c ≠ d → ∑ i : Fin 8, h i c * h i d = 0)
  (r : Fin 8 → ℝ) (hr : ∀ (c : Fin 8), r c * r c = 1) : ∑ m : Fin 8, (∑ c : Fin 8, r c * h m c) ^ 2 = 64
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSylvester.parseval

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSylvester.rows_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSylvester.rows_closed

/--
info: ObeliskV6.Analysis.Memory.HadamardSylvester.rows_closed {h : Fin 8 → Fin 8 → ℝ}
  (hpm : ∀ (i c : Fin 8), h i c = 1 ∨ h i c = -1) (h0 : ∀ (c : Fin 8), h 0 c = 1) (hc0 : ∀ (i : Fin 8), h i 0 = 1)
  (hrow : ∀ (i j : Fin 8), i ≠ j → ∑ c : Fin 8, h i c * h j c = 0)
  (hcol : ∀ (c d : Fin 8), c ≠ d → ∑ i : Fin 8, h i c * h i d = 0) (i j : Fin 8) :
  ∃ (m : Fin 8), ∀ (c : Fin 8), h m c = h i c * h j c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSylvester.rows_closed

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSylvester.minimal_model_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSylvester.minimal_model_seven

/--
info: ObeliskV6.Analysis.Memory.HadamardSylvester.minimal_model_seven {V : Fin 8 → Fin 7 → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ∃ (e : Fin 8 ≃ Bool × Bool × Bool) (σ : Fin 7 → Bool × Bool × Bool),
    Function.Injective σ ∧
      (∀ (k : Fin 7), σ k ≠ (false, false, false)) ∧
        (e : Fin 8 → Bool × Bool × Bool) 0 = (false, false, false) ∧
          ∀ (j : Fin 8) (k : Fin 7),
            V j k * V 0 k = ObeliskV6.Analysis.Memory.HadamardSylvester.chi ((e : Fin 8 → Bool × Bool × Bool) j) (σ k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSylvester.minimal_model_seven
