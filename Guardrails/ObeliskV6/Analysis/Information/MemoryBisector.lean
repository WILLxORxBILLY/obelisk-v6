import ObeliskV6.Analysis.Information.MemoryBisector

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryBisector`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryBisector — `ObeliskV6/Analysis/Information/MemoryBisector.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.pin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.pin

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.pin (β w w' : ℂ) (hβ : β.im ≠ 0) (h1 : w.re = 1) (h2 : (β * w).re = 1)
  (h1' : w'.re = 1) (h2' : (β * w').re = 1) : w = w'
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.pin

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.threshold_alg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.threshold_alg

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.threshold_alg (a : ℝ) (ρ η N : ℂ) (hρ : (Complex.normSq : ℂ → ℝ) ρ = 1)
  (hη : (Complex.normSq : ℂ → ℝ) η = 1) (hρi : ρ.im ≠ 0) (h1 : N.re = 1) (h2 : (ρ * N).re = 1)
  (h3 : ((↑a : ℂ) * η * N).re = 1) : a ^ 2 * (1 + (ρ * (starRingEnd ℂ : ℂ → ℂ) (η ^ 2)).re) = 1 + ρ.re
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.threshold_alg

/--
info: structure ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact {k : ℕ} (v p : ZMod k → ℂ) (c : ZMod k) (a : ℝ)
  (ω : ℂ) : Prop
number of parameters: 6
fields:
  ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact.inc0 : ∀ (i : ZMod k),
      ((starRingEnd ℂ : ℂ → ℂ) (p i) * v i).re = 1
  ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact.inc1 : ∀ (i : ZMod k),
      ((starRingEnd ℂ : ℂ → ℂ) (p i) * v (i + 1)).re = 1
  ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact.contA : ∀ (i : ZMod k),
      ((starRingEnd ℂ : ℂ → ℂ) (p i) * ((↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) (v (c - i)))).re = 1
  ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact.contB : ∀ (i : ZMod k),
      ((starRingEnd ℂ : ℂ → ℂ) (p i) * ((↑a : ℂ) * ω * (starRingEnd ℂ : ℂ → ℂ) (v (c + 1 - i)))).re = 1
constructor:
  ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact.mk {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ}
    {ω : ℂ} (inc0 : ∀ (i : ZMod k), ((starRingEnd ℂ : ℂ → ℂ) (p i) * v i).re = 1)
    (inc1 : ∀ (i : ZMod k), ((starRingEnd ℂ : ℂ → ℂ) (p i) * v (i + 1)).re = 1)
    (contA : ∀ (i : ZMod k), ((starRingEnd ℂ : ℂ → ℂ) (p i) * ((↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) (v (c - i)))).re = 1)
    (contB :
      ∀ (i : ZMod k),
        ((starRingEnd ℂ : ℂ → ℂ) (p i) * ((↑a : ℂ) * ω * (starRingEnd ℂ : ℂ → ℂ) (v (c + 1 - i)))).re = 1) :
    ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a ω
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact

/--
info: def ObeliskV6.Analysis.Information.MemoryBisector.Mirror : {k : ℕ} → (ZMod k → ℂ) → ZMod k → ℂ → Prop :=
fun {k : ℕ} (v : ZMod k → ℂ) (c : ZMod k) (η : ℂ) => ∀ (j : ZMod k), v (c + 1 - j) = η * (starRingEnd ℂ : ℂ → ℂ) (v j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryBisector.Mirror

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.contB_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.contB_mirror

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.contB_mirror {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
  (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2))
  (hm : ObeliskV6.Analysis.Information.MemoryBisector.Mirror v c η) (hη : (Complex.normSq : ℂ → ℝ) η = 1) (i : ZMod k) :
  ((↑a : ℂ) * η * ((starRingEnd ℂ : ℂ → ℂ) (p i) * v i)).re = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.contB_mirror

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.contA_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.contA_mirror

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.contA_mirror {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
  (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2))
  (hm : ObeliskV6.Analysis.Information.MemoryBisector.Mirror v c η) (i : ZMod k) :
  ((↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) η * ((starRingEnd ℂ : ℂ → ℂ) (p i) * v (i + 1))).re = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.contA_mirror

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.bisector_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.bisector_regular

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.bisector_regular {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
  [NeZero k] (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2))
  (hm : ObeliskV6.Analysis.Information.MemoryBisector.Mirror v c η) (ha : a ≠ 0) (hη : (Complex.normSq : ℂ → ℝ) η = 1)
  (hηi : η.im ≠ 0) (ccw : ∀ (i : ZMod k), 0 < ((starRingEnd ℂ : ℂ → ℂ) (v i) * v (i + 1)).im) :
  ∃ (ρ : ℂ),
    (∀ (i : ZMod k), v (i + 1) = ρ * v i) ∧
      ρ ^ k = 1 ∧ (Complex.normSq : ℂ → ℝ) ρ = 1 ∧ a ^ 2 * (1 + (ρ * (starRingEnd ℂ : ℂ → ℂ) (η ^ 2)).re) = 1 + ρ.re
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.bisector_regular

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.bisector_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.bisector_index

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.bisector_index {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
  [NeZero k] (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2))
  (hm : ObeliskV6.Analysis.Information.MemoryBisector.Mirror v c η) (ha : a ≠ 0) (hη : (Complex.normSq : ℂ → ℝ) η = 1)
  (hηi : η.im ≠ 0) (ccw : ∀ (i : ZMod k), 0 < ((starRingEnd ℂ : ℂ → ℂ) (v i) * v (i + 1)).im) :
  ∃ (ρ : ℂ),
    (∀ (i : ZMod k), v (i + 1) = ρ * v i) ∧
      ρ ^ k = 1 ∧
        2 * a ^ 2 * (1 + (η ^ 2).re) * (1 + (ρ * (starRingEnd ℂ : ℂ → ℂ) (η ^ 2)).re) =
          2 * (1 + ρ.re) * (1 + (η ^ 2).re)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.bisector_index

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.mirror_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.mirror_step

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.mirror_step {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
  (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2)) (ha : a ≠ 0)
  (hη : (Complex.normSq : ℂ → ℝ) η = 1) (hηi : η.im ≠ 0) (hv : ∀ (j : ZMod k), v j ≠ 0) (i : ZMod k)
  (hi : v (c + 1 - i) = η * (starRingEnd ℂ : ℂ → ℂ) (v i)) :
  v (c + 1 - (i + 1)) = η * (starRingEnd ℂ : ℂ → ℂ) (v (i + 1))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.mirror_step

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.mirror_of_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.mirror_of_one

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.mirror_of_one {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
  [NeZero k] (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2)) (ha : a ≠ 0)
  (hη : (Complex.normSq : ℂ → ℝ) η = 1) (hηi : η.im ≠ 0) (hv : ∀ (j : ZMod k), v j ≠ 0) (j₀ : ZMod k)
  (h₀ : v (c + 1 - j₀) = η * (starRingEnd ℂ : ℂ → ℂ) (v j₀)) :
  ObeliskV6.Analysis.Information.MemoryBisector.Mirror v c η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.mirror_of_one

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.bisector_regular_of_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.bisector_regular_of_one

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.bisector_regular_of_one {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ}
  {η : ℂ} [NeZero k] (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2)) (ha : a ≠ 0)
  (hη : (Complex.normSq : ℂ → ℝ) η = 1) (hηi : η.im ≠ 0)
  (ccw : ∀ (i : ZMod k), 0 < ((starRingEnd ℂ : ℂ → ℂ) (v i) * v (i + 1)).im) (j₀ : ZMod k)
  (h₀ : v (c + 1 - j₀) = η * (starRingEnd ℂ : ℂ → ℂ) (v j₀)) :
  ∃ (ρ : ℂ),
    (∀ (i : ZMod k), v (i + 1) = ρ * v i) ∧
      ρ ^ k = 1 ∧ (Complex.normSq : ℂ → ℝ) ρ = 1 ∧ a ^ 2 * (1 + (ρ * (starRingEnd ℂ : ℂ → ℂ) (η ^ 2)).re) = 1 + ρ.re
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.bisector_regular_of_one

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisector.threshold_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisector.threshold_cos

/--
info: ObeliskV6.Analysis.Information.MemoryBisector.threshold_cos (a φ ψ : ℝ) :
  a ^ 2 * (1 + Real.cos (φ - 2 * ψ)) = 1 + Real.cos φ ↔ a ^ 2 * Real.cos (φ / 2 - ψ) ^ 2 = Real.cos (φ / 2) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisector.threshold_cos
