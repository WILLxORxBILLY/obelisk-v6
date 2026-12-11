import ObeliskV6.Analysis.Information.MemoryContact

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryContact`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryContact — `ObeliskV6/Analysis/Information/MemoryContact.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.pin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.pin

/--
info: ObeliskV6.Analysis.Information.MemoryContact.pin (a : ℝ) (ω w w' : ℂ) (hωi : ω.im ≠ 0) (h1 : a * w.re = 1)
  (h2 : a * ((starRingEnd ℂ : ℂ → ℂ) ω * w).re = 1) (h1' : a * w'.re = 1)
  (h2' : a * ((starRingEnd ℂ : ℂ → ℂ) ω * w').re = 1) : w = w'
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.pin

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.normSq_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.normSq_pin

/--
info: ObeliskV6.Analysis.Information.MemoryContact.normSq_pin (a : ℝ) (ω w : ℂ) (ha : a ≠ 0)
  (hω : (Complex.normSq : ℂ → ℝ) ω = 1) (hωi : ω.im ≠ 0) (h1 : a * w.re = 1)
  (h2 : a * ((starRingEnd ℂ : ℂ → ℂ) ω * w).re = 1) : (Complex.normSq : ℂ → ℝ) w * (a ^ 2 * (1 + ω.re)) = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.normSq_pin

/--
info: structure ObeliskV6.Analysis.Information.MemoryContact.IndexContact {k : ℕ} (v p : ZMod k → ℂ) (c : ZMod k) (a : ℝ)
  (ω : ℂ) : Prop
number of parameters: 6
fields:
  ObeliskV6.Analysis.Information.MemoryContact.IndexContact.inc0 : ∀ (i : ZMod k),
      ((starRingEnd ℂ : ℂ → ℂ) (p i) * v i).re = 1
  ObeliskV6.Analysis.Information.MemoryContact.IndexContact.inc1 : ∀ (i : ZMod k),
      ((starRingEnd ℂ : ℂ → ℂ) (p i) * v (i + 1)).re = 1
  ObeliskV6.Analysis.Information.MemoryContact.IndexContact.contA : ∀ (i : ZMod k),
      ((starRingEnd ℂ : ℂ → ℂ) (p i) * ((↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) (v (c - i)))).re = 1
  ObeliskV6.Analysis.Information.MemoryContact.IndexContact.contB : ∀ (i : ZMod k),
      ((starRingEnd ℂ : ℂ → ℂ) (p i) * ((↑a : ℂ) * ω * (starRingEnd ℂ : ℂ → ℂ) (v (c - i)))).re = 1
constructor:
  ObeliskV6.Analysis.Information.MemoryContact.IndexContact.mk {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {ω : ℂ}
    (inc0 : ∀ (i : ZMod k), ((starRingEnd ℂ : ℂ → ℂ) (p i) * v i).re = 1)
    (inc1 : ∀ (i : ZMod k), ((starRingEnd ℂ : ℂ → ℂ) (p i) * v (i + 1)).re = 1)
    (contA : ∀ (i : ZMod k), ((starRingEnd ℂ : ℂ → ℂ) (p i) * ((↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) (v (c - i)))).re = 1)
    (contB :
      ∀ (i : ZMod k), ((starRingEnd ℂ : ℂ → ℂ) (p i) * ((↑a : ℂ) * ω * (starRingEnd ℂ : ℂ → ℂ) (v (c - i)))).re = 1) :
    ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryContact.IndexContact

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.contA_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.contA_re

/--
info: ObeliskV6.Analysis.Information.MemoryContact.contA_re {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {ω : ℂ}
  (h : ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω) (i : ZMod k) : a * (p i * v (c - i)).re = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.contA_re

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.contB_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.contB_re

/--
info: ObeliskV6.Analysis.Information.MemoryContact.contB_re {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {ω : ℂ}
  (h : ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω) (i : ZMod k) :
  a * ((starRingEnd ℂ : ℂ → ℂ) ω * (p i * v (c - i))).re = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.contB_re

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.pinned

/--
info: ObeliskV6.Analysis.Information.MemoryContact.pinned {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {ω : ℂ}
  (h : ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω) (hωi : ω.im ≠ 0) (i : ZMod k) :
  p i * v (c - i) = p 0 * v (c - 0)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.pinned

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.incidence_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.incidence_rel

/--
info: ObeliskV6.Analysis.Information.MemoryContact.incidence_rel {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} (i j : ZMod k)
  (hij : ((starRingEnd ℂ : ℂ → ℂ) (p i) * v j).re = 1) :
  ((starRingEnd ℂ : ℂ → ℂ) (p i * v (c - i)) * v (c - i) * v j).re = (Complex.normSq : ℂ → ℝ) (v (c - i))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.incidence_rel

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.radius_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.radius_step

/--
info: ObeliskV6.Analysis.Information.MemoryContact.radius_step {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {ω : ℂ}
  (h : ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω) (hωi : ω.im ≠ 0) (i : ZMod k) :
  (Complex.normSq : ℂ → ℝ) (v (i + 1)) = (Complex.normSq : ℂ → ℝ) (v i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.radius_step

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.radii_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.radii_equal

/--
info: ObeliskV6.Analysis.Information.MemoryContact.radii_equal {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {ω : ℂ}
  [NeZero k] (h : ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω) (hωi : ω.im ≠ 0) (i : ZMod k) :
  (Complex.normSq : ℂ → ℝ) (v i) = (Complex.normSq : ℂ → ℝ) (v 0)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.radii_equal

/--
info: 'ObeliskV6.Analysis.Information.MemoryContact.index_contact_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryContact.index_contact_regular

/--
info: ObeliskV6.Analysis.Information.MemoryContact.index_contact_regular {k : ℕ} {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ}
  {ω : ℂ} [NeZero k] (h : ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω) (ha : 0 < a)
  (hω : (Complex.normSq : ℂ → ℝ) ω = 1) (hωi : ω.im ≠ 0)
  (ccw : ∀ (i : ZMod k), 0 < ((starRingEnd ℂ : ℂ → ℂ) (v i) * v (i + 1)).im) :
  ∃ (ρ : ℂ),
    (∀ (i : ZMod k), v (i + 1) = ρ * v i) ∧
      ρ ^ k = 1 ∧ (Complex.normSq : ℂ → ℝ) ρ = 1 ∧ 2 * a ^ 2 * (1 + ω.re) = 2 + 2 * ρ.re
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryContact.index_contact_regular
