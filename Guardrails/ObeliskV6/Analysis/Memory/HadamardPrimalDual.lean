import ObeliskV6.Analysis.Memory.HadamardPrimalDual

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardPrimalDual`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardPrimalDual — `ObeliskV6/Analysis/Memory/HadamardPrimalDual.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.HadamardPrimalDual.holdsAt_iff_hullBetween' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardPrimalDual.holdsAt_iff_hullBetween

/--
info: ObeliskV6.Analysis.Memory.HadamardPrimalDual.holdsAt_iff_hullBetween {n k : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 < l)
  (V : Fin k → Fin n → ℝ) :
  ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt l V ↔ ObeliskV6.Analysis.Memory.HadamardRounding.HullBetween l V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardPrimalDual.holdsAt_iff_hullBetween

/--
info: structure ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments (n : ℕ) (c : ℝ) (p : Fin (n + 1) → ℝ)
  (v q : Fin (n + 1) → Fin n → ℝ) : Prop
number of parameters: 5
fields:
  ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments.p_pos : ∀ (j : Fin (n + 1)), 0 < p j
  ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments.p_sum : ∑ j : Fin (n + 1), p j = 1
  ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments.v_zero : ∀ (i : Fin n),
      ∑ j : Fin (n + 1), p j * v j i = 0
  ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments.q_zero : ∀ (i : Fin n),
      ∑ j : Fin (n + 1), p j * q j i = 0
  ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments.moment : ∀ (i k : Fin n),
      ∑ j : Fin (n + 1), p j * v j i * q j k = if i = k then c else 0
constructor:
  ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments.mk {n : ℕ} {c : ℝ} {p : Fin (n + 1) → ℝ}
    {v q : Fin (n + 1) → Fin n → ℝ} (p_pos : ∀ (j : Fin (n + 1)), 0 < p j) (p_sum : ∑ j : Fin (n + 1), p j = 1)
    (v_zero : ∀ (i : Fin n), ∑ j : Fin (n + 1), p j * v j i = 0)
    (q_zero : ∀ (i : Fin n), ∑ j : Fin (n + 1), p j * q j i = 0)
    (moment : ∀ (i k : Fin n), ∑ j : Fin (n + 1), p j * v j i * q j k = if i = k then c else 0) :
    ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments n c p v q
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments

/--
info: 'ObeliskV6.Analysis.Memory.HadamardPrimalDual.primal_dual_cross_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardPrimalDual.primal_dual_cross_dot

/--
info: ObeliskV6.Analysis.Memory.HadamardPrimalDual.primal_dual_cross_dot {n : ℕ} {c : ℝ} (hc : c ≠ 0) {p : Fin (n + 1) → ℝ}
  {v q : Fin (n + 1) → Fin n → ℝ} (h : ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments n c p v q)
  {j k : Fin (n + 1)} (hjk : j ≠ k) : ∑ i : Fin n, q j i * v k i = -c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardPrimalDual.primal_dual_cross_dot

/--
info: 'ObeliskV6.Analysis.Memory.HadamardPrimalDual.primal_dual_diag_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardPrimalDual.primal_dual_diag_dot

/--
info: ObeliskV6.Analysis.Memory.HadamardPrimalDual.primal_dual_diag_dot {n : ℕ} {c : ℝ} (hc : c ≠ 0) {p : Fin (n + 1) → ℝ}
  {v q : Fin (n + 1) → Fin n → ℝ} (h : ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments n c p v q)
  (j : Fin (n + 1)) : p j * ∑ i : Fin n, q j i * v j i = c * (1 - p j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardPrimalDual.primal_dual_diag_dot

/--
info: 'ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_hullBetween' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_hullBetween

/--
info: ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_hullBetween :
  ObeliskV6.Analysis.Memory.HadamardRounding.HullBetween ObeliskV6.Analysis.Memory.HadamardSix.contrast
    ObeliskV6.Analysis.Memory.HadamardSix.V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_hullBetween

/--
info: 'ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_primalDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_primalDual

/--
info: ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_primalDual :
  ObeliskV6.Analysis.Memory.HadamardPrimalDual.PrimalDualMoments 5 ObeliskV6.Analysis.Memory.HadamardSix.contrast
    ObeliskV6.Analysis.Memory.HadamardSix.weight ObeliskV6.Analysis.Memory.HadamardSix.V
    ObeliskV6.Analysis.Memory.HadamardSix.V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_primalDual

/--
info: 'ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_cross_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_cross_dot

/--
info: ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_cross_dot {j k : Fin 6} (hjk : j ≠ k) :
  ∑ i : Fin 5, ObeliskV6.Analysis.Memory.HadamardSix.V j i * ObeliskV6.Analysis.Memory.HadamardSix.V k i =
    -ObeliskV6.Analysis.Memory.HadamardSix.contrast
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_cross_dot

/--
info: 'ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_diag_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_diag_dot

/--
info: ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_diag_dot (j : Fin 6) :
  ObeliskV6.Analysis.Memory.HadamardSix.weight j * ∑ i : Fin 5, ObeliskV6.Analysis.Memory.HadamardSix.V j i ^ 2 =
    ObeliskV6.Analysis.Memory.HadamardSix.contrast * (1 - ObeliskV6.Analysis.Memory.HadamardSix.weight j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardPrimalDual.hadamardSix_diag_dot
