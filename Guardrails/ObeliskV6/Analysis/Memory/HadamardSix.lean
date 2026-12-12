import ObeliskV6.Analysis.Memory.HadamardSix

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardSix`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardSix — `ObeliskV6/Analysis/Memory/HadamardSix.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.HadamardSix.contrast : ℝ :=
3 - 4 * √3 / 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardSix.contrast

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.contrast_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.contrast_bounds

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.contrast_bounds :
  69 / 100 < ObeliskV6.Analysis.Memory.HadamardSix.contrast ∧ ObeliskV6.Analysis.Memory.HadamardSix.contrast < 7 / 10
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.contrast_bounds

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.contrast_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.contrast_pos

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.contrast_pos : 0 < ObeliskV6.Analysis.Memory.HadamardSix.contrast
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.contrast_pos

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.contrast_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.contrast_polynomial

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.contrast_polynomial :
  3 * ObeliskV6.Analysis.Memory.HadamardSix.contrast ^ 2 - 18 * ObeliskV6.Analysis.Memory.HadamardSix.contrast + 11 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.contrast_polynomial

/--
info: def ObeliskV6.Analysis.Memory.HadamardSix.V : Fin 6 → Fin 5 → ℝ :=
![![-1, 1, 1, ObeliskV6.Analysis.Memory.HadamardSix.x✝, ObeliskV6.Analysis.Memory.HadamardSix.y✝],
  ![1, 1, ObeliskV6.Analysis.Memory.HadamardSix.x✝, ObeliskV6.Analysis.Memory.HadamardSix.y✝, -1],
  ![1, ObeliskV6.Analysis.Memory.HadamardSix.x✝, ObeliskV6.Analysis.Memory.HadamardSix.y✝, -1, 1],
  ![ObeliskV6.Analysis.Memory.HadamardSix.x✝, ObeliskV6.Analysis.Memory.HadamardSix.y✝, -1, 1, 1],
  ![ObeliskV6.Analysis.Memory.HadamardSix.y✝, -1, 1, 1, ObeliskV6.Analysis.Memory.HadamardSix.x✝],
  ![-1, -1, -1, -1, -1]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardSix.V

/--
info: def ObeliskV6.Analysis.Memory.HadamardSix.weight : Fin 6 → ℝ :=
fun (j : Fin 6) => ObeliskV6.Analysis.Memory.HadamardSix.mass✝ j / (5 + ObeliskV6.Analysis.Memory.HadamardSix.contrast)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardSix.weight

/--
info: def ObeliskV6.Analysis.Memory.HadamardSix.mixture : Fin 5 → ℝ → Fin 6 → ℝ :=
fun (i : Fin 5) (s : ℝ) (j : Fin 6) =>
  ObeliskV6.Analysis.Memory.HadamardSix.weight j * (1 + s * ObeliskV6.Analysis.Memory.HadamardSix.V j i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardSix.mixture

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.response_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.response_bound

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.response_bound (j : Fin 6) (i : Fin 5) :
  |ObeliskV6.Analysis.Memory.HadamardSix.V j i| ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.response_bound

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.weight_pos

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.weight_pos (j : Fin 6) : 0 < ObeliskV6.Analysis.Memory.HadamardSix.weight j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.weight_pos

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.weight_sum

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.weight_sum : ∑ j : Fin 6, ObeliskV6.Analysis.Memory.HadamardSix.weight j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.weight_sum

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.mean_zero

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.mean_zero (i : Fin 5) :
  ∑ j : Fin 6, ObeliskV6.Analysis.Memory.HadamardSix.weight j * ObeliskV6.Analysis.Memory.HadamardSix.V j i = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.mean_zero

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.covariance

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.covariance (i m : Fin 5) :
  ∑ j : Fin 6,
      ObeliskV6.Analysis.Memory.HadamardSix.weight j * ObeliskV6.Analysis.Memory.HadamardSix.V j i *
        ObeliskV6.Analysis.Memory.HadamardSix.V j m =
    if m = i then ObeliskV6.Analysis.Memory.HadamardSix.contrast else 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.covariance

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.mixture_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.mixture_nonneg

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.mixture_nonneg (i : Fin 5) {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 6) :
  0 ≤ ObeliskV6.Analysis.Memory.HadamardSix.mixture i s j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.mixture_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.mixture_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.mixture_sum

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.mixture_sum (i : Fin 5) (s : ℝ) :
  ∑ j : Fin 6, ObeliskV6.Analysis.Memory.HadamardSix.mixture i s j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.mixture_sum

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.mixture_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.mixture_mean

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.mixture_mean (i : Fin 5) (s : ℝ) (m : Fin 5) :
  ∑ j : Fin 6, ObeliskV6.Analysis.Memory.HadamardSix.mixture i s j * ObeliskV6.Analysis.Memory.HadamardSix.V j m =
    if m = i then s * ObeliskV6.Analysis.Memory.HadamardSix.contrast else 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.mixture_mean

/--
info: 'ObeliskV6.Analysis.Memory.HadamardSix.holdsAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardSix.holdsAt

/--
info: ObeliskV6.Analysis.Memory.HadamardSix.holdsAt :
  ObeliskV6.Analysis.Memory.HadamardRounding.HoldsAt (3 - 4 * √3 / 3) ObeliskV6.Analysis.Memory.HadamardSix.V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardSix.holdsAt
