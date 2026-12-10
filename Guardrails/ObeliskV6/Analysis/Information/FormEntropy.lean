import ObeliskV6.Analysis.Information.FormEntropy

/-! # Guard entries for `ObeliskV6.Analysis.Information.FormEntropy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.FormEntropy — `ObeliskV6/Analysis/Information/FormEntropy.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.det_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.det_state

/--
info: ObeliskV6.Analysis.Information.FormEntropy.det_state (x z : ℝ) :
  (1 + z) / 2 * ((1 - z) / 2) - x / 2 * (x / 2) = (1 - (x ^ 2 + z ^ 2)) / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.det_state

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.eigen_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.eigen_roots

/--
info: ObeliskV6.Analysis.Information.FormEntropy.eigen_roots (r : ℝ) :
  ((1 + r) / 2) ^ 2 - (1 + r) / 2 + (1 - r ^ 2) / 4 = 0 ∧ ((1 - r) / 2) ^ 2 - (1 - r) / 2 + (1 - r ^ 2) / 4 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.eigen_roots

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.magnitude_of_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.magnitude_of_det

/--
info: ObeliskV6.Analysis.Information.FormEntropy.magnitude_of_det (r : ℝ) (hr : 0 ≤ r) : r = √(1 - 4 * ((1 - r ^ 2) / 4))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.magnitude_of_det

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.spectral_function_of_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.spectral_function_of_det

/--
info: ObeliskV6.Analysis.Information.FormEntropy.spectral_function_of_det (F : ℝ → ℝ → ℝ) (r r' : ℝ) (hr : 0 ≤ r)
  (hr' : 0 ≤ r') (h : (1 - r ^ 2) / 4 = (1 - r' ^ 2) / 4) :
  F ((1 + r) / 2) ((1 - r) / 2) = F ((1 + r') / 2) ((1 - r') / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.spectral_function_of_det

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.purity_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.purity_det

/--
info: ObeliskV6.Analysis.Information.FormEntropy.purity_det (r : ℝ) :
  ((1 + r) / 2) ^ 2 + ((1 - r) / 2) ^ 2 = 1 - 2 * ((1 - r ^ 2) / 4) ∧
    1 - (((1 + r) / 2) ^ 2 + ((1 - r) / 2) ^ 2) = 2 * ((1 - r ^ 2) / 4)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.purity_det

/--
info: def ObeliskV6.Analysis.Information.FormEntropy.shannon : ℝ → ℝ :=
fun (m : ℝ) => Real.binEntropy ((1 - m) / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FormEntropy.shannon

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.shannon_strictAnti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.shannon_strictAnti

/--
info: ObeliskV6.Analysis.Information.FormEntropy.shannon_strictAnti :
  StrictAntiOn ObeliskV6.Analysis.Information.FormEntropy.shannon (Set.Icc 0 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.shannon_strictAnti

/--
info: def ObeliskV6.Analysis.Information.FormEntropy.collision : ℝ → ℝ :=
fun (m : ℝ) => -Real.log ((1 + m ^ 2) / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FormEntropy.collision

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.collision_strictAnti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.collision_strictAnti

/--
info: ObeliskV6.Analysis.Information.FormEntropy.collision_strictAnti :
  StrictAntiOn ObeliskV6.Analysis.Information.FormEntropy.collision (Set.Icc 0 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.collision_strictAnti

/--
info: def ObeliskV6.Analysis.Information.FormEntropy.tsallis : ℝ → ℝ :=
fun (m : ℝ) => (1 - m ^ 2) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FormEntropy.tsallis

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.tsallis_strictAnti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.tsallis_strictAnti

/--
info: ObeliskV6.Analysis.Information.FormEntropy.tsallis_strictAnti :
  StrictAntiOn ObeliskV6.Analysis.Information.FormEntropy.tsallis (Set.Icc 0 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.tsallis_strictAnti

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.boundary_iff_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.boundary_iff_equal

/--
info: ObeliskV6.Analysis.Information.FormEntropy.boundary_iff_equal (g : ℝ → ℝ) (hg : StrictAntiOn g (Set.Icc 0 1)) (r t : ℝ)
  (hr : r ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) : r = t ↔ g r = g t
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.boundary_iff_equal

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.exterior_iff_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.exterior_iff_lower

/--
info: ObeliskV6.Analysis.Information.FormEntropy.exterior_iff_lower (g : ℝ → ℝ) (hg : StrictAntiOn g (Set.Icc 0 1)) (r t : ℝ)
  (hr : r ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) : t < r ↔ g r < g t
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.exterior_iff_lower

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.interior_iff_higher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.interior_iff_higher

/--
info: ObeliskV6.Analysis.Information.FormEntropy.interior_iff_higher (g : ℝ → ℝ) (hg : StrictAntiOn g (Set.Icc 0 1)) (r t : ℝ)
  (hr : r ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) : r < t ↔ g t < g r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.interior_iff_higher

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.point_on_boundary_iff_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.point_on_boundary_iff_entropy

/--
info: ObeliskV6.Analysis.Information.FormEntropy.point_on_boundary_iff_entropy (g : ℝ → ℝ) (hg : StrictAntiOn g (Set.Icc 0 1))
  {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h) (h1 : p.h < 1) (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
  Obelisk.OnLateralInterface p ↔ g p.r = g (1 - p.h)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.point_on_boundary_iff_entropy

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.point_exterior_iff_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.point_exterior_iff_entropy

/--
info: ObeliskV6.Analysis.Information.FormEntropy.point_exterior_iff_entropy (g : ℝ → ℝ) (hg : StrictAntiOn g (Set.Icc 0 1))
  {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h) (h1 : p.h < 1) (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
  1 - p.h < p.r ↔ g p.r < g (1 - p.h)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.point_exterior_iff_entropy

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.entropies_mark_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.entropies_mark_boundary

/--
info: ObeliskV6.Analysis.Information.FormEntropy.entropies_mark_boundary {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h)
  (h1 : p.h < 1) (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
  (Obelisk.OnLateralInterface p ↔
      ObeliskV6.Analysis.Information.FormEntropy.shannon p.r =
        ObeliskV6.Analysis.Information.FormEntropy.shannon (1 - p.h)) ∧
    (Obelisk.OnLateralInterface p ↔
        ObeliskV6.Analysis.Information.FormEntropy.collision p.r =
          ObeliskV6.Analysis.Information.FormEntropy.collision (1 - p.h)) ∧
      (Obelisk.OnLateralInterface p ↔
        ObeliskV6.Analysis.Information.FormEntropy.tsallis p.r =
          ObeliskV6.Analysis.Information.FormEntropy.tsallis (1 - p.h))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.entropies_mark_boundary

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.fisher_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.fisher_binary

/--
info: ObeliskV6.Analysis.Information.FormEntropy.fisher_binary (m : ℝ) (h1 : m < 1) (h2 : -1 < m) :
  (1 / 2) ^ 2 / ((1 + m) / 2) + (-(1 / 2)) ^ 2 / ((1 - m) / 2) = 1 / (1 - m ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.fisher_binary

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.arcsin_normalises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.arcsin_normalises

/--
info: ObeliskV6.Analysis.Information.FormEntropy.arcsin_normalises (m : ℝ) (h1 : m < 1) (h2 : -1 < m) :
  HasDerivAt Real.arcsin (1 / √(1 - m ^ 2)) m ∧ (1 / √(1 - m ^ 2)) ^ 2 = 1 / (1 - m ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.arcsin_normalises

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.weighted_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.weighted_angle

/--
info: ObeliskV6.Analysis.Information.FormEntropy.weighted_angle (c₁ c₂ : ℝ) (h1 : 0 < c₁) (h2 : 0 < c₂) :
  (c₁ * 1 * 0 + c₂ * 1 * 1) ^ 2 / ((c₁ * 1 * 1 + c₂ * 1 * 1) * (c₁ * 0 * 0 + c₂ * 1 * 1)) = c₂ / (c₁ + c₂)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.weighted_angle

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.fortyfive_iff_equal_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.fortyfive_iff_equal_weights

/--
info: ObeliskV6.Analysis.Information.FormEntropy.fortyfive_iff_equal_weights (c₁ c₂ : ℝ) (h1 : 0 < c₁) (h2 : 0 < c₂) :
  c₂ / (c₁ + c₂) = 1 / 2 ↔ c₁ = c₂
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.fortyfive_iff_equal_weights

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.sqrt_two_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.sqrt_two_sq

/--
info: ObeliskV6.Analysis.Information.FormEntropy.sqrt_two_sq : √2 * √2 = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.sqrt_two_sq

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.boundary_profile_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.boundary_profile_deriv

/--
info: ObeliskV6.Analysis.Information.FormEntropy.boundary_profile_deriv (ℓ : ℝ) :
  HasDerivAt (fun (ℓ : ℝ) => Real.sin (ℓ / √2)) (Real.cos (ℓ / √2) * (1 / √2)) ℓ ∧
    HasDerivAt (fun (ℓ : ℝ) => Real.cos (ℓ / √2) * (1 / √2)) (-Real.sin (ℓ / √2) / 2) ℓ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.boundary_profile_deriv

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.boundary_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.boundary_curvature

/--
info: ObeliskV6.Analysis.Information.FormEntropy.boundary_curvature (ℓ : ℝ) (hf : Real.sin (ℓ / √2) ≠ 0) :
  -deriv (deriv fun (ℓ : ℝ) => Real.sin (ℓ / √2)) ℓ / Real.sin (ℓ / √2) = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.boundary_curvature

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.base_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.base_curvature

/--
info: ObeliskV6.Analysis.Information.FormEntropy.base_curvature (ℓ : ℝ) (hf : Real.sin ℓ ≠ 0) :
  -deriv (deriv Real.sin) ℓ / Real.sin ℓ = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.base_curvature

/--
info: 'ObeliskV6.Analysis.Information.FormEntropy.curvature_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormEntropy.curvature_ratio

/--
info: ObeliskV6.Analysis.Information.FormEntropy.curvature_ratio (ℓ ℓ' : ℝ) (hf : Real.sin (ℓ / √2) ≠ 0)
  (hf' : Real.sin ℓ' ≠ 0) :
  -deriv (deriv fun (ℓ : ℝ) => Real.sin (ℓ / √2)) ℓ / Real.sin (ℓ / √2) =
    1 / 2 * (-deriv (deriv Real.sin) ℓ' / Real.sin ℓ')
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormEntropy.curvature_ratio
