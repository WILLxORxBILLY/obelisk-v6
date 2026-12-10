import ObeliskV6.Analysis.Information.OneBitRefine

/-! # Guard entries for `ObeliskV6.Analysis.Information.OneBitRefine`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.OneBitRefine — `ObeliskV6/Analysis/Information/OneBitRefine.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.self_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.self_inv

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.self_inv {u : ℚ} (h0 : u ≠ 0) (h : u = u⁻¹) : u = 1 ∨ u = -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.self_inv

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.invariant_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.invariant_mass

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.invariant_mass {A : Finset ℚ} {w : ℚ → ℚ} (hnn : ∀ (u : ℚ), 0 ≤ w u)
  (hsupp : ∀ u ∉ A, w u = 0) (h0 : 0 ∉ A) (htot : ∑ u ∈ A, w u = 1) (hsym : ∀ (u : ℚ), w u = w u⁻¹) :
  ∑ u ∈ A, w u ^ 2 ≤ w 1 ^ 2 + w (-1) ^ 2 + (1 - (w 1 + w (-1))) ^ 2 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.invariant_mass

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.invariant_two_thirds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.invariant_two_thirds

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.invariant_two_thirds {A : Finset ℚ} {w : ℚ → ℚ} (hnn : ∀ (u : ℚ), 0 ≤ w u)
  (hsupp : ∀ u ∉ A, w u = 0) (h0 : 0 ∉ A) (htot : ∑ u ∈ A, w u = 1) (hsym : ∀ (u : ℚ), w u = w u⁻¹)
  (hC : 1 / 2 < ∑ u ∈ A, w u ^ 2) : 2 / 3 < w 1 + w (-1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.invariant_two_thirds

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.harmonic_two_thirds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.harmonic_two_thirds

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.harmonic_two_thirds {A : Finset ℚ} {w : ℚ → ℚ} (hnn : ∀ (u : ℚ), 0 ≤ w u)
  (hsupp : ∀ u ∉ A, w u = 0) (h0 : 0 ∉ A) (htot : ∑ u ∈ A, w u = 1) (hsym : ∀ (u : ℚ), w u = w u⁻¹)
  (hC : 1 / 2 < ∑ u ∈ A, w u ^ 2) (hid : w 1 = 0) : 2 / 3 < w (-1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.harmonic_two_thirds

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.eleven_32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.eleven_32

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.eleven_32 {A : Finset ℚ} {w : ℚ → ℚ} (hnn : ∀ (u : ℚ), 0 ≤ w u)
  (hsupp : ∀ u ∉ A, w u = 0) (h0 : 0 ∉ A) (htot : ∑ u ∈ A, w u = 1) (hsym : ∀ (u : ℚ), w u = w u⁻¹)
  (hC : 11 / 32 < ∑ u ∈ A, w u ^ 2) (hid : w 1 = 1 / 4) : 1 / 2 < w (-1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.eleven_32

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.two_thirds_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.two_thirds_sharp

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.two_thirds_sharp :
  (2 / 3) ^ 2 + (1 / 6) ^ 2 + (1 / 6) ^ 2 = 1 / 2 ∧ 2⁻¹ = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.two_thirds_sharp

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.eleven_32_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.eleven_32_sharp

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.eleven_32_sharp :
  (1 / 4) ^ 2 + (1 / 2) ^ 2 + (1 / 8) ^ 2 + (1 / 8) ^ 2 = 11 / 32
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.eleven_32_sharp

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.no_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.no_symmetry

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.no_symmetry {A : Finset ℚ} {w : ℚ → ℚ} (hnn : ∀ (u : ℚ), 0 ≤ w u)
  (hsupp : ∀ u ∉ A, w u = 0) (h0 : 0 ∉ A) (htot : ∑ u ∈ A, w u = 1) (hCR : 1 < ∑ u ∈ A, w u ^ 2 + ∑ u ∈ A, w u * w u⁻¹)
  (hid : w 1 ≤ 1 / 2) : 1 / 2 < w (-1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.no_symmetry

/--
info: 'ObeliskV6.Analysis.Information.OneBitRefine.no_symmetry_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitRefine.no_symmetry_sharp

/--
info: ObeliskV6.Analysis.Information.OneBitRefine.no_symmetry_sharp :
  (1 / 2) ^ 2 + (1 / 2) ^ 2 + (1 / 2 * (1 / 2) + 1 / 2 * (1 / 2)) = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitRefine.no_symmetry_sharp
