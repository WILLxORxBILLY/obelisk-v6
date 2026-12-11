import ObeliskV6.Analysis.Projective.CrossRatio

/-! # Guard entries for `ObeliskV6.Analysis.Projective.CrossRatio`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Projective.CrossRatio — `ObeliskV6/Analysis/Projective/CrossRatio.lean` -/

/--
info: def Obelisk.Projective.crossRatio : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (a b c d : ℝ) => (a - c) * (b - d) / ((a - d) * (b - c))
-/
#guard_msgs in
#print Obelisk.Projective.crossRatio

/--
info: def Obelisk.Projective.moebius : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (α β γ δ x : ℝ) => (α * x + β) / (γ * x + δ)
-/
#guard_msgs in
#print Obelisk.Projective.moebius

/--
info: 'Obelisk.Projective.moebius_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.moebius_sub

/--
info: Obelisk.Projective.moebius_sub (α β γ δ x y : ℝ) (hx : γ * x + δ ≠ 0) (hy : γ * y + δ ≠ 0) :
  Obelisk.Projective.moebius α β γ δ x - Obelisk.Projective.moebius α β γ δ y =
    (α * δ - β * γ) * (x - y) / ((γ * x + δ) * (γ * y + δ))
-/
#guard_msgs in
#check Obelisk.Projective.moebius_sub

/--
info: 'Obelisk.Projective.crossRatio_moebius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.crossRatio_moebius

/--
info: Obelisk.Projective.crossRatio_moebius (α β γ δ a b c d : ℝ) (hdet : α * δ - β * γ ≠ 0)
  (hden : ∀ x ∈ {a, b, c, d}, γ * x + δ ≠ 0) (hcr : (a - d) * (b - c) ≠ 0) :
  Obelisk.Projective.crossRatio (Obelisk.Projective.moebius α β γ δ a) (Obelisk.Projective.moebius α β γ δ b)
      (Obelisk.Projective.moebius α β γ δ c) (Obelisk.Projective.moebius α β γ δ d) =
    Obelisk.Projective.crossRatio a b c d
-/
#guard_msgs in
#check Obelisk.Projective.crossRatio_moebius

/--
info: def Obelisk.Projective.twoPortInvariant : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (a b c d : ℝ) => |Real.log |Obelisk.Projective.crossRatio a b c d||
-/
#guard_msgs in
#print Obelisk.Projective.twoPortInvariant

/--
info: 'Obelisk.Projective.crossRatio_swap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.crossRatio_swap_left

/--
info: Obelisk.Projective.crossRatio_swap_left (a b c d : ℝ) (h1 : (a - d) * (b - c) ≠ 0) (h2 : (b - d) * (a - c) ≠ 0) :
  Obelisk.Projective.crossRatio b a c d = (Obelisk.Projective.crossRatio a b c d)⁻¹
-/
#guard_msgs in
#check Obelisk.Projective.crossRatio_swap_left

/--
info: 'Obelisk.Projective.twoPortInvariant_swap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.twoPortInvariant_swap_left

/--
info: Obelisk.Projective.twoPortInvariant_swap_left (a b c d : ℝ) (h1 : (a - d) * (b - c) ≠ 0) (h2 : (b - d) * (a - c) ≠ 0) :
  Obelisk.Projective.twoPortInvariant b a c d = Obelisk.Projective.twoPortInvariant a b c d
-/
#guard_msgs in
#check Obelisk.Projective.twoPortInvariant_swap_left

/--
info: 'Obelisk.Projective.twoPortInvariant_moebius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.twoPortInvariant_moebius

/--
info: Obelisk.Projective.twoPortInvariant_moebius (α β γ δ a b c d : ℝ) (hdet : α * δ - β * γ ≠ 0)
  (hden : ∀ x ∈ {a, b, c, d}, γ * x + δ ≠ 0) (hcr : (a - d) * (b - c) ≠ 0) :
  Obelisk.Projective.twoPortInvariant (Obelisk.Projective.moebius α β γ δ a) (Obelisk.Projective.moebius α β γ δ b)
      (Obelisk.Projective.moebius α β γ δ c) (Obelisk.Projective.moebius α β γ δ d) =
    Obelisk.Projective.twoPortInvariant a b c d
-/
#guard_msgs in
#check Obelisk.Projective.twoPortInvariant_moebius

/--
info: 'Obelisk.Projective.crossRatio_rat_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Projective.crossRatio_rat_affine

/--
info: Obelisk.Projective.crossRatio_rat_affine (a b c d : ℚ) :
  Obelisk.Projective.crossRatio (↑a : ℝ) (↑b : ℝ) (↑c : ℝ) (↑d : ℝ) =
    (↑(ObeliskV6.Forms.PortCrossRatio.crossRatio (a, 1) (b, 1) (c, 1) (d, 1)) : ℝ)
-/
#guard_msgs in
#check Obelisk.Projective.crossRatio_rat_affine
