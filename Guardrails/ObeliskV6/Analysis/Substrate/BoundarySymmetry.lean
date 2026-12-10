import ObeliskV6.Analysis.Substrate.BoundarySymmetry

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.BoundarySymmetry`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.BoundarySymmetry — `ObeliskV6/Analysis/Substrate/BoundarySymmetry.lean` -/

/--
info: def Obelisk.Substrate.gaugeSquare.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [InnerProductSpace ℝ V] → (V → ℝ) → ℝ × V → ℝ × V :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : V → ℝ) (x : ℝ × V) =>
  (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)
-/
#guard_msgs in
#print Obelisk.Substrate.gaugeSquare

/--
info: def Obelisk.Substrate.innerLaw.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → ℝ → Obelisk.Substrate.QuadraticLaw (ℝ × V) :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) =>
  { mul := fun (x y : ℝ × V) => (x.1 * y.1 + c ^ 2 * inner ℝ x.2 y.2, x.1 • y.2 + y.1 • x.2), e := (1, 0), mul_e := ⋯,
    mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯, trace := LinearMap.fst ℝ ℝ V, trace_e := ⋯,
    norm := fun (x : ℝ × V) => x.1 ^ 2 - c ^ 2 * inner ℝ x.2 x.2, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.innerLaw

/--
info: 'Obelisk.Substrate.gauge_eq_const_mul_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.gauge_eq_const_mul_norm

/--
info: Obelisk.Substrate.gauge_eq_const_mul_norm.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u) (hpos : ∀ (u : V), u ≠ 0 → 0 < N u)
  (G : Set (V →ₗ[ℝ] V)) (hiso : ∀ g ∈ G, ∀ (u : V), ‖(g : V → V) u‖ = ‖u‖)
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) : ∃ (c : ℝ), 0 < c ∧ ∀ (u : V), N u = c * ‖u‖
-/
#guard_msgs in
#check Obelisk.Substrate.gauge_eq_const_mul_norm

/--
info: 'Obelisk.Substrate.exists_quadraticLaw_of_transitive_isometries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_quadraticLaw_of_transitive_isometries

/--
info: Obelisk.Substrate.exists_quadraticLaw_of_transitive_isometries.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
  (hpos : ∀ (u : V), u ≠ 0 → 0 < N u) (G : Set (V →ₗ[ℝ] V)) (hiso : ∀ g ∈ G, ∀ (u : V), ‖(g : V → V) u‖ = ‖u‖)
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    J.e = (1, 0) ∧ ∀ (x : ℝ × V), J.mul x x = Obelisk.Substrate.gaugeSquare N x
-/
#guard_msgs in
#check Obelisk.Substrate.exists_quadraticLaw_of_transitive_isometries
