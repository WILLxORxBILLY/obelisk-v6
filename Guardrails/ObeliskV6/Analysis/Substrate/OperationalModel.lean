import ObeliskV6.Analysis.Substrate.OperationalModel

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalModel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalModel — `ObeliskV6/Analysis/Substrate/OperationalModel.lean` -/

/--
info: structure Obelisk.Substrate.Operational.ReciprocalModel.{u_1} (E : Type u_1) [AddCommGroup E] [Module ℝ E] : Type u_1
number of parameters: 3
fields:
  Obelisk.Substrate.Operational.ReciprocalModel.state : Set E
  Obelisk.Substrate.Operational.ReciprocalModel.pure : Set E
  Obelisk.Substrate.Operational.ReciprocalModel.mass : E →ₗ[ℝ] ℝ
  Obelisk.Substrate.Operational.ReciprocalModel.nonempty : self.state.Nonempty
  Obelisk.Substrate.Operational.ReciprocalModel.normalized : ∀ x ∈ self.state, (self.mass : E → ℝ) x = 1
  Obelisk.Substrate.Operational.ReciprocalModel.convex : Convex ℝ self.state
  Obelisk.Substrate.Operational.ReciprocalModel.pure_extreme : self.pure ⊆ Set.extremePoints ℝ self.state
  Obelisk.Substrate.Operational.ReciprocalModel.spans : Submodule.span ℝ self.pure = ⊤
  Obelisk.Substrate.Operational.ReciprocalModel.effect : (↑self.pure : Type u_1) → E →ₗ[ℝ] ℝ
  Obelisk.Substrate.Operational.ReciprocalModel.calibrated : ∀ (p : (↑self.pure : Type u_1)),
      (self.effect p : E → ℝ) (↑p : E) = 1
  Obelisk.Substrate.Operational.ReciprocalModel.effect_range : ∀ (p : (↑self.pure : Type u_1)),
      ∀ x ∈ self.state, 0 ≤ (self.effect p : E → ℝ) x ∧ (self.effect p : E → ℝ) x ≤ 1
  Obelisk.Substrate.Operational.ReciprocalModel.reciprocal : ∀ (p q : (↑self.pure : Type u_1)),
      (self.effect p : E → ℝ) (↑q : E) = (self.effect q : E → ℝ) (↑p : E)
  Obelisk.Substrate.Operational.ReciprocalModel.spectral : ∀ x ∈ self.state,
      ∃ (p : (↑self.pure : Type u_1)) (q : (↑self.pure : Type u_1)) (a : ℝ),
        0 ≤ a ∧ a ≤ 1 ∧ (self.effect p : E → ℝ) (↑q : E) = 0 ∧ x = a • (↑p : E) + (1 - a) • (↑q : E)
constructor:
  Obelisk.Substrate.Operational.ReciprocalModel.mk.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    (state pure : Set E) (mass : E →ₗ[ℝ] ℝ) (nonempty : state.Nonempty) (normalized : ∀ x ∈ state, (mass : E → ℝ) x = 1)
    (convex : Convex ℝ state) (pure_extreme : pure ⊆ Set.extremePoints ℝ state) (spans : Submodule.span ℝ pure = ⊤)
    (effect : (↑pure : Type u_1) → E →ₗ[ℝ] ℝ) (calibrated : ∀ (p : (↑pure : Type u_1)), (effect p : E → ℝ) (↑p : E) = 1)
    (effect_range : ∀ (p : (↑pure : Type u_1)), ∀ x ∈ state, 0 ≤ (effect p : E → ℝ) x ∧ (effect p : E → ℝ) x ≤ 1)
    (reciprocal : ∀ (p q : (↑pure : Type u_1)), (effect p : E → ℝ) (↑q : E) = (effect q : E → ℝ) (↑p : E))
    (spectral :
      ∀ x ∈ state,
        ∃ (p : (↑pure : Type u_1)) (q : (↑pure : Type u_1)) (a : ℝ),
          0 ≤ a ∧ a ≤ 1 ∧ (effect p : E → ℝ) (↑q : E) = 0 ∧ x = a • (↑p : E) + (1 - a) • (↑q : E)) :
    Obelisk.Substrate.Operational.ReciprocalModel E
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.ReciprocalModel

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pure_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pure_state

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pure_state.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) : D.pure ⊆ D.state
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pure_state

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pure_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pure_nonempty

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pure_nonempty.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) : D.pure.Nonempty
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pure_nonempty

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.generators_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.generators_span

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.generators_span.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) : Submodule.span ℝ (Set.range Subtype.val) = ⊤
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.generators_span

/--
info: def Obelisk.Substrate.Operational.ReciprocalModel.pairing.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] → Obelisk.Substrate.Operational.ReciprocalModel E → LinearMap.BilinForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (D : Obelisk.Substrate.Operational.ReciprocalModel E) =>
  Obelisk.Substrate.Operational.responsePairing Subtype.val D.effect ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.ReciprocalModel.pairing

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pairing_generator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pairing_generator

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pairing_generator.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) (p : (↑D.pure : Type u_1)) (x : E) :
  ((D.pairing : E → E →ₗ[ℝ] ℝ) (↑p : E) : E → ℝ) x = (D.effect p : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pairing_generator

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pairing_symmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pairing_symmetric

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pairing_symmetric.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) (x y : E) :
  ((D.pairing : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((D.pairing : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pairing_symmetric

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pairing_pure_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pairing_pure_diag

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pairing_pure_diag.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) (p : E) (hp : p ∈ D.pure) :
  ((D.pairing : E → E →ₗ[ℝ] ℝ) p : E → ℝ) p = 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pairing_pure_diag

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pairing_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pairing_nonneg

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pairing_nonneg.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) (x : E) (hx : x ∈ D.state) (y : E) (hy : y ∈ D.state) :
  0 ≤ ((D.pairing : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pairing_nonneg

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pure_midpoint_extreme' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pure_midpoint_extreme

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pure_midpoint_extreme.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) (p : E) (hp : p ∈ D.pure) (q : E) (hq : q ∈ D.pure)
  (hm : (1 / 2) • p + (1 / 2) • q ∈ D.pure) : p = q
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pure_midpoint_extreme

/--
info: def Obelisk.Substrate.Operational.ReciprocalModel.spectralBody.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (D : Obelisk.Substrate.Operational.ReciprocalModel E) →
        [FiniteDimensional ℝ E] → Obelisk.Substrate.Operational.SpectralBody D.pairing :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (D : Obelisk.Substrate.Operational.ReciprocalModel E)
    [FiniteDimensional ℝ E] =>
  { state := D.state, pure := D.pure, mass := D.mass, pure_state := ⋯, normalized := ⋯, convex := ⋯, symmetric := ⋯,
    pure_diag := ⋯, pair_nonneg := ⋯, midpoint_extreme := ⋯, spectral := ⋯, interior := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.ReciprocalModel.spectralBody

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pairing_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pairing_pos

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pairing_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] (x : E) (hx : x ≠ 0) :
  0 < ((D.pairing : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pairing_pos

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.state_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.state_iff

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.state_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] (x : E) :
  x ∈ D.state ↔ (D.mass : E → ℝ) x = 1 ∧ ((D.pairing : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.state_iff

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.pure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.pure_iff

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.pure_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] (x : E) :
  x ∈ D.pure ↔ (D.mass : E → ℝ) x = 1 ∧ ((D.pairing : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x = 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.pure_iff

/--
info: def Obelisk.Substrate.Operational.ReciprocalModel.preparationCone.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.Operational.ReciprocalModel E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (D : Obelisk.Substrate.Operational.ReciprocalModel E) =>
  {z : E | ∃ (a : ℝ), 0 ≤ a ∧ ∃ x ∈ D.state, z = a • x}
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.ReciprocalModel.preparationCone

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.preparationCone_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.preparationCone_iff

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.preparationCone_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] (z : E) :
  z ∈ D.preparationCone ↔ 0 ≤ (D.mass : E → ℝ) z ∧ ((D.pairing : E → E →ₗ[ℝ] ℝ) z : E → ℝ) z ≤ (D.mass : E → ℝ) z ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.preparationCone_iff

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.effects_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.effects_separate

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.effects_separate.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] {x y : E}
  (h : ∀ (p : (↑D.pure : Type u_1)), (D.effect p : E → ℝ) x = (D.effect p : E → ℝ) y) : x = y
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.effects_separate

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.exists_quadraticLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.exists_quadraticLaw

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.exists_quadraticLaw.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (D : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] :
  ∃ (J : Obelisk.Substrate.QuadraticLaw E),
    J.e ∈ D.state ∧
      J.trace = D.mass ∧
        Obelisk.Substrate.FormallyReal J ∧
          (∀ (p : (↑D.pure : Type u_1)) (x : E), (D.mass : E → ℝ) (J.mul (↑p : E) x) = 2 * (D.effect p : E → ℝ) x) ∧
            (∀ (p q : (↑D.pure : Type u_1)),
                (D.effect p : E → ℝ) (↑q : E) = 0 → (1 / 2) • (↑p : E) + (1 / 2) • (↑q : E) = J.e) ∧
              ∀ (x y : E),
                Obelisk.Substrate.form J x y =
                  2 * (((D.pairing : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y - (D.mass : E → ℝ) x * (D.mass : E → ℝ) y)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.exists_quadraticLaw

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.exists_quadraticLaw_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.exists_quadraticLaw_geometry

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.exists_quadraticLaw_geometry.{u_1} {E : Type u_1} [AddCommGroup E]
  [Module ℝ E] (D : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] :
  ∃ (J : Obelisk.Substrate.QuadraticLaw E),
    J.e ∈ D.state ∧
      J.trace = D.mass ∧
        Obelisk.Substrate.FormallyReal J ∧
          (∀ (p : (↑D.pure : Type u_1)) (x : E), (D.mass : E → ℝ) (J.mul (↑p : E) x) = 2 * (D.effect p : E → ℝ) x) ∧
            (∀ (p : (↑D.pure : Type u_1)), (D.effect p : E → ℝ) J.e = 1 / 2) ∧
              (∀ (x : E), x ∈ D.state ↔ (J.trace : E → ℝ) x = 1 ∧ 0 ≤ J.norm x) ∧
                (∀ (x : E), x ∈ D.pure ↔ (J.trace : E → ℝ) x = 1 ∧ J.norm x = 0) ∧
                  (∀ (x : E), x ∈ D.preparationCone ↔ 0 ≤ (J.trace : E → ℝ) x ∧ 0 ≤ J.norm x) ∧
                    ∀ (p q : (↑D.pure : Type u_1)),
                      (D.effect p : E → ℝ) (↑q : E) = 0 → (1 / 2) • (↑p : E) + (1 / 2) • (↑q : E) = J.e
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.exists_quadraticLaw_geometry
