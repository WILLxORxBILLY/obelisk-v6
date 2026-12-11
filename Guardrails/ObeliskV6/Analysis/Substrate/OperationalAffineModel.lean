import ObeliskV6.Analysis.Substrate.OperationalAffineModel

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalAffineModel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalAffineModel — `ObeliskV6/Analysis/Substrate/OperationalAffineModel.lean` -/

/--
info: 'Obelisk.Substrate.Operational.mem_prepare_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.mem_prepare_image

/--
info: Obelisk.Substrate.Operational.mem_prepare_image.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] {S : Set V}
  (z : ℝ × V) : z ∈ (⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' S ↔ z.1 = 1 ∧ z.2 ∈ S
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.mem_prepare_image

/--
info: 'Obelisk.Substrate.Operational.prepare_mem_extremePoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.prepare_mem_extremePoints_iff

/--
info: Obelisk.Substrate.Operational.prepare_mem_extremePoints_iff.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  {S : Set V} (p : V) :
  (Obelisk.Substrate.Operational.prepare : V → ℝ × V) p ∈
      Set.extremePoints ℝ ((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' S) ↔
    p ∈ Set.extremePoints ℝ S
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.prepare_mem_extremePoints_iff

/--
info: 'Obelisk.Substrate.Operational.prepare_extremePoints_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.prepare_extremePoints_image

/--
info: Obelisk.Substrate.Operational.prepare_extremePoints_image.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (S : Set V) :
  (⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' Set.extremePoints ℝ S =
    Set.extremePoints ℝ ((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' S)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.prepare_extremePoints_image

/--
info: structure Obelisk.Substrate.Operational.AffineReciprocalModel.{u_1} (V : Type u_1) [AddCommGroup V] [Module ℝ V] :
  Type u_1
number of parameters: 3
fields:
  Obelisk.Substrate.Operational.AffineReciprocalModel.state : Set V
  Obelisk.Substrate.Operational.AffineReciprocalModel.nonempty : self.state.Nonempty
  Obelisk.Substrate.Operational.AffineReciprocalModel.convex : Convex ℝ self.state
  Obelisk.Substrate.Operational.AffineReciprocalModel.spans : affineSpan ℝ self.state = ⊤
  Obelisk.Substrate.Operational.AffineReciprocalModel.effect : (↑(Set.extremePoints ℝ self.state) : Type u_1) →
      V →ᵃ[ℝ] ℝ
  Obelisk.Substrate.Operational.AffineReciprocalModel.calibrated : ∀
      (p : (↑(Set.extremePoints ℝ self.state) : Type u_1)), (self.effect p : V → ℝ) (↑p : V) = 1
  Obelisk.Substrate.Operational.AffineReciprocalModel.effect_range : ∀
      (p : (↑(Set.extremePoints ℝ self.state) : Type u_1)),
      ∀ x ∈ self.state, 0 ≤ (self.effect p : V → ℝ) x ∧ (self.effect p : V → ℝ) x ≤ 1
  Obelisk.Substrate.Operational.AffineReciprocalModel.reciprocal : ∀
      (p q : (↑(Set.extremePoints ℝ self.state) : Type u_1)),
      (self.effect p : V → ℝ) (↑q : V) = (self.effect q : V → ℝ) (↑p : V)
  Obelisk.Substrate.Operational.AffineReciprocalModel.spectral : ∀ x ∈ self.state,
      ∃ (p : (↑(Set.extremePoints ℝ self.state) : Type u_1)) (q : (↑(Set.extremePoints ℝ self.state) : Type u_1)) (a :
        ℝ), 0 ≤ a ∧ a ≤ 1 ∧ (self.effect p : V → ℝ) (↑q : V) = 0 ∧ x = a • (↑p : V) + (1 - a) • (↑q : V)
constructor:
  Obelisk.Substrate.Operational.AffineReciprocalModel.mk.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
    (state : Set V) (nonempty : state.Nonempty) (convex : Convex ℝ state) (spans : affineSpan ℝ state = ⊤)
    (effect : (↑(Set.extremePoints ℝ state) : Type u_1) → V →ᵃ[ℝ] ℝ)
    (calibrated : ∀ (p : (↑(Set.extremePoints ℝ state) : Type u_1)), (effect p : V → ℝ) (↑p : V) = 1)
    (effect_range :
      ∀ (p : (↑(Set.extremePoints ℝ state) : Type u_1)),
        ∀ x ∈ state, 0 ≤ (effect p : V → ℝ) x ∧ (effect p : V → ℝ) x ≤ 1)
    (reciprocal :
      ∀ (p q : (↑(Set.extremePoints ℝ state) : Type u_1)), (effect p : V → ℝ) (↑q : V) = (effect q : V → ℝ) (↑p : V))
    (spectral :
      ∀ x ∈ state,
        ∃ (p : (↑(Set.extremePoints ℝ state) : Type u_1)) (q : (↑(Set.extremePoints ℝ state) : Type u_1)) (a : ℝ),
          0 ≤ a ∧ a ≤ 1 ∧ (effect p : V → ℝ) (↑q : V) = 0 ∧ x = a • (↑p : V) + (1 - a) • (↑q : V)) :
    Obelisk.Substrate.Operational.AffineReciprocalModel V
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.AffineReciprocalModel

/--
info: def Obelisk.Substrate.Operational.AffineReciprocalModel.originalPure.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] →
    [inst_1 : Module ℝ V] →
      (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) →
        (↑((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' Set.extremePoints ℝ D.state) : Type u_1) →
          (↑(Set.extremePoints ℝ D.state) : Type u_1) :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] (D : Obelisk.Substrate.Operational.AffineReciprocalModel V)
    (p : (↑((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' Set.extremePoints ℝ D.state) : Type u_1)) =>
  ⟨(↑p : ℝ × V).2, ⋯⟩
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.AffineReciprocalModel.originalPure

/--
info: def Obelisk.Substrate.Operational.AffineReciprocalModel.preparedPure.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] →
    [inst_1 : Module ℝ V] →
      (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) →
        (↑(Set.extremePoints ℝ D.state) : Type u_1) →
          (↑((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' Set.extremePoints ℝ D.state) : Type u_1) :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] (D : Obelisk.Substrate.Operational.AffineReciprocalModel V)
    (p : (↑(Set.extremePoints ℝ D.state) : Type u_1)) =>
  ⟨(Obelisk.Substrate.Operational.prepare : V → ℝ × V) (↑p : V), ⋯⟩
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.AffineReciprocalModel.preparedPure

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.original_prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.original_prepared

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.original_prepared.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) (p : (↑(Set.extremePoints ℝ D.state) : Type u_1)) :
  D.originalPure (D.preparedPure p) = p
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.original_prepared

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.prepare_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.prepare_original

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.prepare_original.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (D : Obelisk.Substrate.Operational.AffineReciprocalModel V)
  (p : (↑((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' Set.extremePoints ℝ D.state) : Type u_1)) :
  (Obelisk.Substrate.Operational.prepare : V → ℝ × V) (↑(D.originalPure p) : V) = (↑p : ℝ × V)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.prepare_original

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.pure_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.pure_nonempty

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.pure_nonempty.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) : (Set.extremePoints ℝ D.state).Nonempty
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.pure_nonempty

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.pure_spans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.pure_spans

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.pure_spans.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) : affineSpan ℝ (Set.extremePoints ℝ D.state) = ⊤
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.pure_spans

/--
info: def Obelisk.Substrate.Operational.AffineReciprocalModel.homogeneous.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] →
    [inst_1 : Module ℝ V] →
      Obelisk.Substrate.Operational.AffineReciprocalModel V → Obelisk.Substrate.Operational.ReciprocalModel (ℝ × V) :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) =>
  { state := (⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' D.state,
    pure := (⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' Set.extremePoints ℝ D.state,
    mass := LinearMap.fst ℝ ℝ V, nonempty := ⋯, normalized := ⋯, convex := ⋯, pure_extreme := ⋯, spans := ⋯,
    effect :=
      fun (p : (↑((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' Set.extremePoints ℝ D.state) : Type u_1)) =>
      Obelisk.Substrate.Operational.homogenizeEffect (D.effect (D.originalPure p)),
    calibrated := ⋯, effect_range := ⋯, reciprocal := ⋯, spectral := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.AffineReciprocalModel.homogeneous

/--
info: def Obelisk.Substrate.Operational.AffineReciprocalModel.preparationCone.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] →
    [inst_1 : Module ℝ V] → Obelisk.Substrate.Operational.AffineReciprocalModel V → Set (ℝ × V) :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) =>
  {z : ℝ × V | ∃ (a : ℝ), 0 ≤ a ∧ ∃ x ∈ D.state, z = a • (Obelisk.Substrate.Operational.prepare : V → ℝ × V) x}
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.AffineReciprocalModel.preparationCone

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.preparationCone_eq_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.preparationCone_eq_homogeneous

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.preparationCone_eq_homogeneous.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℝ V] (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) :
  D.preparationCone = D.homogeneous.preparationCone
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.preparationCone_eq_homogeneous

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.effects_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.effects_separate

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.effects_separate.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) [FiniteDimensional ℝ V] {x y : V}
  (h : ∀ (p : (↑(Set.extremePoints ℝ D.state) : Type u_1)), (D.effect p : V → ℝ) x = (D.effect p : V → ℝ) y) : x = y
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.effects_separate

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.exists_quadraticLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.exists_quadraticLaw

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.exists_quadraticLaw.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℝ V] (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) [FiniteDimensional ℝ V] :
  ∃ (c : V) (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    c ∈ D.state ∧
      J.e = (Obelisk.Substrate.Operational.prepare : V → ℝ × V) c ∧
        J.trace = LinearMap.fst ℝ ℝ V ∧
          Obelisk.Substrate.FormallyReal J ∧
            (∀ (p : (↑(Set.extremePoints ℝ D.state) : Type u_1)) (x : V),
                (J.mul ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) (↑p : V))
                      ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x)).1 =
                  2 * (D.effect p : V → ℝ) x) ∧
              ∀ (p q : (↑(Set.extremePoints ℝ D.state) : Type u_1)),
                (D.effect p : V → ℝ) (↑q : V) = 0 → (1 / 2) • (↑p : V) + (1 / 2) • (↑q : V) = c
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.exists_quadraticLaw

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.exists_quadraticLaw_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.exists_quadraticLaw_geometry

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.exists_quadraticLaw_geometry.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℝ V] (D : Obelisk.Substrate.Operational.AffineReciprocalModel V) [FiniteDimensional ℝ V] :
  ∃ (c : V) (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    c ∈ D.state ∧
      J.e = (Obelisk.Substrate.Operational.prepare : V → ℝ × V) c ∧
        J.trace = LinearMap.fst ℝ ℝ V ∧
          Obelisk.Substrate.FormallyReal J ∧
            (∀ (p : (↑(Set.extremePoints ℝ D.state) : Type u_1)) (x : V),
                (J.mul ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) (↑p : V))
                      ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x)).1 =
                  2 * (D.effect p : V → ℝ) x) ∧
              (∀ (p : (↑(Set.extremePoints ℝ D.state) : Type u_1)), (D.effect p : V → ℝ) c = 1 / 2) ∧
                (∀ (x : V), x ∈ D.state ↔ 0 ≤ J.norm ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x)) ∧
                  (∀ (x : V),
                      x ∈ Set.extremePoints ℝ D.state ↔
                        J.norm ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x) = 0) ∧
                    (∀ (z : ℝ × V), z ∈ D.preparationCone ↔ 0 ≤ z.1 ∧ 0 ≤ J.norm z) ∧
                      ∀ (p q : (↑(Set.extremePoints ℝ D.state) : Type u_1)),
                        (D.effect p : V → ℝ) (↑q : V) = 0 → (1 / 2) • (↑p : V) + (1 / 2) • (↑q : V) = c
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.exists_quadraticLaw_geometry
