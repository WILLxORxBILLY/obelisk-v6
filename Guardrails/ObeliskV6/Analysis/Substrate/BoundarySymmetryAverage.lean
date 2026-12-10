import ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage — `ObeliskV6/Analysis/Substrate/BoundarySymmetryAverage.lean` -/

/--
info: def Obelisk.Substrate.coordForm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → [FiniteDimensional ℝ E] → LinearMap.BilinForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] =>
  LinearMap.mk₂ ℝ
    (fun (u v : E) =>
      ∑ i : Fin (Module.finrank ℝ E),
        (((Module.finBasis ℝ E).repr : E → Fin (Module.finrank ℝ E) →₀ ℝ) u : Fin (Module.finrank ℝ E) → ℝ) i *
          (((Module.finBasis ℝ E).repr : E → Fin (Module.finrank ℝ E) →₀ ℝ) v : Fin (Module.finrank ℝ E) → ℝ) i)
    ⋯ ⋯ ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.coordForm

/--
info: 'Obelisk.Substrate.coordForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordForm_apply

/--
info: Obelisk.Substrate.coordForm_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (u v : E) :
  ((Obelisk.Substrate.coordForm : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ∑ i : Fin (Module.finrank ℝ E),
      (((Module.finBasis ℝ E).repr : E → Fin (Module.finrank ℝ E) →₀ ℝ) u : Fin (Module.finrank ℝ E) → ℝ) i *
        (((Module.finBasis ℝ E).repr : E → Fin (Module.finrank ℝ E) →₀ ℝ) v : Fin (Module.finrank ℝ E) → ℝ) i
-/
#guard_msgs in
#check Obelisk.Substrate.coordForm_apply

/--
info: 'Obelisk.Substrate.coordForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordForm_symm

/--
info: Obelisk.Substrate.coordForm_symm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (u v : E) :
  ((Obelisk.Substrate.coordForm : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ((Obelisk.Substrate.coordForm : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.coordForm_symm

/--
info: 'Obelisk.Substrate.coordForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordForm_pos

/--
info: Obelisk.Substrate.coordForm_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (u : E)
  (hu : u ≠ 0) : 0 < ((Obelisk.Substrate.coordForm : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.coordForm_pos

/--
info: def Obelisk.Substrate.avgForm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (G : Subgroup (E ≃ₗ[ℝ] E)) → [Fintype ↥G] → LinearMap.BilinForm ℝ E → LinearMap.BilinForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E)) [Fintype ↥G]
    (B : LinearMap.BilinForm ℝ E) =>
  ∑ g : ↥G, LinearMap.compl₁₂ B (↑(↑g : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) (↑(↑g : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E)
-/
#guard_msgs in
#print Obelisk.Substrate.avgForm

/--
info: 'Obelisk.Substrate.avgForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.avgForm_apply

/--
info: Obelisk.Substrate.avgForm_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E))
  [Fintype ↥G] (B : LinearMap.BilinForm ℝ E) (u v : E) :
  ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ∑ g : ↥G, ((B : E → E →ₗ[ℝ] ℝ) (((↑g : E ≃ₗ[ℝ] E) : E → E) u) : E → ℝ) (((↑g : E ≃ₗ[ℝ] E) : E → E) v)
-/
#guard_msgs in
#check Obelisk.Substrate.avgForm_apply

/--
info: 'Obelisk.Substrate.avgForm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.avgForm_invariant

/--
info: Obelisk.Substrate.avgForm_invariant.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E))
  [Fintype ↥G] (B : LinearMap.BilinForm ℝ E) (h : E ≃ₗ[ℝ] E) (hh : h ∈ G) (u v : E) :
  ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) ((h : E → E) u) : E → ℝ) ((h : E → E) v) =
    ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.avgForm_invariant

/--
info: 'Obelisk.Substrate.avgForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.avgForm_symm

/--
info: Obelisk.Substrate.avgForm_symm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E))
  [Fintype ↥G] (B : LinearMap.BilinForm ℝ E)
  (hB : ∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v = ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u) (u v : E) :
  ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.avgForm_symm

/--
info: 'Obelisk.Substrate.avgForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.avgForm_pos

/--
info: Obelisk.Substrate.avgForm_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (G : Subgroup (E ≃ₗ[ℝ] E)) [Fintype ↥G]
  (B : LinearMap.BilinForm ℝ E) (hB : ∀ (u : E), u ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u) (u : E) (hu : u ≠ 0) :
  0 < ((Obelisk.Substrate.avgForm G B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.avgForm_pos

/--
info: 'Obelisk.Substrate.exists_invariant_form_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_invariant_form_of_finite

/--
info: Obelisk.Substrate.exists_invariant_form_of_finite.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (G : Subgroup (E ≃ₗ[ℝ] E)) [Fintype ↥G] [FiniteDimensional ℝ E] :
  ∃ (B : LinearMap.BilinForm ℝ E),
    (∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v = ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u) ∧
      (∀ (u : E), u ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u) ∧
        ∀ g ∈ G,
          ∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) ((g : E → E) u) : E → ℝ) ((g : E → E) v) = ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.exists_invariant_form_of_finite

/--
info: def Obelisk.Substrate.haarIntegrand.{u_1, u_2} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {G : Type u_2} → [inst_2 : Group G] → (G →* E →ₗ[ℝ] E) → LinearMap.BilinForm ℝ E → E → E → G → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G] (ρ : G →* E →ₗ[ℝ] E)
    (B : LinearMap.BilinForm ℝ E) (u v : E) (g : G) =>
  ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g⁻¹ : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g⁻¹ : E → E) v)
-/
#guard_msgs in
#print Obelisk.Substrate.haarIntegrand

/--
info: 'Obelisk.Substrate.haarIntegrand_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarIntegrand_continuous

/--
info: Obelisk.Substrate.haarIntegrand_continuous.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (u v : E) : Continuous (Obelisk.Substrate.haarIntegrand ρ B u v)
-/
#guard_msgs in
#check Obelisk.Substrate.haarIntegrand_continuous

/--
info: 'Obelisk.Substrate.haarIntegrand_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarIntegrand_integrable

/--
info: Obelisk.Substrate.haarIntegrand_integrable.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (u v : E) : MeasureTheory.Integrable (Obelisk.Substrate.haarIntegrand ρ B u v) MeasureTheory.Measure.haar
-/
#guard_msgs in
#check Obelisk.Substrate.haarIntegrand_integrable

/--
info: def Obelisk.Substrate.haarForm.{u_1, u_2} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {G : Type u_2} →
        [inst_2 : Group G] →
          [inst_3 : TopologicalSpace G] →
            [IsTopologicalGroup G] →
              [CompactSpace G] →
                [T2Space G] →
                  [inst_7 : MeasurableSpace G] →
                    [BorelSpace G] →
                      (ρ : G →* E →ₗ[ℝ] E) →
                        (B : LinearMap.BilinForm ℝ E) →
                          (∀ (u v : E),
                              Continuous fun (g : G) =>
                                ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ)
                                  (((ρ : G → E →ₗ[ℝ] E) g : E → E) v)) →
                            LinearMap.BilinForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
    (hcont :
      ∀ (u v : E),
        Continuous fun (g : G) =>
          ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v)) =>
  LinearMap.mk₂ ℝ (fun (u v : E) => ∫ (g : G), Obelisk.Substrate.haarIntegrand ρ B u v g ∂MeasureTheory.Measure.haar) ⋯
    ⋯ ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.haarForm

/--
info: 'Obelisk.Substrate.haarForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarForm_apply

/--
info: Obelisk.Substrate.haarForm_apply.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (u v : E) :
  ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ∫ (g : G), Obelisk.Substrate.haarIntegrand ρ B u v g ∂MeasureTheory.Measure.haar
-/
#guard_msgs in
#check Obelisk.Substrate.haarForm_apply

/--
info: 'Obelisk.Substrate.haarForm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarForm_invariant

/--
info: Obelisk.Substrate.haarForm_invariant.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (h : G) (u v : E) :
  ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) h : E → E) u) : E → ℝ)
      (((ρ : G → E →ₗ[ℝ] E) h : E → E) v) =
    ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.haarForm_invariant

/--
info: 'Obelisk.Substrate.haarForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarForm_symm

/--
info: Obelisk.Substrate.haarForm_symm.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (hB : ∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v = ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u) (u v : E) :
  ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v =
    ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.haarForm_symm

/--
info: 'Obelisk.Substrate.haarForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.haarForm_pos

/--
info: Obelisk.Substrate.haarForm_pos.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {G : Type u_2} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ρ : G →* E →ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E)
  (hcont :
    ∀ (u v : E),
      Continuous fun (g : G) =>
        ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v))
  (hB : ∀ (u : E), u ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u) (u : E) (hu : u ≠ 0) :
  0 < ((Obelisk.Substrate.haarForm ρ B hcont : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.haarForm_pos

/--
info: 'Obelisk.Substrate.exists_invariant_form_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_invariant_form_of_compact

/--
info: Obelisk.Substrate.exists_invariant_form_of_compact.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {G : Type u_2} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] (ρ : G →* E →ₗ[ℝ] E) [FiniteDimensional ℝ E]
  (hρ : ∀ (f : E →ₗ[ℝ] ℝ) (u : E), Continuous fun (g : G) => (f : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u)) :
  ∃ (B : LinearMap.BilinForm ℝ E),
    (∀ (u v : E), ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v = ((B : E → E →ₗ[ℝ] ℝ) v : E → ℝ) u) ∧
      (∀ (u : E), u ≠ 0 → 0 < ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) u) ∧
        ∀ (g : G) (u v : E),
          ((B : E → E →ₗ[ℝ] ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) u) : E → ℝ) (((ρ : G → E →ₗ[ℝ] E) g : E → E) v) =
            ((B : E → E →ₗ[ℝ] ℝ) u : E → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.exists_invariant_form_of_compact

/--
info: def Obelisk.Substrate.formLaw.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] →
    [inst_1 : Module ℝ V] →
      (B : LinearMap.BilinForm ℝ V) →
        (∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) →
          Obelisk.Substrate.QuadraticLaw (ℝ × V) :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) =>
  { mul := fun (x y : ℝ × V) => (x.1 * y.1 + ((B : V → V →ₗ[ℝ] ℝ) x.2 : V → ℝ) y.2, x.1 • y.2 + y.1 • x.2), e := (1, 0),
    mul_e := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯, trace := LinearMap.fst ℝ ℝ V, trace_e := ⋯,
    norm := fun (x : ℝ × V) => x.1 ^ 2 - ((B : V → V →ₗ[ℝ] ℝ) x.2 : V → ℝ) x.2, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.formLaw

/--
info: 'Obelisk.Substrate.gauge_sq_eq_const_mul_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.gauge_sq_eq_const_mul_form

/--
info: Obelisk.Substrate.gauge_sq_eq_const_mul_form.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (N : V → ℝ)
  (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u) (hpos : ∀ (u : V), u ≠ 0 → 0 < N u)
  (B : LinearMap.BilinForm ℝ V) (hBpos : ∀ (u : V), u ≠ 0 → 0 < ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u) (G : Set (V →ₗ[ℝ] V))
  (hinv :
    ∀ g ∈ G,
      ∀ (u : V), ((B : V → V →ₗ[ℝ] ℝ) ((g : V → V) u) : V → ℝ) ((g : V → V) u) = ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u)
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) :
  ∃ (c : ℝ), 0 < c ∧ ∀ (u : V), N u ^ 2 = c * ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u
-/
#guard_msgs in
#check Obelisk.Substrate.gauge_sq_eq_const_mul_form

/--
info: 'Obelisk.Substrate.exists_quadraticLaw_of_transitive_form_isometries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_quadraticLaw_of_transitive_form_isometries

/--
info: Obelisk.Substrate.exists_quadraticLaw_of_transitive_form_isometries.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u) (hpos : ∀ (u : V), u ≠ 0 → 0 < N u)
  (B : LinearMap.BilinForm ℝ V)
  (hBsymm : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u)
  (hBpos : ∀ (u : V), u ≠ 0 → 0 < ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u) (G : Set (V →ₗ[ℝ] V))
  (hinv :
    ∀ g ∈ G,
      ∀ (u : V), ((B : V → V →ₗ[ℝ] ℝ) ((g : V → V) u) : V → ℝ) ((g : V → V) u) = ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) u)
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    J.e = (1, 0) ∧ ∀ (x : ℝ × V), J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.exists_quadraticLaw_of_transitive_form_isometries

/--
info: 'Obelisk.Substrate.exists_quadraticLaw_of_transitive_finite_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_quadraticLaw_of_transitive_finite_group

/--
info: Obelisk.Substrate.exists_quadraticLaw_of_transitive_finite_group.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
  (hpos : ∀ (u : V), u ≠ 0 → 0 < N u) (G : Subgroup (V ≃ₗ[ℝ] V)) [Fintype ↥G]
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ g ∈ G, (g : V → V) u = v) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    J.e = (1, 0) ∧ ∀ (x : ℝ × V), J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.exists_quadraticLaw_of_transitive_finite_group

/--
info: 'Obelisk.Substrate.exists_quadraticLaw_of_transitive_compact_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_quadraticLaw_of_transitive_compact_group

/--
info: Obelisk.Substrate.exists_quadraticLaw_of_transitive_compact_group.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℝ V] [FiniteDimensional ℝ V] (N : V → ℝ) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
  (hpos : ∀ (u : V), u ≠ 0 → 0 < N u) {G : Type u_2} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (ρ : G →* V →ₗ[ℝ] V)
  (hρ : ∀ (f : V →ₗ[ℝ] ℝ) (u : V), Continuous fun (g : G) => (f : V → ℝ) (((ρ : G → V →ₗ[ℝ] V) g : V → V) u))
  (htrans : ∀ (u v : V), N u = 1 → N v = 1 → ∃ (g : G), ((ρ : G → V →ₗ[ℝ] V) g : V → V) u = v) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw (ℝ × V)),
    J.e = (1, 0) ∧ ∀ (x : ℝ × V), J.mul x x = (x.1 ^ 2 + N x.2 ^ 2, (2 * x.1) • x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.exists_quadraticLaw_of_transitive_compact_group
