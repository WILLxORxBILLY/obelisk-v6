import ObeliskV6.Analysis.Substrate.OperationalInterior

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalInterior`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalInterior — `ObeliskV6/Analysis/Substrate/OperationalInterior.lean` -/

/--
info: 'Obelisk.Substrate.Operational.mass_eq_sum_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.mass_eq_sum_repr

/--
info: Obelisk.Substrate.Operational.mass_eq_sum_repr.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {ι : Type u_2}
  [Fintype ι] (basis : Module.Basis ι ℝ E) (mass : E →ₗ[ℝ] ℝ)
  (normalized : ∀ (i : ι), (mass : E → ℝ) ((basis : ι → E) i) = 1) (v : E) :
  (mass : E → ℝ) v = ∑ i : ι, ((basis.repr : E → ι →₀ ℝ) v : ι → ℝ) i
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.mass_eq_sum_repr

/--
info: 'Obelisk.Substrate.Operational.basis_centroid_thick' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.basis_centroid_thick

/--
info: Obelisk.Substrate.Operational.basis_centroid_thick.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {ι : Type u_2} [Fintype ι] [Nonempty ι] (basis : Module.Basis ι ℝ E) (mass : E →ₗ[ℝ] ℝ) {K : Set E}
  (convex : Convex ℝ K) (inBody : ∀ (i : ι), (basis : ι → E) i ∈ K)
  (normalized : ∀ (i : ι), (mass : E → ℝ) ((basis : ι → E) i) = 1) :
  ∃ x ∈ K, Obelisk.Substrate.Operational.ThickAt K mass x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.basis_centroid_thick

/--
info: 'Obelisk.Substrate.Operational.exists_thickAt_of_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.exists_thickAt_of_span

/--
info: Obelisk.Substrate.Operational.exists_thickAt_of_span.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] {K P : Set E} (mass : E →ₗ[ℝ] ℝ) (convex : Convex ℝ K) (nonempty : P.Nonempty)
  (inBody : P ⊆ K) (normalized : ∀ p ∈ P, (mass : E → ℝ) p = 1) (spans : Submodule.span ℝ P = ⊤) :
  ∃ x ∈ K, Obelisk.Substrate.Operational.ThickAt K mass x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.exists_thickAt_of_span
