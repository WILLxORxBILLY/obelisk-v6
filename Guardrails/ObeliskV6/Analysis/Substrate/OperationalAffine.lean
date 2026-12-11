import ObeliskV6.Analysis.Substrate.OperationalAffine

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalAffine`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalAffine — `ObeliskV6/Analysis/Substrate/OperationalAffine.lean` -/

/--
info: def Obelisk.Substrate.Operational.prepare.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] → [inst_1 : Module ℝ V] → V →ᵃ[ℝ] ℝ × V :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] => (AffineMap.const ℝ V 1).prod (AffineMap.id ℝ V)
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.prepare

/--
info: 'Obelisk.Substrate.Operational.prepare_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.prepare_apply

/--
info: Obelisk.Substrate.Operational.prepare_apply.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (x : V) :
  (Obelisk.Substrate.Operational.prepare : V → ℝ × V) x = (1, x)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.prepare_apply

/--
info: 'Obelisk.Substrate.Operational.prepare_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.prepare_injective

/--
info: Obelisk.Substrate.Operational.prepare_injective.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] :
  Function.Injective (⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.prepare_injective

/--
info: def Obelisk.Substrate.Operational.homogenizeEffect.{u_1} : {V : Type u_1} →
  [inst : AddCommGroup V] → [inst_1 : Module ℝ V] → (V →ᵃ[ℝ] ℝ) → ℝ × V →ₗ[ℝ] ℝ :=
fun {V : Type u_1} [AddCommGroup V] [Module ℝ V] (f : V →ᵃ[ℝ] ℝ) =>
  { toFun := fun (z : ℝ × V) => z.1 * (f : V → ℝ) 0 + (f.linear : V → ℝ) z.2, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.homogenizeEffect

/--
info: 'Obelisk.Substrate.Operational.homogenizeEffect_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.homogenizeEffect_apply

/--
info: Obelisk.Substrate.Operational.homogenizeEffect_apply.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (f : V →ᵃ[ℝ] ℝ)
  (t : ℝ) (v : V) :
  (Obelisk.Substrate.Operational.homogenizeEffect f : ℝ × V → ℝ) (t, v) = t * (f : V → ℝ) 0 + (f.linear : V → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.homogenizeEffect_apply

/--
info: 'Obelisk.Substrate.Operational.homogenizeEffect_prepare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.homogenizeEffect_prepare

/--
info: Obelisk.Substrate.Operational.homogenizeEffect_prepare.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  (f : V →ᵃ[ℝ] ℝ) (x : V) :
  (Obelisk.Substrate.Operational.homogenizeEffect f : ℝ × V → ℝ)
      ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x) =
    (f : V → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.homogenizeEffect_prepare

/--
info: 'Obelisk.Substrate.Operational.prepare_combo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.prepare_combo

/--
info: Obelisk.Substrate.Operational.prepare_combo.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (x y : V) (a b : ℝ)
  (hab : a + b = 1) :
  (Obelisk.Substrate.Operational.prepare : V → ℝ × V) (a • x + b • y) =
    a • (Obelisk.Substrate.Operational.prepare : V → ℝ × V) x +
      b • (Obelisk.Substrate.Operational.prepare : V → ℝ × V) y
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.prepare_combo

/--
info: 'Obelisk.Substrate.Operational.prepare_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.prepare_convex

/--
info: Obelisk.Substrate.Operational.prepare_convex.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] {S : Set V}
  (hS : Convex ℝ S) : Convex ℝ ((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' S)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.prepare_convex

/--
info: 'Obelisk.Substrate.Operational.affineSpan_le_of_binary_preparations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.affineSpan_le_of_binary_preparations

/--
info: Obelisk.Substrate.Operational.affineSpan_le_of_binary_preparations.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  {K P : Set V} (spectral : ∀ x ∈ K, ∃ p ∈ P, ∃ q ∈ P, ∃ (a : ℝ), x = a • p + (1 - a) • q) :
  affineSpan ℝ K ≤ affineSpan ℝ P
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.affineSpan_le_of_binary_preparations

/--
info: 'Obelisk.Substrate.Operational.affineSpan_pure_eq_top_of_spectral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.affineSpan_pure_eq_top_of_spectral

/--
info: Obelisk.Substrate.Operational.affineSpan_pure_eq_top_of_spectral.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  {K P : Set V} (spans : affineSpan ℝ K = ⊤)
  (spectral : ∀ x ∈ K, ∃ p ∈ P, ∃ q ∈ P, ∃ (a : ℝ), x = a • p + (1 - a) • q) : affineSpan ℝ P = ⊤
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.affineSpan_pure_eq_top_of_spectral

/--
info: 'Obelisk.Substrate.Operational.affineSpan_eq_top_iff_homogeneous_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.affineSpan_eq_top_iff_homogeneous_span

/--
info: Obelisk.Substrate.Operational.affineSpan_eq_top_iff_homogeneous_span.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V]
  {S : Set V} (hne : S.Nonempty) :
  affineSpan ℝ S = ⊤ ↔ Submodule.span ℝ ((⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' S) = ⊤
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.affineSpan_eq_top_iff_homogeneous_span

/--
info: 'Obelisk.Substrate.Operational.homogenizeEffect_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.homogenizeEffect_unique

/--
info: Obelisk.Substrate.Operational.homogenizeEffect_unique.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (f : V →ᵃ[ℝ] ℝ)
  (L : ℝ × V →ₗ[ℝ] ℝ)
  (h : ∀ (x : V), (L : ℝ × V → ℝ) ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x) = (f : V → ℝ) x) :
  L = Obelisk.Substrate.Operational.homogenizeEffect f
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.homogenizeEffect_unique

/--
info: 'Obelisk.Substrate.Operational.prepare_midpoint_extreme' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.prepare_midpoint_extreme

/--
info: Obelisk.Substrate.Operational.prepare_midpoint_extreme.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] {P : Set V}
  (extreme : ∀ p ∈ P, ∀ q ∈ P, (1 / 2) • p + (1 / 2) • q ∈ P → p = q) (p : ℝ × V) :
  p ∈ (⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' P →
    ∀ q ∈ (⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' P,
      (1 / 2) • p + (1 / 2) • q ∈ (⇑Obelisk.Substrate.Operational.prepare : V → ℝ × V) '' P → p = q
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.prepare_midpoint_extreme
