import ObeliskV6.Analysis.Substrate.OperationalPairing

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalPairing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalPairing — `ObeliskV6/Analysis/Substrate/OperationalPairing.lean` -/

/--
info: 'Obelisk.Substrate.Operational.reciprocal_linearCombination_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.reciprocal_linearCombination_eval

/--
info: Obelisk.Substrate.Operational.reciprocal_linearCombination_eval.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {ι : Type u_2} (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ)
  (hrec : ∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) (a : ι →₀ ℝ) (j : ι) :
  ((Finsupp.linearCombination ℝ effect : (ι →₀ ℝ) → E →ₗ[ℝ] ℝ) a : E → ℝ) (p j) =
    (effect j : E → ℝ) ((Finsupp.linearCombination ℝ p : (ι →₀ ℝ) → E) a)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.reciprocal_linearCombination_eval

/--
info: 'Obelisk.Substrate.Operational.reciprocal_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.reciprocal_ker_le

/--
info: Obelisk.Substrate.Operational.reciprocal_ker_le.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {ι : Type u_2}
  (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ) (hspan : Submodule.span ℝ (Set.range p) = ⊤)
  (hrec : ∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) :
  (Finsupp.linearCombination ℝ p).ker ≤ (Finsupp.linearCombination ℝ effect).ker
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.reciprocal_ker_le

/--
info: def Obelisk.Substrate.Operational.responsePairing.{u_1, u_2} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {ι : Type u_2} →
        (p : ι → E) →
          (effect : ι → E →ₗ[ℝ] ℝ) →
            Submodule.span ℝ (Set.range p) = ⊤ →
              (∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) → LinearMap.BilinForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {ι : Type u_2} (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Set.range p) = ⊤)
    (hrec : ∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) =>
  (LinearMap.liftOfSurjective ⋯ :
      { g : (ι →₀ ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ // (Finsupp.linearCombination ℝ p).ker ≤ g.ker } → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    ⟨Finsupp.linearCombination ℝ effect, ⋯⟩
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.responsePairing

/--
info: 'Obelisk.Substrate.Operational.responsePairing_linearCombination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.responsePairing_linearCombination

/--
info: Obelisk.Substrate.Operational.responsePairing_linearCombination.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {ι : Type u_2} (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ) (hspan : Submodule.span ℝ (Set.range p) = ⊤)
  (hrec : ∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) (a : ι →₀ ℝ) :
  (Obelisk.Substrate.Operational.responsePairing p effect hspan hrec : E → E →ₗ[ℝ] ℝ)
      ((Finsupp.linearCombination ℝ p : (ι →₀ ℝ) → E) a) =
    (Finsupp.linearCombination ℝ effect : (ι →₀ ℝ) → E →ₗ[ℝ] ℝ) a
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.responsePairing_linearCombination

/--
info: 'Obelisk.Substrate.Operational.responsePairing_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.responsePairing_generator

/--
info: Obelisk.Substrate.Operational.responsePairing_generator.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {ι : Type u_2} (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ) (hspan : Submodule.span ℝ (Set.range p) = ⊤)
  (hrec : ∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) (i : ι) :
  (Obelisk.Substrate.Operational.responsePairing p effect hspan hrec : E → E →ₗ[ℝ] ℝ) (p i) = effect i
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.responsePairing_generator

/--
info: 'Obelisk.Substrate.Operational.responsePairing_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.responsePairing_symmetric

/--
info: Obelisk.Substrate.Operational.responsePairing_symmetric.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {ι : Type u_2} (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ) (hspan : Submodule.span ℝ (Set.range p) = ⊤)
  (hrec : ∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) (x y : E) :
  ((Obelisk.Substrate.Operational.responsePairing p effect hspan hrec : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y =
    ((Obelisk.Substrate.Operational.responsePairing p effect hspan hrec : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.responsePairing_symmetric

/--
info: 'Obelisk.Substrate.Operational.responsePairing_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.responsePairing_unique

/--
info: Obelisk.Substrate.Operational.responsePairing_unique.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {ι : Type u_2} (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ) (hspan : Submodule.span ℝ (Set.range p) = ⊤)
  (hrec : ∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) (B : LinearMap.BilinForm ℝ E)
  (hB : ∀ (i : ι), (B : E → E →ₗ[ℝ] ℝ) (p i) = effect i) :
  B = Obelisk.Substrate.Operational.responsePairing p effect hspan hrec
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.responsePairing_unique

/--
info: 'Obelisk.Substrate.Operational.reciprocal_iff_symmetric_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.reciprocal_iff_symmetric_extension

/--
info: Obelisk.Substrate.Operational.reciprocal_iff_symmetric_extension.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {ι : Type u_2} (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ) (hspan : Submodule.span ℝ (Set.range p) = ⊤) :
  (∀ (i j : ι), (effect i : E → ℝ) (p j) = (effect j : E → ℝ) (p i)) ↔
    ∃ (B : LinearMap.BilinForm ℝ E),
      (∀ (i : ι), (B : E → E →ₗ[ℝ] ℝ) (p i) = effect i) ∧
        ∀ (x y : E), ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((B : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.reciprocal_iff_symmetric_extension
