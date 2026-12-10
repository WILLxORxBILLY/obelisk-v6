import ObeliskV6.Analysis.Substrate.AutDimension

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.AutDimension`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.AutDimension — `ObeliskV6/Analysis/Substrate/AutDimension.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.traceKer.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Submodule ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) => J.trace.ker
-/
#guard_msgs in
#print Obelisk.Substrate.traceKer

/--
info: 'Obelisk.Substrate.mul_unit_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_unit_smul

/--
info: Obelisk.Substrate.mul_unit_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x : E) : J.mul (c • J.e) x = c • x
-/
#guard_msgs in
#check Obelisk.Substrate.mul_unit_smul

/--
info: 'Obelisk.Substrate.mul_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_expand

/--
info: Obelisk.Substrate.mul_expand.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) :
  J.mul x y =
    ((J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
            Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y)) •
          J.e +
        (J.trace : E → ℝ) x • Obelisk.Substrate.horizontal J y +
      (J.trace : E → ℝ) y • Obelisk.Substrate.horizontal J x
-/
#guard_msgs in
#check Obelisk.Substrate.mul_expand

/--
info: 'Obelisk.Substrate.trace_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_mul

/--
info: Obelisk.Substrate.trace_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) :
  (J.trace : E → ℝ) (J.mul x y) =
    (J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
      Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y)
-/
#guard_msgs in
#check Obelisk.Substrate.trace_mul

/--
info: def Obelisk.Substrate.IsAut.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → (E ≃ₗ[ℝ] E) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (f : E ≃ₗ[ℝ] E) =>
  (∀ (x y : E), (f : E → E) (J.mul x y) = J.mul ((f : E → E) x) ((f : E → E) y)) ∧ (f : E → E) J.e = J.e
-/
#guard_msgs in
#print Obelisk.Substrate.IsAut

/--
info: def Obelisk.Substrate.IsAutOne.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → (E ≃ₗ[ℝ] E) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (f : E ≃ₗ[ℝ] E) =>
  Obelisk.Substrate.IsAut J f ∧ (LinearMap.det : (E →ₗ[ℝ] E) → ℝ) (↑f : E →ₗ[ℝ] E) = 1
-/
#guard_msgs in
#print Obelisk.Substrate.IsAutOne

/--
info: 'Obelisk.Substrate.IsAut.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.IsAut.symm

/--
info: Obelisk.Substrate.IsAut.symm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) : Obelisk.Substrate.IsAut J f.symm
-/
#guard_msgs in
#check Obelisk.Substrate.IsAut.symm

/--
info: 'Obelisk.Substrate.IsAutOne.isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.IsAutOne.isAut

/--
info: Obelisk.Substrate.IsAutOne.isAut.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAutOne J f) :
  Obelisk.Substrate.IsAut J f
-/
#guard_msgs in
#check Obelisk.Substrate.IsAutOne.isAut

/--
info: 'Obelisk.Substrate.det_symm_of_det_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.det_symm_of_det_one

/--
info: Obelisk.Substrate.det_symm_of_det_one.{u_2} {M : Type u_2} [AddCommGroup M] [Module ℝ M] (f : M ≃ₗ[ℝ] M)
  (hf : (LinearMap.det : (M →ₗ[ℝ] M) → ℝ) (↑f : M →ₗ[ℝ] M) = 1) :
  (LinearMap.det : (M →ₗ[ℝ] M) → ℝ) (↑f.symm : M →ₗ[ℝ] M) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.det_symm_of_det_one

/--
info: def Obelisk.Substrate.autSubgroup.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Subgroup (E ≃ₗ[ℝ] E) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  { carrier := {f : E ≃ₗ[ℝ] E | Obelisk.Substrate.IsAut J f}, mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.autSubgroup

/--
info: def Obelisk.Substrate.autOneSubgroup.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Subgroup (E ≃ₗ[ℝ] E) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  { carrier := {f : E ≃ₗ[ℝ] E | Obelisk.Substrate.IsAutOne J f}, mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.autOneSubgroup

/--
info: 'Obelisk.Substrate.aut_trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_trace_eq

/--
info: Obelisk.Substrate.aut_trace_eq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) (x : E) : (J.trace : E → ℝ) ((f : E → E) x) = (J.trace : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.aut_trace_eq

/--
info: 'Obelisk.Substrate.aut_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_horizontal

/--
info: Obelisk.Substrate.aut_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) (x : E) :
  Obelisk.Substrate.horizontal J ((f : E → E) x) = (f : E → E) (Obelisk.Substrate.horizontal J x)
-/
#guard_msgs in
#check Obelisk.Substrate.aut_horizontal

/--
info: 'Obelisk.Substrate.aut_preserves_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_preserves_ker

/--
info: Obelisk.Substrate.aut_preserves_ker.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) {u : E}
  (hu : (J.trace : E → ℝ) u = 0) : (J.trace : E → ℝ) ((f : E → E) u) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.aut_preserves_ker

/--
info: 'Obelisk.Substrate.aut_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_form

/--
info: Obelisk.Substrate.aut_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) {u v : E} (hu : (J.trace : E → ℝ) u = 0)
  (hv : (J.trace : E → ℝ) v = 0) :
  Obelisk.Substrate.form J ((f : E → E) u) ((f : E → E) v) = Obelisk.Substrate.form J u v
-/
#guard_msgs in
#check Obelisk.Substrate.aut_form

/--
info: def Obelisk.Substrate.traceSplit.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] → (J : Obelisk.Substrate.QuadraticLaw E) → E ≃ₗ[ℝ] ℝ × ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  { toFun := fun (x : E) => ((J.trace : E → ℝ) x, ⟨Obelisk.Substrate.horizontal J x, ⋯⟩), map_add' := ⋯, map_smul' := ⋯,
    invFun := fun (p : ℝ × ↥(Obelisk.Substrate.traceKer J)) => p.1 • J.e + (↑p.2 : E), left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.traceSplit

/--
info: 'Obelisk.Substrate.traceSplit_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceSplit_apply

/--
info: Obelisk.Substrate.traceSplit_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  (Obelisk.Substrate.traceSplit J : E → ℝ × ↥(Obelisk.Substrate.traceKer J)) x =
    ((J.trace : E → ℝ) x, ⟨Obelisk.Substrate.horizontal J x, ⋯⟩)
-/
#guard_msgs in
#check Obelisk.Substrate.traceSplit_apply

/--
info: 'Obelisk.Substrate.traceSplit_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceSplit_symm_apply

/--
info: Obelisk.Substrate.traceSplit_symm_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (p : ℝ × ↥(Obelisk.Substrate.traceKer J)) :
  ((Obelisk.Substrate.traceSplit J).symm : ℝ × ↥(Obelisk.Substrate.traceKer J) → E) p = p.1 • J.e + (↑p.2 : E)
-/
#guard_msgs in
#check Obelisk.Substrate.traceSplit_symm_apply

/--
info: 'Obelisk.Substrate.finrank_eq_traceKer_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_eq_traceKer_add_one

/--
info: Obelisk.Substrate.finrank_eq_traceKer_add_one.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] :
  Module.finrank ℝ E = Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J) + 1
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_eq_traceKer_add_one

/--
info: def Obelisk.Substrate.extendKerEquiv.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        (↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → E ≃ₗ[ℝ] E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
    (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =>
  Obelisk.Substrate.traceSplit J ≪≫ₗ (LinearEquiv.refl ℝ ℝ).prodCongr g ≪≫ₗ (Obelisk.Substrate.traceSplit J).symm
-/
#guard_msgs in
#print Obelisk.Substrate.extendKerEquiv

/--
info: 'Obelisk.Substrate.extendKerEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_apply

/--
info: Obelisk.Substrate.extendKerEquiv_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J))
  (x : E) :
  (Obelisk.Substrate.extendKerEquiv J g : E → E) x =
    (J.trace : E → ℝ) x • J.e +
      (↑((g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
            ⟨Obelisk.Substrate.horizontal J x, ⋯⟩) :
        E)
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_apply

/--
info: 'Obelisk.Substrate.extendKerEquiv_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_unit

/--
info: Obelisk.Substrate.extendKerEquiv_unit.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.extendKerEquiv J g : E → E) J.e = J.e
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_unit

/--
info: 'Obelisk.Substrate.extendKerEquiv_on_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_on_ker

/--
info: Obelisk.Substrate.extendKerEquiv_on_ker.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J))
  (u : ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.extendKerEquiv J g : E → E) (↑u : E) =
    (↑((g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E)
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_on_ker

/--
info: 'Obelisk.Substrate.extendKerEquiv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_mul

/--
info: Obelisk.Substrate.extendKerEquiv_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (g h : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.extendKerEquiv J (g * h) =
    Obelisk.Substrate.extendKerEquiv J g * Obelisk.Substrate.extendKerEquiv J h
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_mul

/--
info: 'Obelisk.Substrate.extendKerEquiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_injective

/--
info: Obelisk.Substrate.extendKerEquiv_injective.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) : Function.Injective (Obelisk.Substrate.extendKerEquiv J)
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_injective

/--
info: 'Obelisk.Substrate.extendKerEquiv_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extendKerEquiv_det

/--
info: Obelisk.Substrate.extendKerEquiv_det.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E]
  (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) :
  (LinearMap.det : (E →ₗ[ℝ] E) → ℝ) (↑(Obelisk.Substrate.extendKerEquiv J g) : E →ₗ[ℝ] E) =
    (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
      (↑g : ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J))
-/
#guard_msgs in
#check Obelisk.Substrate.extendKerEquiv_det

/--
info: def Obelisk.Substrate.IsOrth.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        (↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
    (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =>
  ∀ (u v : ↥(Obelisk.Substrate.traceKer J)),
    Obelisk.Substrate.form J (↑((g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E)
        (↑((g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) v) : E) =
      Obelisk.Substrate.form J (↑u : E) (↑v : E)
-/
#guard_msgs in
#print Obelisk.Substrate.IsOrth

/--
info: def Obelisk.Substrate.IsSpecialOrth.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        (↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
    (g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =>
  Obelisk.Substrate.IsOrth J g ∧
    (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
        (↑g : ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =
      1
-/
#guard_msgs in
#print Obelisk.Substrate.IsSpecialOrth

/--
info: def Obelisk.Substrate.specialOrthSubgroup.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        [FiniteDimensional ℝ E] → Subgroup (↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] =>
  {
    carrier :=
      {g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) | Obelisk.Substrate.IsSpecialOrth J g},
    mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.specialOrthSubgroup

/--
info: 'Obelisk.Substrate.extend_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extend_isAut

/--
info: Obelisk.Substrate.extend_isAut.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)} (hg : Obelisk.Substrate.IsOrth J g) :
  Obelisk.Substrate.IsAut J (Obelisk.Substrate.extendKerEquiv J g)
-/
#guard_msgs in
#check Obelisk.Substrate.extend_isAut

/--
info: 'Obelisk.Substrate.extend_isAutOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extend_isAutOne

/--
info: Obelisk.Substrate.extend_isAutOne.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E]
  {g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)}
  (hg : Obelisk.Substrate.IsSpecialOrth J g) : Obelisk.Substrate.IsAutOne J (Obelisk.Substrate.extendKerEquiv J g)
-/
#guard_msgs in
#check Obelisk.Substrate.extend_isAutOne

/--
info: def Obelisk.Substrate.restrictKer.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {f : E ≃ₗ[ℝ] E} →
          Obelisk.Substrate.IsAut J f → ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E}
    (hf : Obelisk.Substrate.IsAut J f) =>
  LinearEquiv.ofLinearMap
    (LinearMap.codRestrict (Obelisk.Substrate.traceKer J) ((↑f : E →ₗ[ℝ] E) ∘ₗ (Obelisk.Substrate.traceKer J).subtype)
      ⋯)
    (LinearMap.codRestrict (Obelisk.Substrate.traceKer J)
      ((↑f.symm : E →ₗ[ℝ] E) ∘ₗ (Obelisk.Substrate.traceKer J).subtype) ⋯)
    ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.restrictKer

/--
info: 'Obelisk.Substrate.restrictKer_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrictKer_coe

/--
info: Obelisk.Substrate.restrictKer_coe.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f)
  (u : ↥(Obelisk.Substrate.traceKer J)) :
  (↑((Obelisk.Substrate.restrictKer J hf : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E) =
    (f : E → E) (↑u : E)
-/
#guard_msgs in
#check Obelisk.Substrate.restrictKer_coe

/--
info: 'Obelisk.Substrate.restrict_isOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrict_isOrth

/--
info: Obelisk.Substrate.restrict_isOrth.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) :
  Obelisk.Substrate.IsOrth J (Obelisk.Substrate.restrictKer J hf)
-/
#guard_msgs in
#check Obelisk.Substrate.restrict_isOrth

/--
info: 'Obelisk.Substrate.extend_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.extend_restrict

/--
info: Obelisk.Substrate.extend_restrict.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) (x : E) :
  (Obelisk.Substrate.extendKerEquiv J (Obelisk.Substrate.restrictKer J hf) : E → E) x = (f : E → E) x
-/
#guard_msgs in
#check Obelisk.Substrate.extend_restrict

/--
info: 'Obelisk.Substrate.restrict_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrict_extend

/--
info: Obelisk.Substrate.restrict_extend.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)}
  (hg : Obelisk.Substrate.IsOrth J g) (u : ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.restrictKer J ⋯ : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u =
    (g : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u
-/
#guard_msgs in
#check Obelisk.Substrate.restrict_extend

/--
info: 'Obelisk.Substrate.restrict_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrict_det

/--
info: Obelisk.Substrate.restrict_det.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  [FiniteDimensional ℝ E] {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAut J f) :
  (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
      (↑(Obelisk.Substrate.restrictKer J hf) : ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =
    (LinearMap.det : (E →ₗ[ℝ] E) → ℝ) (↑f : E →ₗ[ℝ] E)
-/
#guard_msgs in
#check Obelisk.Substrate.restrict_det

/--
info: 'Obelisk.Substrate.restrict_isSpecialOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.restrict_isSpecialOrth

/--
info: Obelisk.Substrate.restrict_isSpecialOrth.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAutOne J f) :
  Obelisk.Substrate.IsSpecialOrth J (Obelisk.Substrate.restrictKer J ⋯)
-/
#guard_msgs in
#check Obelisk.Substrate.restrict_isSpecialOrth

/--
info: def Obelisk.Substrate.autOneEquivSpecialOrth.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        [inst_2 : FiniteDimensional ℝ E] →
          ↥(Obelisk.Substrate.autOneSubgroup J) ≃* ↥(Obelisk.Substrate.specialOrthSubgroup J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] =>
  { toFun := fun (f : ↥(Obelisk.Substrate.autOneSubgroup J)) => ⟨Obelisk.Substrate.restrictKer J ⋯, ⋯⟩,
    invFun := fun (g : ↥(Obelisk.Substrate.specialOrthSubgroup J)) =>
      ⟨Obelisk.Substrate.extendKerEquiv J (↑g : ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)),
        ⋯⟩,
    left_inv := ⋯, right_inv := ⋯, map_mul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.autOneEquivSpecialOrth

/--
info: def Obelisk.Substrate.leftMul.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E →ₗ[ℝ] E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x : E) =>
  { toFun := fun (y : E) => J.mul x y, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.leftMul

/--
info: 'Obelisk.Substrate.mul_on_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_on_split

/--
info: Obelisk.Substrate.mul_on_split.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) (c : ℝ) (u : ↥(Obelisk.Substrate.traceKer J)) :
  J.mul x (c • J.e + (↑u : E)) =
    ((J.trace : E → ℝ) x * c + Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (↑u : E)) • J.e +
        c • Obelisk.Substrate.horizontal J x +
      (J.trace : E → ℝ) x • (↑u : E)
-/
#guard_msgs in
#check Obelisk.Substrate.mul_on_split

/--
info: 'Obelisk.Substrate.leftMul_conj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.leftMul_conj_apply

/--
info: Obelisk.Substrate.leftMul_conj_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) (p : ℝ × ↥(Obelisk.Substrate.traceKer J)) :
  (((Obelisk.Substrate.traceSplit J).conj : Module.End ℝ E → Module.End ℝ (ℝ × ↥(Obelisk.Substrate.traceKer J)))
          (Obelisk.Substrate.leftMul J x) :
        ℝ × ↥(Obelisk.Substrate.traceKer J) → ℝ × ↥(Obelisk.Substrate.traceKer J))
      p =
    ((J.trace : E → ℝ) x * p.1 + Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (↑p.2 : E),
      ⟨p.1 • Obelisk.Substrate.horizontal J x + (J.trace : E → ℝ) x • (↑p.2 : E), ⋯⟩)
-/
#guard_msgs in
#check Obelisk.Substrate.leftMul_conj_apply

/--
info: 'Obelisk.Substrate.trace_leftMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_leftMul

/--
info: Obelisk.Substrate.trace_leftMul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (x : E) :
  (LinearMap.trace ℝ E : (E →ₗ[ℝ] E) → ℝ) (Obelisk.Substrate.leftMul J x) =
    (↑(Module.finrank ℝ E) : ℝ) * (J.trace : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.trace_leftMul

/--
info: 'Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_zero

/--
info: Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E]
  (h0 : Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J) = 0) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAutOne J f) :
  f = 1
-/
#guard_msgs in
#check Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_zero

/--
info: 'Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_one

/--
info: Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_one.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E]
  (h1 : Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J) = 1) {f : E ≃ₗ[ℝ] E} (hf : Obelisk.Substrate.IsAutOne J f) :
  f = 1
-/
#guard_msgs in
#check Obelisk.Substrate.autOne_eq_refl_of_finrank_eq_one

/--
info: def Obelisk.Substrate.headTail : (m : ℕ) → (Fin (m + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin m → ℝ) :=
fun (m : ℕ) => (Fin.consLinearEquiv ℝ fun (x : Fin (m + 1)) => ℝ).symm
-/
#guard_msgs in
#print Obelisk.Substrate.headTail

/--
info: 'Obelisk.Substrate.headTail_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.headTail_apply

/--
info: Obelisk.Substrate.headTail_apply (m : ℕ) (f : Fin (m + 1) → ℝ) :
  (Obelisk.Substrate.headTail m : (Fin (m + 1) → ℝ) → ℝ × (Fin m → ℝ)) f = (f 0, Fin.tail f)
-/
#guard_msgs in
#check Obelisk.Substrate.headTail_apply

/--
info: def Obelisk.Substrate.splitTwo : (k : ℕ) → (Fin (k + 2) → ℝ) ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
fun (k : ℕ) => Obelisk.Substrate.headTail (k + 1) ≪≫ₗ (LinearEquiv.refl ℝ ℝ).prodCongr (Obelisk.Substrate.headTail k)
-/
#guard_msgs in
#print Obelisk.Substrate.splitTwo

/--
info: 'Obelisk.Substrate.splitTwo_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.splitTwo_apply

/--
info: Obelisk.Substrate.splitTwo_apply (k : ℕ) (f : Fin (k + 2) → ℝ) :
  (Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) f =
    (f 0, f 1, fun (i : Fin k) => f i.succ.succ)
-/
#guard_msgs in
#check Obelisk.Substrate.splitTwo_apply

/--
info: def Obelisk.Substrate.planeRot : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
LinearEquiv.prodComm ℝ ℝ ℝ ≪≫ₗ (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.planeRot

/--
info: 'Obelisk.Substrate.planeRot_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.planeRot_apply

/--
info: Obelisk.Substrate.planeRot_apply (p : ℝ × ℝ) : (Obelisk.Substrate.planeRot : ℝ × ℝ → ℝ × ℝ) p = (-p.2, p.1)
-/
#guard_msgs in
#check Obelisk.Substrate.planeRot_apply

/--
info: 'Obelisk.Substrate.planeRot_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.planeRot_det

/--
info: Obelisk.Substrate.planeRot_det :
  (LinearMap.det : (ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) → ℝ) (↑Obelisk.Substrate.planeRot : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.planeRot_det

/--
info: def Obelisk.Substrate.coordRot : (k : ℕ) → (ℝ × ℝ × (Fin k → ℝ)) ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
fun (k : ℕ) =>
  (LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ)).symm ≪≫ₗ
    (Obelisk.Substrate.planeRot.prodCongr (LinearEquiv.refl ℝ (Fin k → ℝ)) ≪≫ₗ LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ))
-/
#guard_msgs in
#print Obelisk.Substrate.coordRot

/--
info: 'Obelisk.Substrate.coordRot_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordRot_apply

/--
info: Obelisk.Substrate.coordRot_apply (k : ℕ) (p : ℝ × ℝ × (Fin k → ℝ)) :
  (Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) p = (-p.2.1, p.1, p.2.2)
-/
#guard_msgs in
#check Obelisk.Substrate.coordRot_apply

/--
info: 'Obelisk.Substrate.coordRot_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordRot_det

/--
info: Obelisk.Substrate.coordRot_det (k : ℕ) :
  (LinearMap.det : (ℝ × ℝ × (Fin k → ℝ) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ)) → ℝ)
      (↑(Obelisk.Substrate.coordRot k) : ℝ × ℝ × (Fin k → ℝ) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ)) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.coordRot_det

/--
info: def Obelisk.Substrate.coordOf.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {k : ℕ} →
          Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J) →
            ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ}
    (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) =>
  b.equivFun ≪≫ₗ Obelisk.Substrate.splitTwo k
-/
#guard_msgs in
#print Obelisk.Substrate.coordOf

/--
info: def Obelisk.Substrate.basisRot.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {k : ℕ} →
          Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J) →
            ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ}
    (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) =>
  Obelisk.Substrate.coordOf J b ≪≫ₗ (Obelisk.Substrate.coordRot k ≪≫ₗ (Obelisk.Substrate.coordOf J b).symm)
-/
#guard_msgs in
#print Obelisk.Substrate.basisRot

/--
info: 'Obelisk.Substrate.coord_basisRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coord_basisRot

/--
info: Obelisk.Substrate.coord_basisRot.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (x : ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.coordOf J b : ↥(Obelisk.Substrate.traceKer J) → ℝ × ℝ × (Fin k → ℝ))
      ((Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) x) =
    (Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ))
      ((Obelisk.Substrate.coordOf J b : ↥(Obelisk.Substrate.traceKer J) → ℝ × ℝ × (Fin k → ℝ)) x)
-/
#guard_msgs in
#check Obelisk.Substrate.coord_basisRot

/--
info: 'Obelisk.Substrate.coordOf_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordOf_single

/--
info: Obelisk.Substrate.coordOf_single.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (i : Fin (k + 2)) :
  (Obelisk.Substrate.coordOf J b : ↥(Obelisk.Substrate.traceKer J) → ℝ × ℝ × (Fin k → ℝ))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) =
    (if i = 0 then 1 else 0, if i = 1 then 1 else 0, fun (j : Fin k) => if i = j.succ.succ then 1 else 0)
-/
#guard_msgs in
#check Obelisk.Substrate.coordOf_single

/--
info: 'Obelisk.Substrate.fin_succ_succ_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fin_succ_succ_ne_zero

/--
info: Obelisk.Substrate.fin_succ_succ_ne_zero {k : ℕ} (j : Fin k) : 0 ≠ j.succ.succ
-/
#guard_msgs in
#check Obelisk.Substrate.fin_succ_succ_ne_zero

/--
info: 'Obelisk.Substrate.fin_succ_succ_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fin_succ_succ_ne_one

/--
info: Obelisk.Substrate.fin_succ_succ_ne_one {k : ℕ} (j : Fin k) : 1 ≠ j.succ.succ
-/
#guard_msgs in
#check Obelisk.Substrate.fin_succ_succ_ne_one

/--
info: 'Obelisk.Substrate.basisRot_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_zero

/--
info: Obelisk.Substrate.basisRot_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) 0) =
    (b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) 1
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_zero

/--
info: 'Obelisk.Substrate.basisRot_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_one

/--
info: Obelisk.Substrate.basisRot_one.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) 1) =
    -(b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) 0
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_one

/--
info: 'Obelisk.Substrate.basisRot_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_two

/--
info: Obelisk.Substrate.basisRot_two.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {k : ℕ} (hk : 1 ≤ k) (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) ⟨2, ⋯⟩) =
    (b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) ⟨2, ⋯⟩
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_two

/--
info: def Obelisk.Substrate.axisSwap.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {k : ℕ} →
          1 ≤ k →
            Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J) →
              ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
    (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) =>
  b.equiv b (Equiv.swap ⟨1, ⋯⟩ ⟨2, ⋯⟩)
-/
#guard_msgs in
#print Obelisk.Substrate.axisSwap

/--
info: 'Obelisk.Substrate.axisSwap_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.axisSwap_basis

/--
info: Obelisk.Substrate.axisSwap_basis.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) (i : Fin (k + 2)) :
  (Obelisk.Substrate.axisSwap J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
      ((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) =
    (b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) ((Equiv.swap ⟨1, ⋯⟩ ⟨2, ⋯⟩ : Fin (k + 2) → Fin (k + 2)) i)
-/
#guard_msgs in
#check Obelisk.Substrate.axisSwap_basis

/--
info: 'Obelisk.Substrate.axisSwap_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.axisSwap_sq

/--
info: Obelisk.Substrate.axisSwap_sq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {k : ℕ} (hk : 1 ≤ k) (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.axisSwap J hk b * Obelisk.Substrate.axisSwap J hk b = 1
-/
#guard_msgs in
#check Obelisk.Substrate.axisSwap_sq

/--
info: def Obelisk.Substrate.transverseRot.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {k : ℕ} →
          1 ≤ k →
            Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J) →
              ↥(Obelisk.Substrate.traceKer J) ≃ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
    (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) =>
  Obelisk.Substrate.axisSwap J hk b * Obelisk.Substrate.basisRot J b * Obelisk.Substrate.axisSwap J hk b
-/
#guard_msgs in
#print Obelisk.Substrate.transverseRot

/--
info: 'Obelisk.Substrate.basisRot_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_det

/--
info: Obelisk.Substrate.basisRot_det.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
      (↑(Obelisk.Substrate.basisRot J b) : ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_det

/--
info: 'Obelisk.Substrate.transverseRot_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.transverseRot_det

/--
info: Obelisk.Substrate.transverseRot_det.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  (LinearMap.det : (↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) → ℝ)
      (↑(Obelisk.Substrate.transverseRot J hk b) :
        ↥(Obelisk.Substrate.traceKer J) →ₗ[ℝ] ↥(Obelisk.Substrate.traceKer J)) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.transverseRot_det

/--
info: 'Obelisk.Substrate.form_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_sum_left

/--
info: Obelisk.Substrate.form_sum_left.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {ι : Type u_2} (s : Finset ι) (u : ι → E) (v : E) :
  Obelisk.Substrate.form J (∑ i ∈ s, u i) v = ∑ i ∈ s, Obelisk.Substrate.form J (u i) v
-/
#guard_msgs in
#check Obelisk.Substrate.form_sum_left

/--
info: 'Obelisk.Substrate.form_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_sum_right

/--
info: Obelisk.Substrate.form_sum_right.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {ι : Type u_2} (s : Finset ι) (u : E) (v : ι → E) :
  Obelisk.Substrate.form J u (∑ i ∈ s, v i) = ∑ i ∈ s, Obelisk.Substrate.form J u (v i)
-/
#guard_msgs in
#check Obelisk.Substrate.form_sum_right

/--
info: 'Obelisk.Substrate.form_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_eq_dot

/--
info: Obelisk.Substrate.form_eq_dot.{u_1, u_2} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : ι),
      Obelisk.Substrate.form J (↑((b : ι → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : ι → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0)
  (u v : ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.form J (↑u : E) (↑v : E) =
    ∑ i : ι,
      (b.equivFun : ↥(Obelisk.Substrate.traceKer J) → ι → ℝ) u i *
        (b.equivFun : ↥(Obelisk.Substrate.traceKer J) → ι → ℝ) v i
-/
#guard_msgs in
#check Obelisk.Substrate.form_eq_dot

/--
info: 'Obelisk.Substrate.sum_eq_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.sum_eq_split

/--
info: Obelisk.Substrate.sum_eq_split (k : ℕ) (f g : Fin (k + 2) → ℝ) :
  ∑ i : Fin (k + 2), f i * g i = f 0 * g 0 + f 1 * g 1 + ∑ i : Fin k, f i.succ.succ * g i.succ.succ
-/
#guard_msgs in
#check Obelisk.Substrate.sum_eq_split

/--
info: 'Obelisk.Substrate.split_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.split_dot

/--
info: Obelisk.Substrate.split_dot (k : ℕ) (f g : Fin (k + 2) → ℝ) :
  ∑ i : Fin (k + 2), f i * g i =
    ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) f).1 *
          ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) g).1 +
        ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) f).2.1 *
          ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) g).2.1 +
      ∑ j : Fin k,
        ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) f).2.2 j *
          ((Obelisk.Substrate.splitTwo k : (Fin (k + 2) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) g).2.2 j
-/
#guard_msgs in
#check Obelisk.Substrate.split_dot

/--
info: 'Obelisk.Substrate.coordRot_preserves_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coordRot_preserves_dot

/--
info: Obelisk.Substrate.coordRot_preserves_dot (k : ℕ) (p q : ℝ × ℝ × (Fin k → ℝ)) :
  ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) p).1 *
          ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) q).1 +
        ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) p).2.1 *
          ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) q).2.1 +
      ∑ j : Fin k,
        ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) p).2.2 j *
          ((Obelisk.Substrate.coordRot k : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)) q).2.2 j =
    p.1 * q.1 + p.2.1 * q.2.1 + ∑ j : Fin k, p.2.2 j * q.2.2 j
-/
#guard_msgs in
#check Obelisk.Substrate.coordRot_preserves_dot

/--
info: 'Obelisk.Substrate.basisRot_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_form

/--
info: Obelisk.Substrate.basisRot_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0)
  (u v : ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.form J
      (↑((Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E)
      (↑((Obelisk.Substrate.basisRot J b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) v) : E) =
    Obelisk.Substrate.form J (↑u : E) (↑v : E)
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_form

/--
info: 'Obelisk.Substrate.equivFun_axisSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.equivFun_axisSwap

/--
info: Obelisk.Substrate.equivFun_axisSwap.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) (u : ↥(Obelisk.Substrate.traceKer J))
  (i : Fin (k + 2)) :
  (b.equivFun : ↥(Obelisk.Substrate.traceKer J) → Fin (k + 2) → ℝ)
      ((Obelisk.Substrate.axisSwap J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) i =
    (b.equivFun : ↥(Obelisk.Substrate.traceKer J) → Fin (k + 2) → ℝ) u
      ((Equiv.swap ⟨1, ⋯⟩ ⟨2, ⋯⟩ : Fin (k + 2) → Fin (k + 2)) i)
-/
#guard_msgs in
#check Obelisk.Substrate.equivFun_axisSwap

/--
info: 'Obelisk.Substrate.axisSwap_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.axisSwap_form

/--
info: Obelisk.Substrate.axisSwap_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0)
  (u v : ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.form J
      (↑((Obelisk.Substrate.axisSwap J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) u) : E)
      (↑((Obelisk.Substrate.axisSwap J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J)) v) :
        E) =
    Obelisk.Substrate.form J (↑u : E) (↑v : E)
-/
#guard_msgs in
#check Obelisk.Substrate.axisSwap_form

/--
info: 'Obelisk.Substrate.transverseRot_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.transverseRot_form

/--
info: Obelisk.Substrate.transverseRot_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0)
  (u v : ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.form J
      (↑((Obelisk.Substrate.transverseRot J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
            u) :
        E)
      (↑((Obelisk.Substrate.transverseRot J hk b : ↥(Obelisk.Substrate.traceKer J) → ↥(Obelisk.Substrate.traceKer J))
            v) :
        E) =
    Obelisk.Substrate.form J (↑u : E) (↑v : E)
-/
#guard_msgs in
#check Obelisk.Substrate.transverseRot_form

/--
info: 'Obelisk.Substrate.basisRot_isSpecialOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_isSpecialOrth

/--
info: Obelisk.Substrate.basisRot_isSpecialOrth.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0) :
  Obelisk.Substrate.IsSpecialOrth J (Obelisk.Substrate.basisRot J b)
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_isSpecialOrth

/--
info: 'Obelisk.Substrate.transverseRot_isSpecialOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.transverseRot_isSpecialOrth

/--
info: Obelisk.Substrate.transverseRot_isSpecialOrth.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J))
  (hb :
    ∀ (i j : Fin (k + 2)),
      Obelisk.Substrate.form J (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (k + 2) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0) :
  Obelisk.Substrate.IsSpecialOrth J (Obelisk.Substrate.transverseRot J hk b)
-/
#guard_msgs in
#check Obelisk.Substrate.transverseRot_isSpecialOrth

/--
info: 'Obelisk.Substrate.basisRot_transverse_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.basisRot_transverse_ne

/--
info: Obelisk.Substrate.basisRot_transverse_ne.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {k : ℕ} (hk : 1 ≤ k)
  (b : Module.Basis (Fin (k + 2)) ℝ ↥(Obelisk.Substrate.traceKer J)) :
  Obelisk.Substrate.basisRot J b * Obelisk.Substrate.transverseRot J hk b ≠
    Obelisk.Substrate.transverseRot J hk b * Obelisk.Substrate.basisRot J b
-/
#guard_msgs in
#check Obelisk.Substrate.basisRot_transverse_ne

/--
info: 'Obelisk.Substrate.exists_form_orthonormal_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_form_orthonormal_basis

/--
info: Obelisk.Substrate.exists_form_orthonormal_basis.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hfr : Obelisk.Substrate.FormallyReal J) :
  ∃ (b : Module.Basis (Fin (Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J))) ℝ ↥(Obelisk.Substrate.traceKer J)),
    ∀ (i j : Fin (Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J))),
      Obelisk.Substrate.form J
          (↑((b : Fin (Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J)) → ↥(Obelisk.Substrate.traceKer J)) i) : E)
          (↑((b : Fin (Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J)) → ↥(Obelisk.Substrate.traceKer J)) j) : E) =
        if i = j then 1 else 0
-/
#guard_msgs in
#check Obelisk.Substrate.exists_form_orthonormal_basis

/--
info: 'Obelisk.Substrate.exists_noncommuting_autOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.exists_noncommuting_autOne

/--
info: Obelisk.Substrate.exists_noncommuting_autOne.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hfr : Obelisk.Substrate.FormallyReal J)
  (h3 : 3 ≤ Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J)) :
  ∃ (f : E ≃ₗ[ℝ] E) (g : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f ∧ Obelisk.Substrate.IsAutOne J g ∧ f * g ≠ g * f
-/
#guard_msgs in
#check Obelisk.Substrate.exists_noncommuting_autOne

/--
info: 'Obelisk.Substrate.finrank_traceKer_eq_two_of_autOne_nontrivial_abelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_traceKer_eq_two_of_autOne_nontrivial_abelian

/--
info: Obelisk.Substrate.finrank_traceKer_eq_two_of_autOne_nontrivial_abelian.{u_1} {E : Type u_1} [AddCommGroup E]
  [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hfr : Obelisk.Substrate.FormallyReal J)
  (hnon : ∃ (f : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f ∧ f ≠ 1)
  (hab : ∀ (f g : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f → Obelisk.Substrate.IsAutOne J g → f * g = g * f) :
  Module.finrank ℝ ↥(Obelisk.Substrate.traceKer J) = 2
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_traceKer_eq_two_of_autOne_nontrivial_abelian

/--
info: 'Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian

/--
info: Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hfr : Obelisk.Substrate.FormallyReal J)
  (hnon : ∃ (f : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f ∧ f ≠ 1)
  (hab : ∀ (f g : E ≃ₗ[ℝ] E), Obelisk.Substrate.IsAutOne J f → Obelisk.Substrate.IsAutOne J g → f * g = g * f) :
  Module.finrank ℝ E = 3
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_eq_three_of_autOne_nontrivial_abelian

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.mul_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.mul_add_right

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.mul_add_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x y z : E) : S.mul x (y + z) = S.mul x y + S.mul x z
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.mul_add_right

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul_right

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (c : ℝ) (x y : E) : S.mul x (c • y) = c • S.mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul_right

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.mul_e_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.mul_e_right

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.mul_e_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) : S.mul x S.e = x
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.mul_e_right

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.smul_e_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.smul_e_inj

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.smul_e_inj.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) {c₁ c₂ : ℝ} (h : c₁ • S.e = c₂ • S.e) : c₁ = c₂
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.smul_e_inj

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.square_coeff_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.square_coeff_unique

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.square_coeff_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) {x : E} (hx : ¬∃ (c : ℝ), x = c • S.e) {a₁ b₁ a₂ b₂ : ℝ}
  (h : a₁ • x + b₁ • S.e = a₂ • x + b₂ • S.e) : a₁ = a₂ ∧ b₁ = b₂
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.square_coeff_unique

/--
info: def Obelisk.Substrate.SubspaceQuadraticLaw.coeffA.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.SubspaceQuadraticLaw E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) =>
  if h : ∃ (c : ℝ), x = c • S.e then 2 * Classical.choose h else Classical.choose ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.SubspaceQuadraticLaw.coeffA

/--
info: def Obelisk.Substrate.SubspaceQuadraticLaw.coeffB.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.SubspaceQuadraticLaw E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) =>
  if h : ∃ (c : ℝ), x = c • S.e then -Classical.choose h ^ 2 else Classical.choose ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.SubspaceQuadraticLaw.coeffB

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul_e

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul_e.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (c : ℝ) : S.coeffA (c • S.e) = 2 * c
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul_e

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffB_smul_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffB_smul_e

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffB_smul_e.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (c : ℝ) : S.coeffB (c • S.e) = -c ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffB_smul_e

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.mul_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.mul_self_eq

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.mul_self_eq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) : S.mul x x = S.coeffA x • x + S.coeffB x • S.e
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.mul_self_eq

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_unique

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) {x : E} (hx : ¬∃ (c : ℝ), x = c • S.e) {a b : ℝ}
  (h : S.mul x x = a • x + b • S.e) : a = S.coeffA x
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_unique

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (r : ℝ) (x : E) : S.coeffA (r • x) = r * S.coeffA x
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_smul

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add_smul_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add_smul_e

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add_smul_e.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x : E) (c : ℝ) : S.coeffA (x + c • S.e) = S.coeffA x + 2 * c
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add_smul_e

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.two_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.two_mul_eq

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.two_mul_eq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x y : E) :
  2 • S.mul x y =
    (S.coeffA (x + y) - S.coeffA x) • x + (S.coeffA (x + y) - S.coeffA y) • y +
      (S.coeffB (x + y) - S.coeffB x - S.coeffB y) • S.e
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.two_mul_eq

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (S : Obelisk.Substrate.SubspaceQuadraticLaw E) (x y : E) : S.coeffA (x + y) = S.coeffA x + S.coeffA y
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.coeffA_add

/--
info: def Obelisk.Substrate.SubspaceQuadraticLaw.toQuadraticLaw.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] → Obelisk.Substrate.SubspaceQuadraticLaw E → Obelisk.Substrate.QuadraticLaw E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (S : Obelisk.Substrate.SubspaceQuadraticLaw E) =>
  { mul := S.mul, e := S.e, mul_e := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯,
    trace := { toFun := fun (x : E) => S.coeffA x / 2, map_add' := ⋯, map_smul' := ⋯ }, trace_e := ⋯,
    norm := fun (x : E) => -S.coeffB x, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.SubspaceQuadraticLaw.toQuadraticLaw

/--
info: 'Obelisk.Substrate.SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace

/--
info: Obelisk.Substrate.SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace.{u_1} {E : Type u_1} [AddCommGroup E]
  [Module ℝ E] (S : Obelisk.Substrate.SubspaceQuadraticLaw E) [FiniteDimensional ℝ E] (x : E) :
  (S.toQuadraticLaw.trace : E → ℝ) x =
    (LinearMap.trace ℝ E : (E →ₗ[ℝ] E) → ℝ) (Obelisk.Substrate.leftMul S.toQuadraticLaw x) / (↑(Module.finrank ℝ E) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace

/-! ## ObeliskV6.Analysis.Substrate.AutDimension — `ObeliskV6/Analysis/Substrate/AutDimension.lean` -/

/--
info: structure Obelisk.Substrate.SubspaceQuadraticLaw.{u_2} (E : Type u_2) [AddCommGroup E] [Module ℝ E] : Type u_2
number of parameters: 3
fields:
  Obelisk.Substrate.SubspaceQuadraticLaw.mul : E → E → E
  Obelisk.Substrate.SubspaceQuadraticLaw.e : E
  Obelisk.Substrate.SubspaceQuadraticLaw.e_ne_zero : self.e ≠ 0
  Obelisk.Substrate.SubspaceQuadraticLaw.mul_e : ∀ (x : E), self.mul self.e x = x
  Obelisk.Substrate.SubspaceQuadraticLaw.mul_comm : ∀ (x y : E), self.mul x y = self.mul y x
  Obelisk.Substrate.SubspaceQuadraticLaw.mul_add : ∀ (x y z : E), self.mul (x + y) z = self.mul x z + self.mul y z
  Obelisk.Substrate.SubspaceQuadraticLaw.mul_smul : ∀ (c : ℝ) (x y : E), self.mul (c • x) y = c • self.mul x y
  Obelisk.Substrate.SubspaceQuadraticLaw.square_mem : ∀ (x : E), ∃ (a : ℝ) (b : ℝ), self.mul x x = a • x + b • self.e
constructor:
  Obelisk.Substrate.SubspaceQuadraticLaw.mk.{u_2} {E : Type u_2} [AddCommGroup E] [Module ℝ E] (mul : E → E → E) (e : E)
    (e_ne_zero : e ≠ 0) (mul_e : ∀ (x : E), mul e x = x) (mul_comm : ∀ (x y : E), mul x y = mul y x)
    (mul_add : ∀ (x y z : E), mul (x + y) z = mul x z + mul y z)
    (mul_smul : ∀ (c : ℝ) (x y : E), mul (c • x) y = c • mul x y)
    (square_mem : ∀ (x : E), ∃ (a : ℝ) (b : ℝ), mul x x = a • x + b • e) : Obelisk.Substrate.SubspaceQuadraticLaw E
-/
#guard_msgs in
#print Obelisk.Substrate.SubspaceQuadraticLaw
