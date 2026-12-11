import ObeliskV6.Analysis.Substrate.ReciprocalQuadratic

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.ReciprocalQuadratic`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.ReciprocalQuadratic — `ObeliskV6/Analysis/Substrate/ReciprocalQuadratic.lean` -/

/--
info: 'Obelisk.Substrate.formLaw_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_mul

/--
info: Obelisk.Substrate.formLaw_mul.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) (x y : ℝ × V) :
  (Obelisk.Substrate.formLaw B hB).mul x y = (x.1 * y.1 + ((B : V → V →ₗ[ℝ] ℝ) x.2 : V → ℝ) y.2, x.1 • y.2 + y.1 • x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_mul

/--
info: 'Obelisk.Substrate.formLaw_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_unit

/--
info: Obelisk.Substrate.formLaw_unit.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) :
  (Obelisk.Substrate.formLaw B hB).e = (1, 0)
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_unit

/--
info: 'Obelisk.Substrate.formLaw_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_trace

/--
info: Obelisk.Substrate.formLaw_trace.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) (x : ℝ × V) :
  ((Obelisk.Substrate.formLaw B hB).trace : ℝ × V → ℝ) x = x.1
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_trace

/--
info: 'Obelisk.Substrate.formLaw_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_norm

/--
info: Obelisk.Substrate.formLaw_norm.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) (x : ℝ × V) :
  (Obelisk.Substrate.formLaw B hB).norm x = x.1 ^ 2 - ((B : V → V →ₗ[ℝ] ℝ) x.2 : V → ℝ) x.2
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_norm

/--
info: 'Obelisk.Substrate.formLaw_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_form

/--
info: Obelisk.Substrate.formLaw_form.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) (x y : ℝ × V) :
  Obelisk.Substrate.form (Obelisk.Substrate.formLaw B hB) x y = ((B : V → V →ₗ[ℝ] ℝ) x.2 : V → ℝ) y.2 - x.1 * y.1
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_form

/--
info: 'Obelisk.Substrate.formLaw_form_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_form_horizontal

/--
info: Obelisk.Substrate.formLaw_form_horizontal.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) (u v : V) :
  Obelisk.Substrate.form (Obelisk.Substrate.formLaw B hB) (0, u) (0, v) = ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_form_horizontal

/--
info: 'Obelisk.Substrate.formLaw_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_formallyReal

/--
info: Obelisk.Substrate.formLaw_formallyReal.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u)
  (hpos : ∀ (v : V), v ≠ 0 → 0 < ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) v) :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.formLaw B hB)
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_formallyReal

/--
info: 'Obelisk.Substrate.formLaw_pos_of_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_pos_of_formallyReal

/--
info: Obelisk.Substrate.formLaw_pos_of_formallyReal.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u)
  (hfr : Obelisk.Substrate.FormallyReal (Obelisk.Substrate.formLaw B hB)) (v : V) (hv : v ≠ 0) :
  0 < ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_pos_of_formallyReal

/--
info: 'Obelisk.Substrate.formLaw_formallyReal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_formallyReal_iff

/--
info: Obelisk.Substrate.formLaw_formallyReal_iff.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.formLaw B hB) ↔
    ∀ (v : V), v ≠ 0 → 0 < ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_formallyReal_iff

/--
info: 'Obelisk.Substrate.formLaw_horizontal_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_horizontal_square

/--
info: Obelisk.Substrate.formLaw_horizontal_square.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) (v : V) :
  (Obelisk.Substrate.formLaw B hB).mul (0, v) (0, v) =
    ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) v • (Obelisk.Substrate.formLaw B hB).e
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_horizontal_square

/--
info: 'Obelisk.Substrate.formLaw_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formLaw_residual

/--
info: Obelisk.Substrate.formLaw_residual.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hB : ∀ (u v : V), ((B : V → V →ₗ[ℝ] ℝ) u : V → ℝ) v = ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) u) (t : ℝ) (v : V) :
  (Obelisk.Substrate.formLaw B hB).norm (t, v) = t ^ 2 - ((B : V → V →ₗ[ℝ] ℝ) v : V → ℝ) v
-/
#guard_msgs in
#check Obelisk.Substrate.formLaw_residual

/--
info: def Obelisk.Substrate.responseLaw.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) →
        (∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) →
          (τ : E →ₗ[ℝ] ℝ) →
            (c : E) →
              (τ : E → ℝ) c = 1 →
                (∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) → Obelisk.Substrate.QuadraticLaw E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
    (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) =>
  {
    mul := fun (x y : E) =>
      (τ : E → ℝ) x • y + (τ : E → ℝ) y • x +
        (2 * (((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y - (τ : E → ℝ) x * (τ : E → ℝ) y)) • c,
    e := c, mul_e := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯, trace := τ, trace_e := hc,
    norm := fun (x : E) => 2 * (τ : E → ℝ) x ^ 2 - 2 * ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.responseLaw

/--
info: 'Obelisk.Substrate.responseLaw_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_unit

/--
info: Obelisk.Substrate.responseLaw_unit.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) :
  (Obelisk.Substrate.responseLaw C hC τ c hc hcenter).e = c
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_unit

/--
info: 'Obelisk.Substrate.responseLaw_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_trace

/--
info: Obelisk.Substrate.responseLaw_trace.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) (x : E) :
  ((Obelisk.Substrate.responseLaw C hC τ c hc hcenter).trace : E → ℝ) x = (τ : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_trace

/--
info: 'Obelisk.Substrate.responseLaw_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_mul

/--
info: Obelisk.Substrate.responseLaw_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) (x y : E) :
  (Obelisk.Substrate.responseLaw C hC τ c hc hcenter).mul x y =
    (τ : E → ℝ) x • y + (τ : E → ℝ) y • x +
      (2 * (((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y - (τ : E → ℝ) x * (τ : E → ℝ) y)) • c
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_mul

/--
info: 'Obelisk.Substrate.responseLaw_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_norm

/--
info: Obelisk.Substrate.responseLaw_norm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) (x : E) :
  (Obelisk.Substrate.responseLaw C hC τ c hc hcenter).norm x =
    2 * (τ : E → ℝ) x ^ 2 - 2 * ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_norm

/--
info: 'Obelisk.Substrate.responseLaw_mass_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_mass_mul

/--
info: Obelisk.Substrate.responseLaw_mass_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) (x y : E) :
  (τ : E → ℝ) ((Obelisk.Substrate.responseLaw C hC τ c hc hcenter).mul x y) = 2 * ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_mass_mul

/--
info: 'Obelisk.Substrate.responseLaw_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_formallyReal

/--
info: Obelisk.Substrate.responseLaw_formallyReal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2)
  (hpos : ∀ (x : E), x ≠ 0 → 0 < ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x) :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.responseLaw C hC τ c hc hcenter)
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_formallyReal

/--
info: 'Obelisk.Substrate.response_pairing_decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.response_pairing_decompose

/--
info: Obelisk.Substrate.response_pairing_decompose.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) (x : E) :
  ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x =
    (τ : E → ℝ) x ^ 2 / 2 + ((C : E → E →ₗ[ℝ] ℝ) (x - (τ : E → ℝ) x • c) : E → ℝ) (x - (τ : E → ℝ) x • c)
-/
#guard_msgs in
#check Obelisk.Substrate.response_pairing_decompose

/--
info: 'Obelisk.Substrate.response_pairing_pos_of_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.response_pairing_pos_of_tangent

/--
info: Obelisk.Substrate.response_pairing_pos_of_tangent.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x)
  (τ : E →ₗ[ℝ] ℝ) (c : E) (hc : (τ : E → ℝ) c = 1)
  (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2)
  (hpos : ∀ (v : E), (τ : E → ℝ) v = 0 → v ≠ 0 → 0 < ((C : E → E →ₗ[ℝ] ℝ) v : E → ℝ) v) (x : E) :
  x ≠ 0 → 0 < ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.response_pairing_pos_of_tangent

/--
info: 'Obelisk.Substrate.responseLaw_formallyReal_of_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_formallyReal_of_tangent

/--
info: Obelisk.Substrate.responseLaw_formallyReal_of_tangent.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x)
  (τ : E →ₗ[ℝ] ℝ) (c : E) (hc : (τ : E → ℝ) c = 1)
  (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2)
  (hpos : ∀ (v : E), (τ : E → ℝ) v = 0 → v ≠ 0 → 0 < ((C : E → E →ₗ[ℝ] ℝ) v : E → ℝ) v) :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.responseLaw C hC τ c hc hcenter)
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_formallyReal_of_tangent

/--
info: 'Obelisk.Substrate.responseLaw_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_form

/--
info: Obelisk.Substrate.responseLaw_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) (x y : E) :
  Obelisk.Substrate.form (Obelisk.Substrate.responseLaw C hC τ c hc hcenter) x y =
    2 * (((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y - (τ : E → ℝ) x * (τ : E → ℝ) y)
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_form

/--
info: 'Obelisk.Substrate.responseLaw_form_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_form_tangent

/--
info: Obelisk.Substrate.responseLaw_form_tangent.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) (x y : E)
  (hx : (τ : E → ℝ) x = 0) (hy : (τ : E → ℝ) y = 0) :
  Obelisk.Substrate.form (Obelisk.Substrate.responseLaw C hC τ c hc hcenter) x y = 2 * ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_form_tangent

/--
info: 'Obelisk.Substrate.responseLaw_formallyReal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_formallyReal_iff

/--
info: Obelisk.Substrate.responseLaw_formallyReal_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x)
  (τ : E →ₗ[ℝ] ℝ) (c : E) (hc : (τ : E → ℝ) c = 1)
  (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2) :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.responseLaw C hC τ c hc hcenter) ↔
    ∀ (x : E), x ≠ 0 → 0 < ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_formallyReal_iff

/--
info: 'Obelisk.Substrate.responseLaw_norm_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_norm_unique

/--
info: Obelisk.Substrate.responseLaw_norm_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2)
  (J : Obelisk.Substrate.QuadraticLaw E) (he : J.e = c) (htrace : ∀ (x : E), (J.trace : E → ℝ) x = (τ : E → ℝ) x)
  (hmoment : ∀ (x : E), (τ : E → ℝ) (J.mul x x) = 2 * ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x) (x : E) :
  J.norm x = (Obelisk.Substrate.responseLaw C hC τ c hc hcenter).norm x
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_norm_unique

/--
info: 'Obelisk.Substrate.responseLaw_mul_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_mul_unique

/--
info: Obelisk.Substrate.responseLaw_mul_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2)
  (J : Obelisk.Substrate.QuadraticLaw E) (he : J.e = c) (htrace : ∀ (x : E), (J.trace : E → ℝ) x = (τ : E → ℝ) x)
  (hmoment : ∀ (x : E), (τ : E → ℝ) (J.mul x x) = 2 * ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x) (x y : E) :
  J.mul x y = (Obelisk.Substrate.responseLaw C hC τ c hc hcenter).mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_mul_unique

/--
info: 'Obelisk.Substrate.responseLaw_unit_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_unit_unique

/--
info: Obelisk.Substrate.responseLaw_unit_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (τ : E →ₗ[ℝ] ℝ) (c : E) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2)
  (hpos : ∀ (x : E), x ≠ 0 → 0 < ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x) (J : Obelisk.Substrate.QuadraticLaw E)
  (hpair : ∀ (x y : E), (τ : E → ℝ) (J.mul x y) = 2 * ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y) : J.e = c
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_unit_unique

/--
info: 'Obelisk.Substrate.responseLaw_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.responseLaw_unique

/--
info: Obelisk.Substrate.responseLaw_unique.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hC : ∀ (x y : E), ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y = ((C : E → E →ₗ[ℝ] ℝ) y : E → ℝ) x) (τ : E →ₗ[ℝ] ℝ) (c : E)
  (hc : (τ : E → ℝ) c = 1) (hcenter : ∀ (x : E), ((C : E → E →ₗ[ℝ] ℝ) c : E → ℝ) x = (τ : E → ℝ) x / 2)
  (hpos : ∀ (x : E), x ≠ 0 → 0 < ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) x) (J : Obelisk.Substrate.QuadraticLaw E)
  (htrace : ∀ (x : E), (J.trace : E → ℝ) x = (τ : E → ℝ) x)
  (hpair : ∀ (x y : E), (τ : E → ℝ) (J.mul x y) = 2 * ((C : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y) :
  J.e = c ∧
    (∀ (x y : E), J.mul x y = (Obelisk.Substrate.responseLaw C hC τ c hc hcenter).mul x y) ∧
      ∀ (x : E), J.norm x = (Obelisk.Substrate.responseLaw C hC τ c hc hcenter).norm x
-/
#guard_msgs in
#check Obelisk.Substrate.responseLaw_unique

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.exists_response_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.exists_response_law

/--
info: Obelisk.Substrate.Operational.SpectralBody.exists_response_law.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) :
  ∃ (J : Obelisk.Substrate.QuadraticLaw E),
    J.e ∈ D.state ∧
      J.trace = D.mass ∧
        Obelisk.Substrate.FormallyReal J ∧
          (∀ (x y : E), (D.mass : E → ℝ) (J.mul x y) = 2 * ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y) ∧
            (∀ p ∈ D.pure, ∀ q ∈ D.pure, ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) q = 0 → (1 / 2) • p + (1 / 2) • q = J.e) ∧
              ∀ (x y : E),
                Obelisk.Substrate.form J x y =
                  2 * (((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y - (D.mass : E → ℝ) x * (D.mass : E → ℝ) y)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.exists_response_law
