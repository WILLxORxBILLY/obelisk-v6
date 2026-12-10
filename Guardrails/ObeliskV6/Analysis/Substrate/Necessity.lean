import ObeliskV6.Analysis.Substrate.Necessity

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Necessity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Necessity — `ObeliskV6/Analysis/Substrate/Necessity.lean` -/

/--
info: def Obelisk.Substrate.diagLaw : (m : ℕ) → (Fin m → ℝ) → Obelisk.Substrate.QuadraticLaw (ℝ × (Fin m → ℝ)) :=
fun (m : ℕ) (ε : Fin m → ℝ) =>
  { mul := fun (x y : ℝ × (Fin m → ℝ)) => (x.1 * y.1 + ∑ i : Fin m, ε i * x.2 i * y.2 i, x.1 • y.2 + y.1 • x.2),
    e := (1, 0), mul_e := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯, trace := LinearMap.fst ℝ ℝ (Fin m → ℝ),
    trace_e := ⋯, norm := fun (x : ℝ × (Fin m → ℝ)) => x.1 ^ 2 - ∑ i : Fin m, ε i * x.2 i * x.2 i, square := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.diagLaw

/--
info: 'Obelisk.Substrate.diagLaw_mul_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_mul_fst

/--
info: Obelisk.Substrate.diagLaw_mul_fst (m : ℕ) (ε : Fin m → ℝ) (x y : ℝ × (Fin m → ℝ)) :
  ((Obelisk.Substrate.diagLaw m ε).mul x y).1 = x.1 * y.1 + ∑ i : Fin m, ε i * x.2 i * y.2 i
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_mul_fst

/--
info: 'Obelisk.Substrate.diagLaw_mul_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_mul_snd

/--
info: Obelisk.Substrate.diagLaw_mul_snd (m : ℕ) (ε : Fin m → ℝ) (x y : ℝ × (Fin m → ℝ)) :
  ((Obelisk.Substrate.diagLaw m ε).mul x y).2 = x.1 • y.2 + y.1 • x.2
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_mul_snd

/--
info: 'Obelisk.Substrate.diagLaw_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_e

/--
info: Obelisk.Substrate.diagLaw_e (m : ℕ) (ε : Fin m → ℝ) : (Obelisk.Substrate.diagLaw m ε).e = (1, 0)
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_e

/--
info: 'Obelisk.Substrate.diagLaw_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_trace

/--
info: Obelisk.Substrate.diagLaw_trace (m : ℕ) (ε : Fin m → ℝ) (x : ℝ × (Fin m → ℝ)) :
  ((Obelisk.Substrate.diagLaw m ε).trace : ℝ × (Fin m → ℝ) → ℝ) x = x.1
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_trace

/--
info: 'Obelisk.Substrate.finrank_diagSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_diagSpace

/--
info: Obelisk.Substrate.finrank_diagSpace (m : ℕ) : Module.finrank ℝ (ℝ × (Fin m → ℝ)) = m + 1
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_diagSpace

/--
info: 'Obelisk.Substrate.finrank_traceKer_diagLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.finrank_traceKer_diagLaw

/--
info: Obelisk.Substrate.finrank_traceKer_diagLaw (m : ℕ) (ε : Fin m → ℝ) :
  Module.finrank ℝ ↥(Obelisk.Substrate.traceKer (Obelisk.Substrate.diagLaw m ε)) = m
-/
#guard_msgs in
#check Obelisk.Substrate.finrank_traceKer_diagLaw

/--
info: 'Obelisk.Substrate.diagLaw_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_formallyReal

/--
info: Obelisk.Substrate.diagLaw_formallyReal (m : ℕ) (ε : Fin m → ℝ) (hε : ∀ (i : Fin m), 0 < ε i) :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw m ε)
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_formallyReal

/--
info: 'Obelisk.Substrate.diagLaw_not_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_not_formallyReal

/--
info: Obelisk.Substrate.diagLaw_not_formallyReal (m : ℕ) (ε : Fin m → ℝ) (i : Fin m) (hε : ε i ≤ 0) :
  ¬Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw m ε)
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_not_formallyReal

/--
info: def Obelisk.Substrate.negKer : (m : ℕ) → (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] ℝ × (Fin m → ℝ) :=
fun (m : ℕ) => (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.negKer

/--
info: 'Obelisk.Substrate.negKer_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_apply

/--
info: Obelisk.Substrate.negKer_apply (m : ℕ) (x : ℝ × (Fin m → ℝ)) :
  (Obelisk.Substrate.negKer m : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ)) x = (x.1, -x.2)
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_apply

/--
info: 'Obelisk.Substrate.negKer_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_isAut

/--
info: Obelisk.Substrate.negKer_isAut (m : ℕ) (ε : Fin m → ℝ) :
  Obelisk.Substrate.IsAut (Obelisk.Substrate.diagLaw m ε) (Obelisk.Substrate.negKer m)
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_isAut

/--
info: 'Obelisk.Substrate.negKer_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_det

/--
info: Obelisk.Substrate.negKer_det (m : ℕ) :
  (LinearMap.det : (ℝ × (Fin m → ℝ) →ₗ[ℝ] ℝ × (Fin m → ℝ)) → ℝ)
      (↑(Obelisk.Substrate.negKer m) : ℝ × (Fin m → ℝ) →ₗ[ℝ] ℝ × (Fin m → ℝ)) =
    (-1) ^ m
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_det

/--
info: 'Obelisk.Substrate.negKer_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_ne_one

/--
info: Obelisk.Substrate.negKer_ne_one (m : ℕ) (hm : 1 ≤ m) : Obelisk.Substrate.negKer m ≠ 1
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_ne_one

/--
info: def Obelisk.Substrate.kerEquiv : (ε : Fin 2 → ℝ) →
  ↥(Obelisk.Substrate.traceKer (Obelisk.Substrate.diagLaw 2 ε)) ≃ₗ[ℝ] Fin 2 → ℝ :=
fun (ε : Fin 2 → ℝ) =>
  { toFun := fun (u : ↥(Obelisk.Substrate.traceKer (Obelisk.Substrate.diagLaw 2 ε))) => (↑u : ℝ × (Fin 2 → ℝ)).2,
    map_add' := ⋯, map_smul' := ⋯, invFun := fun (v : Fin 2 → ℝ) => ⟨(0, v), ⋯⟩, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.kerEquiv

/--
info: 'Obelisk.Substrate.aut_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_fst

/--
info: Obelisk.Substrate.aut_fst (ε : Fin 2 → ℝ) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAut (Obelisk.Substrate.diagLaw 2 ε) f) (y : ℝ × (Fin 2 → ℝ)) :
  ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) y).1 = y.1
-/
#guard_msgs in
#check Obelisk.Substrate.aut_fst

/--
info: 'Obelisk.Substrate.aut_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_gram

/--
info: Obelisk.Substrate.aut_gram (ε : Fin 2 → ℝ) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAut (Obelisk.Substrate.diagLaw 2 ε) f) (i j : Fin 2) :
  ε 0 * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single i 1)).2 0 *
        ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single j 1)).2 0 +
      ε 1 * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single i 1)).2 1 *
        ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single j 1)).2 1 =
    if i = j then ε i else 0
-/
#guard_msgs in
#check Obelisk.Substrate.aut_gram

/--
info: 'Obelisk.Substrate.aut_apply_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.aut_apply_snd

/--
info: Obelisk.Substrate.aut_apply_snd (ε : Fin 2 → ℝ) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAut (Obelisk.Substrate.diagLaw 2 ε) f) (y : ℝ × (Fin 2 → ℝ)) (i : Fin 2) :
  ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) y).2 i =
    y.2 0 * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 i +
      y.2 1 * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 i
-/
#guard_msgs in
#check Obelisk.Substrate.aut_apply_snd

/--
info: 'Obelisk.Substrate.autOne_coord_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.autOne_coord_det

/--
info: Obelisk.Substrate.autOne_coord_det (ε : Fin 2 → ℝ) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) f) :
  ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 0 *
        ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 1 -
      ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 0 *
        ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 1 =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.autOne_coord_det

/--
info: 'Obelisk.Substrate.autOne_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.autOne_coords

/--
info: Obelisk.Substrate.autOne_coords (ε : Fin 2 → ℝ) (hε : ε 0 ≠ 0) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) f) :
  ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 1 =
      ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 0 ∧
    ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 1 1)).2 0 =
      -(ε 1 / ε 0) * ((f : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ)) (0, Pi.single 0 1)).2 1
-/
#guard_msgs in
#check Obelisk.Substrate.autOne_coords

/--
info: 'Obelisk.Substrate.diagLaw_two_autOne_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.diagLaw_two_autOne_comm

/--
info: Obelisk.Substrate.diagLaw_two_autOne_comm (ε : Fin 2 → ℝ) (hε : ε 0 ≠ 0) {f g : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
  (hf : Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) f)
  (hg : Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) g) : f * g = g * f
-/
#guard_msgs in
#check Obelisk.Substrate.diagLaw_two_autOne_comm

/--
info: 'Obelisk.Substrate.negKer_isAutOne_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.negKer_isAutOne_two

/--
info: Obelisk.Substrate.negKer_isAutOne_two (ε : Fin 2 → ℝ) :
  Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ε) (Obelisk.Substrate.negKer 2)
-/
#guard_msgs in
#check Obelisk.Substrate.negKer_isAutOne_two

/--
info: 'Obelisk.Substrate.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.hypotheses_hold_together

/--
info: Obelisk.Substrate.hypotheses_hold_together :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw 2 fun (x : Fin 2) => 1) ∧
    (∃ (f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)),
        Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 fun (x : Fin 2) => 1) f ∧ f ≠ 1) ∧
      (∀ (f g : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)),
          Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 fun (x : Fin 2) => 1) f →
            Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 fun (x : Fin 2) => 1) g → f * g = g * f) ∧
        Module.finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3
-/
#guard_msgs in
#check Obelisk.Substrate.hypotheses_hold_together

/--
info: 'Obelisk.Substrate.nontrivial_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.nontrivial_needed

/--
info: Obelisk.Substrate.nontrivial_needed :
  Obelisk.Substrate.FormallyReal Obelisk.Substrate.pairLaw ∧
    (∀ (f : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ), Obelisk.Substrate.IsAutOne Obelisk.Substrate.pairLaw f → f = 1) ∧
      (∀ (f g : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ),
          Obelisk.Substrate.IsAutOne Obelisk.Substrate.pairLaw f →
            Obelisk.Substrate.IsAutOne Obelisk.Substrate.pairLaw g → f * g = g * f) ∧
        Module.finrank ℝ (ℝ × ℝ) = 2
-/
#guard_msgs in
#check Obelisk.Substrate.nontrivial_needed

/--
info: 'Obelisk.Substrate.abelian_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.abelian_needed

/--
info: Obelisk.Substrate.abelian_needed :
  Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw 3 fun (x : Fin 3) => 1) ∧
    (∃ (f : (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 3 → ℝ)),
        Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 3 fun (x : Fin 3) => 1) f ∧ f ≠ 1) ∧
      (∃ (f : (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 3 → ℝ)) (g : (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 3 → ℝ)),
          Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 3 fun (x : Fin 3) => 1) f ∧
            Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 3 fun (x : Fin 3) => 1) g ∧ f * g ≠ g * f) ∧
        Module.finrank ℝ (ℝ × (Fin 3 → ℝ)) = 4
-/
#guard_msgs in
#check Obelisk.Substrate.abelian_needed

/--
info: 'Obelisk.Substrate.formallyReal_not_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.formallyReal_not_forced

/--
info: Obelisk.Substrate.formallyReal_not_forced :
  ¬Obelisk.Substrate.FormallyReal (Obelisk.Substrate.diagLaw 2 ![1, -1]) ∧
    (∃ (f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)),
        Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ![1, -1]) f ∧ f ≠ 1) ∧
      (∀ (f g : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)),
          Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ![1, -1]) f →
            Obelisk.Substrate.IsAutOne (Obelisk.Substrate.diagLaw 2 ![1, -1]) g → f * g = g * f) ∧
        Module.finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3
-/
#guard_msgs in
#check Obelisk.Substrate.formallyReal_not_forced
