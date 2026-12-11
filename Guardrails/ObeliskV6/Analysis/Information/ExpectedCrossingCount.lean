import ObeliskV6.Analysis.Information.ExpectedCrossingCount

/-! # Guard entries for `ObeliskV6.Analysis.Information.ExpectedCrossingCount`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.ExpectedCrossingCount — `ObeliskV6/Analysis/Information/ExpectedCrossingCount.lean` -/

/--
info: def ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits : (n : ℕ) →
  Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n) → Finset (Fin n) → ℝ :=
fun (n : ℕ) (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) (A : Finset (Fin n)) =>
  (↑A.card : ℝ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits_compl_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits_compl_eq

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits_compl_eq (n : ℕ)
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n))
  (hiso :
    ∀ v ∈ L,
      ∀ w ∈ L,
        ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                  ObeliskV6.Analysis.Information.AreaLawN.V n →
                    ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
                v :
              ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
            w =
          0)
  (hdim : Module.finrank (ZMod 2) ↥L = n) (A : Finset (Fin n)) :
  ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A =
    ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L Aᶜ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits_compl_eq

/--
info: def ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits : (n : ℕ) →
  Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n) → (ℝ → Finset (Fin n) → ℝ) → ℝ → ℝ :=
fun (n : ℕ) (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) (μ : ℝ → Finset (Fin n) → ℝ)
    (lam : ℝ) =>
  ∑ A : Finset (Fin n), μ lam A * ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits

/--
info: def ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedEntropyNats : (n : ℕ) →
  Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n) → (ℝ → Finset (Fin n) → ℝ) → ℝ → ℝ :=
fun (n : ℕ) (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) (μ : ℝ → Finset (Fin n) → ℝ)
    (lam : ℝ) =>
  Real.log 2 * ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits n L μ lam
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedEntropyNats

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.hasDerivAt_expectedBits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.hasDerivAt_expectedBits

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.hasDerivAt_expectedBits (n : ℕ)
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) (μ μ' : ℝ → Finset (Fin n) → ℝ) (lam₀ : ℝ)
  (hμ : ∀ (A : Finset (Fin n)), HasDerivAt (fun (lam : ℝ) => μ lam A) (μ' lam₀ A) lam₀) :
  HasDerivAt (ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits n L μ)
    (∑ A : Finset (Fin n), μ' lam₀ A * ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A) lam₀
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.hasDerivAt_expectedBits

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits_le_of_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits_le_of_prob

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits_le_of_prob (n : ℕ)
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) (w : Finset (Fin n) → ℝ) (M : ℝ)
  (hw0 : ∀ (A : Finset (Fin n)), 0 ≤ w A) (hw1 : ∑ A : Finset (Fin n), w A = 1)
  (hM : ∀ (A : Finset (Fin n)), ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A ≤ M) :
  ∑ A : Finset (Fin n), w A * ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A ≤ M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits_le_of_prob

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.deriv_eq_zero_at_max_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.deriv_eq_zero_at_max_cut

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.deriv_eq_zero_at_max_cut (n : ℕ)
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) (μ : ℝ → Finset (Fin n) → ℝ) (M d : ℝ)
  (hprob : ∀ᶠ (lam : ℝ) in nhds 0, (∀ (A : Finset (Fin n)), 0 ≤ μ lam A) ∧ ∑ A : Finset (Fin n), μ lam A = 1)
  (hM : ∀ (A : Finset (Fin n)), ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A ≤ M)
  (hsat : ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits n L μ 0 = M)
  (hderiv : HasDerivAt (ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits n L μ) d 0) : d = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.deriv_eq_zero_at_max_cut

/--
info: def ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture : {n : ℕ} →
  Finset (Fin n) → Finset (Fin n) → ℝ → ℝ → ℝ → Finset (Fin n) → ℝ :=
fun {n : ℕ} (A₁ A₀ : Finset (Fin n)) (p₀ v lam : ℝ) (A : Finset (Fin n)) =>
  if A = A₁ then p₀ + v * lam else if A = A₀ then 1 - (p₀ + v * lam) else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture_prob_near_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture_prob_near_zero

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture_prob_near_zero {n : ℕ} {A₁ A₀ : Finset (Fin n)}
  (hne : A₁ ≠ A₀) {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (v : ℝ) :
  ∀ᶠ (lam : ℝ) in nhds 0,
    (∀ (A : Finset (Fin n)), 0 ≤ ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture A₁ A₀ p₀ v lam A) ∧
      ∑ A : Finset (Fin n), ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture A₁ A₀ p₀ v lam A = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture_prob_near_zero

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.hasDerivAt_interior_cut_mixture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.hasDerivAt_interior_cut_mixture

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.hasDerivAt_interior_cut_mixture {n : ℕ}
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) {A₁ A₀ : Finset (Fin n)} (hne : A₁ ≠ A₀)
  {p₀ v : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hv : v ≠ 0)
  (hbits :
    ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A₁ ≠
      ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A₀) :
  (∀ᶠ (lam : ℝ) in nhds 0,
      (∀ (A : Finset (Fin n)),
          0 ≤ ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture A₁ A₀ p₀ v lam A) ∧
        ∑ A : Finset (Fin n), ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture A₁ A₀ p₀ v lam A = 1) ∧
    HasDerivAt
        (ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits n L
          (ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture A₁ A₀ p₀ v))
        (v *
          (ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A₁ -
            ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A₀))
        0 ∧
      v *
          (ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A₁ -
            ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits n L A₀) ≠
        0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.hasDerivAt_interior_cut_mixture

/--
info: def ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL : Submodule (ZMod 2)
  (ObeliskV6.Analysis.Information.AreaLawN.V 2) :=
{ carrier := {v : ObeliskV6.Analysis.Information.AreaLawN.V 2 | v 0 = v 1},
  add_mem' := @ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL._proof_2,
  zero_mem' := ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL._proof_3,
  smul_mem' := ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL._proof_4 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_is_lagrangian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_is_lagrangian

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_is_lagrangian :
  (∀ v ∈ ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL,
      ∀ w ∈ ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL,
        ((ObeliskV6.Analysis.Information.AreaLawN.omega 2 :
                  ObeliskV6.Analysis.Information.AreaLawN.V 2 →
                    ObeliskV6.Analysis.Information.AreaLawN.V 2 →ₗ[ZMod 2] ZMod 2)
                v :
              ObeliskV6.Analysis.Information.AreaLawN.V 2 → ZMod 2)
            w =
          0) ∧
    Module.finrank (ZMod 2) ↥ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_is_lagrangian

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_cutBits_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_cutBits_empty

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_cutBits_empty :
  ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits 2
      ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL ∅ =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_cutBits_empty

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_cutBits_singleton_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_cutBits_singleton_zero

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_cutBits_singleton_zero :
  ObeliskV6.Analysis.Information.ExpectedCrossingCount.cutBits 2
      ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL {0} =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL_cutBits_singleton_zero

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.bell_interior_mixture_deriv_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.bell_interior_mixture_deriv_ne_zero

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.bell_interior_mixture_deriv_ne_zero {p₀ v : ℝ} (hp0 : 0 < p₀)
  (hp1 : p₀ < 1) (hv : v ≠ 0) :
  (∀ᶠ (lam : ℝ) in nhds 0,
      (∀ (A : Finset (Fin 2)),
          0 ≤ ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture {0} ∅ p₀ v lam A) ∧
        ∑ A : Finset (Fin 2), ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture {0} ∅ p₀ v lam A = 1) ∧
    HasDerivAt
        (ObeliskV6.Analysis.Information.ExpectedCrossingCount.expectedBits 2
          ObeliskV6.Analysis.Information.ExpectedCrossingCount.bellL
          (ObeliskV6.Analysis.Information.ExpectedCrossingCount.twoCutMixture {0} ∅ p₀ v))
        v 0 ∧
      v ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.bell_interior_mixture_deriv_ne_zero

/--
info: 'ObeliskV6.Analysis.Information.ExpectedCrossingCount.entangled_stabiliser_beta_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ExpectedCrossingCount.entangled_stabiliser_beta_zero

/--
info: ObeliskV6.Analysis.Information.ExpectedCrossingCount.entangled_stabiliser_beta_zero :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds 0 = 0 ∧ 0 ≠ 2 * Real.pi
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ExpectedCrossingCount.entangled_stabiliser_beta_zero
