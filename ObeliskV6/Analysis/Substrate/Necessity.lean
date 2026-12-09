import ObeliskV6.Analysis.Substrate.AutDimension
import ObeliskV6.Analysis.Substrate.SpinFactor

/-!
# Which hypotheses of the dimension theorem are needed

`AutDimension.lean` proves: a finite-dimensional `QuadraticLaw` that is `FormallyReal` and whose
special automorphism group `Aut₁` is nontrivial and abelian has dimension 3
(`finrank_eq_three_of_autOne_nontrivial_abelian`). This file adds no structure. It builds one
family of examples, `diagLaw m ε` (the law on `ℝ × ℝ^m` with coefficient form `∑ ε i u i v i`),
and reads the theorem's hypotheses on it.

Results
- `hypotheses_hold_together`: on `diagLaw 2 (1, 1)` all three hypotheses hold, and the
  dimension is 3. The theorem is not vacuous.
- `nontrivial_needed`: on `pairLaw` formal reality and commutativity hold, `Aut₁` is trivial,
  and the dimension is 2.
- `abelian_needed`: on `diagLaw 3 (1, 1, 1)` formal reality and nontriviality hold, two special
  automorphisms do not commute, and the dimension is 4.
- `formallyReal_not_forced`: on the split law `diagLaw 2 (1, −1)` `Aut₁` is nontrivial and
  abelian and the dimension is 3, and the law is not formally real.
- `diagLaw_two_autOne_comm`: for `m = 2` and `ε 0 ≠ 0`, any two special automorphisms commute,
  whatever the sign of `ε 1` (positive, split, or rank one).

What this does and does not show about `FormallyReal`. It shows that formal reality does not
follow from the other two hypotheses, and that in dimension 3 the conclusion holds without it
on these examples. It does not show that `FormallyReal` can be removed from the theorem: that
needs every law with a trace kernel of dimension at least 3, degenerate forms included, to have
non-commuting special automorphisms, and that is not proved here. No example in this file has
`Aut₁` nontrivial and abelian in a dimension other than 3.

Not in Lean: that the square law itself is needed (`IsAut` is defined only for a
`QuadraticLaw`), and the zero form on the plane (where `Aut₁` contains `SL(2)`).
-/

namespace Obelisk.Substrate

open Module

noncomputable section

/-- The quadratic law on `ℝ × ℝ^m` with coefficient form `b(u, v) = ∑ ε i * u i * v i`:
`(a, u)(a', v) = (a a' + b(u, v), a v + a' u)`. Any signs and zeros are allowed in `ε`. -/
def diagLaw (m : ℕ) (ε : Fin m → ℝ) : QuadraticLaw (ℝ × (Fin m → ℝ)) where
  mul x y := (x.1 * y.1 + ∑ i, ε i * x.2 i * y.2 i, x.1 • y.2 + y.1 • x.2)
  e := (1, 0)
  mul_e x := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  mul_comm x y := by
    refine Prod.ext ?_ ?_
    · change x.1 * y.1 + ∑ i, ε i * x.2 i * y.2 i = y.1 * x.1 + ∑ i, ε i * y.2 i * x.2 i
      rw [mul_comm x.1 y.1]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    · change x.1 • y.2 + y.1 • x.2 = y.1 • x.2 + x.1 • y.2
      exact add_comm _ _
  mul_add x y z := by
    refine Prod.ext ?_ ?_
    · change (x.1 + y.1) * z.1 + ∑ i, ε i * (x.2 i + y.2 i) * z.2 i =
        (x.1 * z.1 + ∑ i, ε i * x.2 i * z.2 i) + (y.1 * z.1 + ∑ i, ε i * y.2 i * z.2 i)
      have hs : ∑ i, ε i * (x.2 i + y.2 i) * z.2 i =
          ∑ i, ε i * x.2 i * z.2 i + ∑ i, ε i * y.2 i * z.2 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hs]
      ring
    · change (x.1 + y.1) • z.2 + z.1 • (x.2 + y.2) =
        (x.1 • z.2 + z.1 • x.2) + (y.1 • z.2 + z.1 • y.2)
      module
  mul_smul c x y := by
    refine Prod.ext ?_ ?_
    · change (c * x.1) * y.1 + ∑ i, ε i * (c * x.2 i) * y.2 i =
        c * (x.1 * y.1 + ∑ i, ε i * x.2 i * y.2 i)
      have hs : ∑ i, ε i * (c * x.2 i) * y.2 i = c * ∑ i, ε i * x.2 i * y.2 i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hs]
      ring
    · change (c * x.1) • y.2 + y.1 • (c • x.2) = c • (x.1 • y.2 + y.1 • x.2)
      module
  trace := LinearMap.fst ℝ ℝ (Fin m → ℝ)
  trace_e := rfl
  norm x := x.1 ^ 2 - ∑ i, ε i * x.2 i * x.2 i
  square x := by
    rw [two_nsmul]
    refine Prod.ext ?_ ?_
    · change x.1 * x.1 + ∑ i, ε i * x.2 i * x.2 i =
        (x.1 * x.1 + x.1 * x.1) - (x.1 ^ 2 - ∑ i, ε i * x.2 i * x.2 i) * 1
      ring
    · change x.1 • x.2 + x.1 • x.2 =
        (x.1 • x.2 + x.1 • x.2) - (x.1 ^ 2 - ∑ i, ε i * x.2 i * x.2 i) • (0 : Fin m → ℝ)
      simp

@[simp] lemma diagLaw_mul_fst (m : ℕ) (ε : Fin m → ℝ) (x y : ℝ × (Fin m → ℝ)) :
    ((diagLaw m ε).mul x y).1 = x.1 * y.1 + ∑ i, ε i * x.2 i * y.2 i := rfl

@[simp] lemma diagLaw_mul_snd (m : ℕ) (ε : Fin m → ℝ) (x y : ℝ × (Fin m → ℝ)) :
    ((diagLaw m ε).mul x y).2 = x.1 • y.2 + y.1 • x.2 := rfl

@[simp] lemma diagLaw_e (m : ℕ) (ε : Fin m → ℝ) : (diagLaw m ε).e = (1, 0) := rfl

@[simp] lemma diagLaw_trace (m : ℕ) (ε : Fin m → ℝ) (x : ℝ × (Fin m → ℝ)) :
    (diagLaw m ε).trace x = x.1 := rfl

lemma finrank_diagSpace (m : ℕ) : finrank ℝ (ℝ × (Fin m → ℝ)) = m + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]

lemma finrank_traceKer_diagLaw (m : ℕ) (ε : Fin m → ℝ) :
    finrank ℝ (traceKer (diagLaw m ε)) = m := by
  have h := finrank_eq_traceKer_add_one (diagLaw m ε)
  rw [finrank_diagSpace] at h
  omega

/-- A positive diagonal form gives a formally real law. -/
lemma diagLaw_formallyReal (m : ℕ) (ε : Fin m → ℝ) (hε : ∀ i, 0 < ε i) :
    FormallyReal (diagLaw m ε) := by
  intro ι s a hs j hj
  have h1 : ∑ k ∈ s, ((a k).1 * (a k).1 + ∑ i, ε i * (a k).2 i * (a k).2 i) = 0 := by
    have h := congrArg Prod.fst hs
    simpa [Prod.fst_sum] using h
  have hnn : ∀ k ∈ s, 0 ≤ (a k).1 * (a k).1 + ∑ i, ε i * (a k).2 i * (a k).2 i := by
    intro k _
    have hsum : 0 ≤ ∑ i, ε i * (a k).2 i * (a k).2 i :=
      Finset.sum_nonneg (fun i _ => by
        have := mul_nonneg (hε i).le (mul_self_nonneg ((a k).2 i))
        nlinarith [this])
    nlinarith [mul_self_nonneg (a k).1]
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1 j hj
  have hterm : ∀ i, 0 ≤ ε i * (a j).2 i * (a j).2 i := by
    intro i
    have := mul_nonneg (hε i).le (mul_self_nonneg ((a j).2 i))
    nlinarith [this]
  have hsum0 : 0 ≤ ∑ i, ε i * (a j).2 i * (a j).2 i := Finset.sum_nonneg (fun i _ => hterm i)
  have hfst : (a j).1 = 0 := by nlinarith [mul_self_nonneg (a j).1]
  have hsum : ∑ i, ε i * (a j).2 i * (a j).2 i = 0 := by nlinarith [mul_self_nonneg (a j).1]
  have hsnd : ∀ i, (a j).2 i = 0 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).mp hsum i (Finset.mem_univ i)
    have hpos := hε i
    have hsq : (a j).2 i * (a j).2 i = 0 := by
      have : ε i * ((a j).2 i * (a j).2 i) = 0 := by rw [← mul_assoc]; exact hi
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hpos.ne'
      · exact h
    exact mul_self_eq_zero.mp hsq
  exact Prod.ext hfst (funext hsnd)

/-- A diagonal entry that is not positive makes the law not formally real. -/
lemma diagLaw_not_formallyReal (m : ℕ) (ε : Fin m → ℝ) (i : Fin m) (hε : ε i ≤ 0) :
    ¬ FormallyReal (diagLaw m ε) := by
  intro hfr
  have hc : Real.sqrt (-ε i) * Real.sqrt (-ε i) = -ε i :=
    Real.mul_self_sqrt (by linarith)
  have hsum : (diagLaw m ε).mul ((Real.sqrt (-ε i), 0) : ℝ × (Fin m → ℝ)) (Real.sqrt (-ε i), 0) +
      (diagLaw m ε).mul ((0, Pi.single i 1) : ℝ × (Fin m → ℝ)) (0, Pi.single i 1) = 0 := by
    refine Prod.ext ?_ ?_
    · simp [Pi.single_apply, hc]
    · simp
  have h := FormallyReal.eq_zero_of_two_squares (diagLaw m ε) hfr _ _ hsum
  have h2 := congrFun (congrArg Prod.snd h.2) i
  simp at h2

/-! ### An automorphism that exists for every diagonal form -/

/-- `(a, u) ↦ (a, −u)`. -/
def negKer (m : ℕ) : (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] ℝ × (Fin m → ℝ) :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)

@[simp] lemma negKer_apply (m : ℕ) (x : ℝ × (Fin m → ℝ)) : negKer m x = (x.1, -x.2) := rfl

lemma negKer_isAut (m : ℕ) (ε : Fin m → ℝ) : IsAut (diagLaw m ε) (negKer m) := by
  refine ⟨fun x y => ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · simp
    · simp only [negKer_apply, diagLaw_mul_snd]
      module
  · simp

lemma negKer_det (m : ℕ) :
    LinearMap.det (negKer m : (ℝ × (Fin m → ℝ)) →ₗ[ℝ] ℝ × (Fin m → ℝ)) = (-1) ^ m := by
  have href : ((LinearEquiv.refl ℝ ℝ : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = LinearMap.id := by
    ext
    rfl
  have hneg : ((LinearEquiv.neg ℝ : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
      (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = (-1 : ℝ) • LinearMap.id := by
    ext v i
    simp
  rw [negKer, LinearEquiv.coe_prodCongr, href, hneg, LinearMap.det_prodMap, LinearMap.det_id,
    one_mul, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]

lemma negKer_ne_one (m : ℕ) (hm : 1 ≤ m) : negKer m ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] ℝ × (Fin m → ℝ) =>
    (f (0, Pi.single ⟨0, hm⟩ 1)).2 ⟨0, hm⟩) h
  simp at h1
  linarith

/-! ### The plane: a two-dimensional trace kernel -/

section Plane
variable (ε : Fin 2 → ℝ)

/-- The trace kernel of `diagLaw 2 ε`, as `ℝ²`. -/
def kerEquiv : traceKer (diagLaw 2 ε) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u := (u : ℝ × (Fin 2 → ℝ)).2
  invFun v := ⟨(0, v), LinearMap.mem_ker.mpr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    apply Subtype.ext
    have h : (u : ℝ × (Fin 2 → ℝ)).1 = 0 := LinearMap.mem_ker.mp u.property
    exact Prod.ext h.symm rfl
  right_inv _ := rfl

lemma aut_fst {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)} (hf : IsAut (diagLaw 2 ε) f)
    (y : ℝ × (Fin 2 → ℝ)) : (f y).1 = y.1 :=
  aut_trace_eq (diagLaw 2 ε) hf y

/-- An automorphism preserves the diagonal form on the two coordinate vectors. -/
lemma aut_gram {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)} (hf : IsAut (diagLaw 2 ε) f)
    (i j : Fin 2) :
    ε 0 * (f (0, Pi.single i 1)).2 0 * (f (0, Pi.single j 1)).2 0 +
      ε 1 * (f (0, Pi.single i 1)).2 1 * (f (0, Pi.single j 1)).2 1 =
        if i = j then ε i else 0 := by
  have h := congrArg Prod.fst (hf.1 (0, Pi.single i 1) (0, Pi.single j 1))
  have hmul : (diagLaw 2 ε).mul ((0, Pi.single i 1) : ℝ × (Fin 2 → ℝ)) (0, Pi.single j 1) =
      (if i = j then ε i else 0) • (diagLaw 2 ε).e := by
    refine Prod.ext ?_ ?_
    · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
    · split_ifs <;> simp
  rw [hmul, map_smul, hf.2] at h
  simp only [diagLaw_e, Prod.smul_fst, smul_eq_mul, mul_one, diagLaw_mul_fst, aut_fst ε hf,
    mul_zero, zero_add, Fin.sum_univ_two] at h
  exact h.symm

/-- An automorphism in coordinates. -/
lemma aut_apply_snd {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)} (hf : IsAut (diagLaw 2 ε) f)
    (y : ℝ × (Fin 2 → ℝ)) (i : Fin 2) :
    (f y).2 i = y.2 0 * (f (0, Pi.single 0 1)).2 i + y.2 1 * (f (0, Pi.single 1 1)).2 i := by
  have hy : y = y.1 • (diagLaw 2 ε).e + y.2 0 • ((0, Pi.single 0 1) : ℝ × (Fin 2 → ℝ)) +
      y.2 1 • ((0, Pi.single 1 1) : ℝ × (Fin 2 → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp
    · funext k
      fin_cases k <;> simp
  have hfy : f y = y.1 • (diagLaw 2 ε).e + y.2 0 • f (0, Pi.single 0 1) +
      y.2 1 • f (0, Pi.single 1 1) := by
    conv_lhs => rw [hy]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hf.2]
  rw [hfy]
  simp

/-- The determinant of a special automorphism, in coordinates. -/
lemma autOne_coord_det {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
    (hf : IsAutOne (diagLaw 2 ε) f) :
    (f (0, Pi.single 0 1)).2 0 * (f (0, Pi.single 1 1)).2 1 -
      (f (0, Pi.single 1 1)).2 0 * (f (0, Pi.single 0 1)).2 1 = 1 := by
  have hdet : LinearMap.det (restrictKer (diagLaw 2 ε) hf.1 :
      traceKer (diagLaw 2 ε) →ₗ[ℝ] traceKer (diagLaw 2 ε)) = 1 :=
    (restrict_det (diagLaw 2 ε) hf.1).trans hf.2
  have hconj := LinearMap.det_conj
    (restrictKer (diagLaw 2 ε) hf.1 : traceKer (diagLaw 2 ε) →ₗ[ℝ] traceKer (diagLaw 2 ε))
    (kerEquiv ε)
  rw [hdet, ← LinearMap.det_toMatrix', Matrix.det_fin_two] at hconj
  simpa [LinearMap.toMatrix'_apply, kerEquiv, restrictKer_coe] using hconj

/-- With `ε 0 ≠ 0`, a special automorphism is `a + c K` on the plane, `K` fixed. -/
lemma autOne_coords (hε : ε 0 ≠ 0) {f : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
    (hf : IsAutOne (diagLaw 2 ε) f) :
    (f (0, Pi.single 1 1)).2 1 = (f (0, Pi.single 0 1)).2 0 ∧
      (f (0, Pi.single 1 1)).2 0 = -(ε 1 / ε 0) * (f (0, Pi.single 0 1)).2 1 := by
  have h1 := aut_gram ε hf.1 0 0
  have h2 := aut_gram ε hf.1 1 1
  have h3 := aut_gram ε hf.1 0 1
  have h4 := autOne_coord_det ε hf
  simp only [ite_true, Fin.isValue, zero_ne_one, ite_false] at h1 h2 h3
  set a := (f (0, Pi.single 0 1)).2 0
  set c := (f (0, Pi.single 0 1)).2 1
  set b := (f (0, Pi.single 1 1)).2 0
  set d := (f (0, Pi.single 1 1)).2 1
  have hda : ε 0 * (a - d) = 0 := by
    linear_combination (-(ε 0 * a)) * h4 + d * h1 - c * h3
  have hbc : ε 0 * b + ε 1 * c = 0 := by
    linear_combination (-(ε 0 * b)) * h4 - c * h2 + d * h3
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp hda with h | h
    · exact absurd h hε
    · linarith
  · field_simp
    linarith

/-- **In the plane the special automorphisms commute**, for every diagonal form with
`ε 0 ≠ 0`: positive, split, or of rank one. -/
theorem diagLaw_two_autOne_comm (hε : ε 0 ≠ 0)
    {f g : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ)}
    (hf : IsAutOne (diagLaw 2 ε) f) (hg : IsAutOne (diagLaw 2 ε) g) : f * g = g * f := by
  obtain ⟨hfd, hfb⟩ := autOne_coords ε hε hf
  obtain ⟨hgd, hgb⟩ := autOne_coords ε hε hg
  apply LinearEquiv.ext
  intro x
  simp only [mul_apply_eq_comp]
  refine Prod.ext ?_ ?_
  · rw [aut_fst ε hf.1, aut_fst ε hg.1, aut_fst ε hg.1, aut_fst ε hf.1]
  · funext i
    rw [aut_apply_snd ε hf.1 (g x) i, aut_apply_snd ε hg.1 (f x) i,
      aut_apply_snd ε hg.1 x 0, aut_apply_snd ε hg.1 x 1,
      aut_apply_snd ε hf.1 x 0, aut_apply_snd ε hf.1 x 1]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hfb, hgb, hfd, hgd]
      ring
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hfb, hgb, hfd, hgd]
      ring

lemma negKer_isAutOne_two : IsAutOne (diagLaw 2 ε) (negKer 2) :=
  ⟨negKer_isAut 2 ε, by rw [negKer_det]; norm_num⟩

end Plane

/-! ### The statements -/

/-- **The three hypotheses hold together.** The three-dimensional spin factor `diagLaw 2 1` is
formally real, has a special automorphism other than the identity, all its special
automorphisms commute, and its dimension is 3. So
`finrank_eq_three_of_autOne_nontrivial_abelian` is not a statement about nothing. -/
theorem hypotheses_hold_together :
    FormallyReal (diagLaw 2 fun _ => 1) ∧
    (∃ f, IsAutOne (diagLaw 2 fun _ => 1) f ∧ f ≠ 1) ∧
    (∀ f g, IsAutOne (diagLaw 2 fun _ => 1) f → IsAutOne (diagLaw 2 fun _ => 1) g →
      f * g = g * f) ∧
    finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3 :=
  ⟨diagLaw_formallyReal 2 _ (fun _ => one_pos),
    ⟨negKer 2, negKer_isAutOne_two _, negKer_ne_one 2 (by norm_num)⟩,
    fun _ _ hf hg => diagLaw_two_autOne_comm _ one_ne_zero hf hg, finrank_diagSpace 2⟩

/-- **"Nontrivial" is needed.** `pairLaw` is formally real and its special automorphisms
commute, because the identity is the only one; its dimension is 2, not 3. -/
theorem nontrivial_needed :
    FormallyReal pairLaw ∧ (∀ f, IsAutOne pairLaw f → f = 1) ∧
    (∀ f g, IsAutOne pairLaw f → IsAutOne pairLaw g → f * g = g * f) ∧
    finrank ℝ (ℝ × ℝ) = 2 := by
  have hdim : finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hker : finrank ℝ (traceKer pairLaw) = 1 := by
    have h := finrank_eq_traceKer_add_one pairLaw
    rw [hdim] at h
    omega
  have htriv : ∀ f, IsAutOne pairLaw f → f = 1 :=
    fun f hf => autOne_eq_refl_of_finrank_eq_one pairLaw hker hf
  exact ⟨pairLaw_formallyReal, htriv, fun f g hf hg => by rw [htriv f hf, htriv g hg], hdim⟩

/-- **"Abelian" is needed.** The four-dimensional spin factor `diagLaw 3 1` is formally real
and has special automorphisms other than the identity, two of which do not commute; its
dimension is 4, not 3. -/
theorem abelian_needed :
    FormallyReal (diagLaw 3 fun _ => 1) ∧
    (∃ f, IsAutOne (diagLaw 3 fun _ => 1) f ∧ f ≠ 1) ∧
    (∃ f g, IsAutOne (diagLaw 3 fun _ => 1) f ∧ IsAutOne (diagLaw 3 fun _ => 1) g ∧
      f * g ≠ g * f) ∧
    finrank ℝ (ℝ × (Fin 3 → ℝ)) = 4 := by
  have hfr : FormallyReal (diagLaw 3 fun _ => (1 : ℝ)) :=
    diagLaw_formallyReal 3 _ (fun _ => one_pos)
  obtain ⟨f, g, hf, hg, hne⟩ := exists_noncommuting_autOne (diagLaw 3 fun _ => 1) hfr
    (by rw [finrank_traceKer_diagLaw])
  refine ⟨hfr, ⟨f, hf, ?_⟩, ⟨f, g, hf, hg, hne⟩, finrank_diagSpace 3⟩
  intro h1
  apply hne
  rw [h1, one_mul, mul_one]

/-- **Formal reality is not forced by the other two hypotheses, and here the dimension does not
need it.** The split law `diagLaw 2 (1, −1)` is not formally real, yet it has a special
automorphism other than the identity, all its special automorphisms commute, and its dimension
is 3. -/
theorem formallyReal_not_forced :
    ¬ FormallyReal (diagLaw 2 ![1, -1]) ∧
    (∃ f, IsAutOne (diagLaw 2 ![1, -1]) f ∧ f ≠ 1) ∧
    (∀ f g, IsAutOne (diagLaw 2 ![1, -1]) f → IsAutOne (diagLaw 2 ![1, -1]) g →
      f * g = g * f) ∧
    finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3 :=
  ⟨diagLaw_not_formallyReal 2 _ 1 (by simp),
    ⟨negKer 2, negKer_isAutOne_two _, negKer_ne_one 2 (by norm_num)⟩,
    fun _ _ hf hg => diagLaw_two_autOne_comm _ (by simp) hf hg, finrank_diagSpace 2⟩

end

end Obelisk.Substrate
