import ObeliskV6.Analysis.Substrate.CliffordRetentionHierarchy

/-!
# The k-root theorem for the retention hierarchy

Mathlib (`ObeliskV6.Analysis.Substrate`). CLASSICAL, continuing `CliffordRetentionHierarchy`
(`RetentionFeasible d k p`, `p_{d,k}` its largest `p`) on the sign-sum grid
`G_d = {−d, −d + 2, …, d}`, `t_w = d − 2w` (`lvl`).

**Proved.**
* `levelSum_recurrence`: the Krawtchouk recurrence `t L_{r+1} = (r + 2) L_{r+2} + (d − r) L_r`;
  `kraw_eval`, `kraw_natDegree`: `L_r = K_r(t)` with `deg K_r ≤ r`.
* `sum_poly_chi`: a polynomial of degree `< deg a` in the sign sum has zero `a`-th Walsh
  moment.
* `feasible_to_grid`: every feasible law symmetrizes (`symmLaw`) to a permutation-invariant law
  whose density is `2^{-d} F(t)` with `deg F ≤ k` (`invariant_poly`), with the same first moment;
  conversely a grid-nonnegative `F` of degree `≤ k` with total `2^d` is a feasible law
  (`polyLaw_feasible`).
* `pivot`, `to_vertex`: a grid-feasible density with fewer than `k` grid zeros moves, without
  lowering the first moment, to one with more; `vertex_eq`: a feasible density with `k` grid zeros
  `R` is `c · Π_{w ∈ R} (t − t_w)`.
* `retention_roots`: for every `1 ≤ k ≤ d`, `p_{d,k}` exists (`IsGreatest`) and is attained by
  the law with density `2^{-d} F(T)`, `F = c · Π_{w ∈ R} (t − t_w)` of degree `≤ k`, nonnegative on
  `G_d`, vanishing at the `k` distinct grid points `t_w`, `w ∈ R`.
-/

namespace Obelisk.Substrate.CliffordSign

open scoped BigOperators
open Polynomial

noncomputable section

/-! ## The Krawtchouk recurrence on the grid -/

/-- **The three-term recurrence** `t · L_{r+1} = (r + 2) L_{r+2} + (d − r) L_r`. -/
theorem levelSum_recurrence : ∀ {d : Nat} (r : Nat) (x : Mask d),
    signSum x * levelSum (r + 1) x = (r + 2) * levelSum (r + 2) x + ((d : ℝ) - r) * levelSum r x
  | 0, r, x => by
    have ht : signSum x = 0 := by simp [signSum]
    rw [ht]
    rcases r with _ | r <;> simp [levelSum_nil]
  | d + 1, r, x => by
    rw [← Fin.cons_self_tail x, levelSum_cons, levelSum_cons, levelSum_cons, signSum_cons]
    set y := Fin.tail x
    set σ := sign (x 0)
    have hσ : σ * σ = 1 := sign_mul_self _
    have ih1 := levelSum_recurrence r y
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rcases r with _ | r
    · simp only [↓reduceIte, add_zero, CharP.cast_eq_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [levelSum_zero] at ih1 ⊢
      rw [levelSum_one] at ih1 ⊢
      simp only [zero_add] at ih1
      push_cast
      linear_combination ih1 + hσ
    · have ih0 := levelSum_recurrence r y
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih1 ⊢
      push_cast at ih0 ih1 ⊢
      linear_combination ih1 + σ * ih0 + (levelSum (r + 1) y) * hσ

/-- The Krawtchouk polynomials of the `d`-bit grid. -/
def kraw (d : Nat) : Nat → ℝ[X]
  | 0 => 1
  | 1 => X
  | r + 2 => C ((r : ℝ) + 2)⁻¹ * (X * kraw d (r + 1) - C ((d : ℝ) - r) * kraw d r)

/-- **`L_r = K_r(t)`**: the level sums are polynomials of degree `≤ r` in the sign sum. -/
theorem kraw_eval {d : Nat} (x : Mask d) : ∀ r, (kraw d r).eval (signSum x) = levelSum r x
  | 0 => by simp [kraw, levelSum_zero]
  | 1 => by simp [kraw, levelSum_one]
  | r + 2 => by
    rw [kraw, eval_mul, eval_C, eval_sub, eval_mul, eval_X, eval_mul, eval_C, kraw_eval x (r + 1),
      kraw_eval x r, levelSum_recurrence]
    have : ((r : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

theorem kraw_natDegree (d : Nat) : ∀ r, (kraw d r).natDegree ≤ r
  | 0 => by simp [kraw]
  | 1 => by simp [kraw]
  | r + 2 => by
    rw [kraw]
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_mul_le).trans ?_
      have := kraw_natDegree d (r + 1)
      simp only [natDegree_X]
      omega
    · refine (natDegree_C_mul_le _ _).trans ?_
      have := kraw_natDegree d r
      omega

/-! ## Polynomials in the sign sum have Walsh degree at most their degree -/

theorem degree_le_xor_single {d : Nat} (a : Mask d) (i : Fin d) :
    degree a ≤ degree (xorMask a (singletonMask i)) + 1 := by
  rw [degree_eq_sum, degree_eq_sum]
  have h : ∀ j, (if a j = true then 1 else 0) ≤
      (if xorMask a (singletonMask i) j = true then 1 else 0) + (if j = i then 1 else 0) := by
    intro j
    unfold xorMask singletonMask
    by_cases hj : j = i <;> cases a j <;> simp [hj]
  calc (∑ j, if a j = true then 1 else 0)
      ≤ ∑ j, ((if xorMask a (singletonMask i) j = true then 1 else 0) + (if j = i then 1 else 0)) :=
        Finset.sum_le_sum fun j _ => h j
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem chi_xor_single {d : Nat} (a : Mask d) (i : Fin d) (s : Mask d) :
    chi (xorMask a (singletonMask i)) s = chi a s * sign (s i) := by
  rw [chi_symm, chi_xor, chi_symm s a, chi_symm s, chi_single]

/-- `Σ_s T(s)^j χ_a(s) = 0` whenever `deg a > j`. -/
theorem sum_pow_chi : ∀ (j : Nat) {d : Nat} (a : Mask d), j < degree a →
    (∑ s, signSum s ^ j * chi a s) = 0
  | 0, d, a, h => by
    simp only [pow_zero, one_mul]
    rw [sum_chi a, ite_eq_right]
    intro ha
    rw [ha, degree_zeroMask] at h
    omega
  | j + 1, d, a, h => by
    have hsplit : ∀ s : Mask d, signSum s ^ (j + 1) * chi a s =
        ∑ i, signSum s ^ j * chi (xorMask a (singletonMask i)) s := by
      intro s
      simp_rw [chi_xor_single, pow_succ, signSum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    apply sum_pow_chi j
    have := degree_le_xor_single a i
    omega

theorem sum_poly_chi {d : Nat} (F : ℝ[X]) (a : Mask d) (h : F.natDegree < degree a) :
    (∑ s, F.eval (signSum s) * chi a s) = 0 := by
  simp_rw [eval_eq_sum_range, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_pow_chi j a (by omega), mul_zero]

/-! ## Polynomial densities on the grid -/

theorem signSum_perm {d : Nat} (σ : Equiv.Perm (Fin d)) (x : Mask d) :
    signSum (x ∘ σ) = signSum x := by
  unfold signSum
  exact Equiv.sum_comp σ (fun i => sign (x i))

/-- A grid-feasible density: a polynomial of degree `≤ k` in the sign sum, nonnegative on the
grid, with total mass `2^d`. -/
structure GridFeasible (d k : Nat) (F : ℝ[X]) : Prop where
  deg : F.natDegree ≤ k
  nonneg : ∀ s : Mask d, 0 ≤ F.eval (signSum s)
  norm : (∑ s : Mask d, F.eval (signSum s)) = scale d

/-- The first-moment objective `Σ_s T(s) F(T(s))`. -/
def gridObj (d : Nat) (F : ℝ[X]) : ℝ := ∑ s : Mask d, signSum s * F.eval (signSum s)

/-- The sign law with density `2^{-d} F(T)`. -/
def polyLaw {d k : Nat} {F : ℝ[X]} (hF : GridFeasible d k F) : Law d where
  mass s := (scale d)⁻¹ * F.eval (signSum s)
  nonneg s := mul_nonneg (inv_nonneg.mpr (scale_pos d).le) (hF.nonneg s)
  total := by rw [← Finset.mul_sum, hF.norm, inv_mul_cancel₀ (scale_pos d).ne']

theorem moment_single_swap {d : Nat} (mass : Mask d → ℝ)
    (hinv : ∀ (σ : Equiv.Perm (Fin d)) s, mass (s ∘ σ) = mass s) (i j : Fin d) :
    moment mass (singletonMask i) = moment mass (singletonMask j) := by
  unfold moment
  simp_rw [chi_single]
  apply Fintype.sum_equiv (permMask (Equiv.swap i j))
  intro s
  change _ = sign ((s ∘ Equiv.swap i j) j) * mass (s ∘ Equiv.swap i j)
  rw [hinv, Function.comp_apply, Equiv.swap_apply_right]

theorem polyLaw_invariant {d k : Nat} {F : ℝ[X]} (hF : GridFeasible d k F)
    (σ : Equiv.Perm (Fin d)) (s : Mask d) : (polyLaw hF).mass (s ∘ σ) = (polyLaw hF).mass s := by
  simp only [polyLaw, signSum_perm]

theorem polyLaw_single {d k : Nat} (hd : 1 ≤ d) {F : ℝ[X]} (hF : GridFeasible d k F) (i : Fin d) :
    moment (polyLaw hF).mass (singletonMask i) = gridObj d F / (scale d * d) := by
  have hsum := sum_first_moments (polyLaw hF)
  have heq : ∀ j, moment (polyLaw hF).mass (singletonMask j) =
      moment (polyLaw hF).mass (singletonMask i) :=
    fun j => moment_single_swap _ (polyLaw_invariant hF) j i
  simp_rw [heq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hrhs : (∑ s, signSum s * (polyLaw hF).mass s) = (scale d)⁻¹ * gridObj d F := by
    unfold gridObj polyLaw
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hrhs] at hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have := scale_pos d
  have h2 : gridObj d F = scale d * (d * moment (polyLaw hF).mass (singletonMask i)) := by
    rw [hsum]
    field_simp
  rw [eq_div_iff (by positivity), h2]
  ring

theorem polyLaw_high {d k : Nat} {F : ℝ[X]} (hF : GridFeasible d k F) (a : Mask d)
    (ha : k < degree a) : moment (polyLaw hF).mass a = 0 := by
  unfold moment polyLaw
  have : ∀ s, chi a s * ((scale d)⁻¹ * F.eval (signSum s)) =
      (scale d)⁻¹ * (F.eval (signSum s) * chi a s) := fun s => by ring
  simp_rw [this]
  rw [← Finset.mul_sum, sum_poly_chi F a (by have := hF.deg; omega), mul_zero]

theorem polyLaw_feasible {d k : Nat} (hd : 1 ≤ d) {F : ℝ[X]} (hF : GridFeasible d k F) :
    RetentionFeasible d k (gridObj d F / (scale d * d)) :=
  ⟨polyLaw hF, polyLaw_single hd hF, polyLaw_high hF⟩

/-! ## Symmetrizing a law onto the grid -/

/-- The average of a law over all relabellings of the bits. -/
def symmLaw {d : Nat} (μ : Law d) : Law d where
  mass s := (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), μ.mass (s ∘ σ)
  nonneg s := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun σ _ => μ.nonneg _)
  total := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ σ : Equiv.Perm (Fin d), (∑ s : Mask d, μ.mass (s ∘ σ)) = 1 := by
      intro σ
      rw [← μ.total]
      exact Equiv.sum_comp (permMask σ) μ.mass
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem symmLaw_moment {d : Nat} (μ : Law d) (a : Mask d) :
    moment (symmLaw μ).mass a =
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin d), moment μ.mass (a ∘ σ) := by
  have hinner : ∀ σ : Equiv.Perm (Fin d),
      (∑ s, chi a s * μ.mass (s ∘ σ)) = ∑ s, chi (a ∘ σ) s * μ.mass s := by
    intro σ
    apply Fintype.sum_equiv (permMask σ)
    intro s
    change chi a s * μ.mass (s ∘ σ) = chi (a ∘ σ) (s ∘ σ) * μ.mass (s ∘ σ)
    rw [chi_perm]
  unfold moment symmLaw
  dsimp only
  rw [Finset.mul_sum]
  simp_rw [← hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem symmLaw_invariant {d : Nat} (μ : Law d) (τ : Equiv.Perm (Fin d)) (s : Mask d) :
    (symmLaw μ).mass (s ∘ τ) = (symmLaw μ).mass s := by
  unfold symmLaw
  dsimp only
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rfl

theorem moment_perm_invariant {d : Nat} (mass : Mask d → ℝ)
    (hinv : ∀ (σ : Equiv.Perm (Fin d)) s, mass (s ∘ σ) = mass s) (a : Mask d)
    (τ : Equiv.Perm (Fin d)) : moment mass (a ∘ τ) = moment mass a := by
  unfold moment
  symm
  apply Fintype.sum_equiv (permMask τ)
  intro s
  change _ = chi (a ∘ τ) (s ∘ τ) * mass (s ∘ τ)
  rw [chi_perm, hinv]

theorem moment_degree_eq {d : Nat} (mass : Mask d → ℝ)
    (hinv : ∀ (σ : Equiv.Perm (Fin d)) s, mass (s ∘ σ) = mass s) (a a' : Mask d)
    (h : degree a = degree a') : moment mass a = moment mass a' := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_degree_eq a a' h
  rw [moment_perm_invariant mass hinv]

theorem levelSum_eq_zero_of_lt {d : Nat} (r : Nat) (x : Mask d) (h : d < r) :
    levelSum r x = 0 := by
  unfold levelSum
  apply Finset.sum_eq_zero
  intro y _
  rw [ite_eq_right]
  have := degree_le y
  omega

/-- **A permutation-invariant law with no moment above degree `k` has density `2^{-d} F(T)`
with `deg F ≤ k`.** -/
theorem invariant_poly {d k : Nat} (ν : Law d)
    (hinv : ∀ (σ : Equiv.Perm (Fin d)) s, ν.mass (s ∘ σ) = ν.mass s)
    (hk : ∀ a, k < degree a → moment ν.mass a = 0) :
    ∃ F : ℝ[X], F.natDegree ≤ k ∧ ∀ s, ν.mass s = (scale d)⁻¹ * F.eval (signSum s) := by
  classical
  set c : Nat → ℝ := fun r => moment ν.mass (prefixMask d r)
  refine ⟨∑ r ∈ Finset.range (k + 1), C (c r) * kraw d r, ?_, fun s => ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro r hr
    rw [Finset.mem_range] at hr
    refine (natDegree_C_mul_le _ _).trans ((kraw_natDegree d r).trans (by omega))
  · rw [← inverse_moment ν.mass s, inverse, eval_finsetSum]
    congr 1
    have hpt : ∀ a : Mask d, chi a s * moment ν.mass a =
        ∑ r ∈ Finset.range (k + 1), if degree a = r then chi a s * c r else 0 := by
      intro a
      by_cases ha : degree a ≤ k
      · rw [Finset.sum_ite_eq]
        rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
        congr 1
        apply moment_degree_eq _ hinv
        rw [degree_prefixMask (degree_le a)]
      · rw [hk a (by omega), mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_range] at hr
        rw [ite_eq_right (by omega)]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [eval_mul, eval_C, kraw_eval, levelSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring

/-- **From the cube to the grid.** Every feasible law yields a grid-feasible polynomial density
with the same first moment. -/
theorem feasible_to_grid {d k : Nat} {p : ℝ} (h : RetentionFeasible d k p) :
    ∃ F : ℝ[X], GridFeasible d k F ∧ gridObj d F = scale d * d * p := by
  obtain ⟨μ, h1, hh⟩ := h
  set ν := symmLaw μ
  have hsingle : ∀ (i : Fin d) (σ : Equiv.Perm (Fin d)),
      singletonMask i ∘ σ = singletonMask (σ.symm i) := by
    intro i σ
    funext j
    simp [singletonMask, Equiv.eq_symm_apply]
  have h1' : ∀ i, moment ν.mass (singletonMask i) = p := by
    intro i
    rw [symmLaw_moment]
    simp_rw [hsingle, h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  have hh' : ∀ a, k < degree a → moment ν.mass a = 0 := by
    intro a ha
    rw [symmLaw_moment]
    simp_rw [fun σ : Equiv.Perm (Fin d) => hh (a ∘ σ) (by rw [degree_perm]; exact ha)]
    simp
  obtain ⟨F, hdeg, hmass⟩ := invariant_poly ν (symmLaw_invariant μ) hh'
  have hS := scale_pos d
  have hF : ∀ s, F.eval (signSum s) = scale d * ν.mass s := by
    intro s
    rw [hmass]
    field_simp
  refine ⟨F, ⟨hdeg, fun s => ?_, ?_⟩, ?_⟩
  · rw [hF]
    exact mul_nonneg hS.le (ν.nonneg s)
  · simp_rw [hF]
    rw [← Finset.mul_sum, ν.total, mul_one]
  · unfold gridObj
    simp_rw [hF]
    have := sum_first_moments ν
    simp_rw [h1'] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [show (∑ s, signSum s * (scale d * ν.mass s)) = scale d * ∑ s, signSum s * ν.mass s by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring, ← this]
    ring

/-! ## The vertex argument on the grid -/

section Vertex

variable {d k : Nat}

/-- The grid point `d − 2w` of the level `w`. -/
def lvl (d : Nat) (w : Fin (d + 1)) : ℝ := (d : ℝ) - 2 * ((w : ℕ) : ℝ)

theorem lvl_injective (d : Nat) : Function.Injective (lvl d) := by
  intro w w' h
  unfold lvl at h
  have h' : ((w : ℕ) : ℝ) = ((w' : ℕ) : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast h')

/-- The level of a mask. -/
def levelOf {d : Nat} (s : Mask d) : Fin (d + 1) := ⟨degree s, Nat.lt_succ_of_le (degree_le s)⟩

theorem signSum_levelOf {d : Nat} (s : Mask d) : signSum s = lvl d (levelOf s) := by
  rw [signSum_eq]
  rfl

theorem signSum_prefix (w : Fin (d + 1)) : signSum (prefixMask d w) = lvl d w := by
  rw [signSum_levelOf]
  congr 1
  exact Fin.ext (degree_prefixMask (by omega))

/-- The grid zeros of `F`. -/
def gridZeros (d : Nat) (F : ℝ[X]) : Finset (Fin (d + 1)) :=
  Finset.univ.filter fun w => F.eval (lvl d w) = 0

theorem mem_gridZeros {F : ℝ[X]} {w : Fin (d + 1)} : w ∈ gridZeros d F ↔ F.eval (lvl d w) = 0 := by
  simp [gridZeros]

theorem exists_grid_ne_zero {G : ℝ[X]} (hG : G ≠ 0) (hdeg : G.natDegree ≤ d) :
    ∃ w : Fin (d + 1), G.eval (lvl d w) ≠ 0 := by
  by_contra h
  push Not at h
  exact hG (eq_zero_of_natDegree_lt_card_of_eval_eq_zero G (lvl_injective d) h
    (by rw [Fintype.card_fin]; omega))

/-- The monic polynomial vanishing exactly on the levels `Z`. -/
def vanish (d : Nat) (Z : Finset (Fin (d + 1))) : ℝ[X] := ∏ w ∈ Z, (X - C (lvl d w))

theorem vanish_monic (Z : Finset (Fin (d + 1))) : (vanish d Z).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _

theorem vanish_natDegree (Z : Finset (Fin (d + 1))) : (vanish d Z).natDegree = Z.card := by
  rw [vanish, natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _]
  simp

theorem vanish_eval_zero {Z : Finset (Fin (d + 1))} {w : Fin (d + 1)} (hw : w ∈ Z) :
    (vanish d Z).eval (lvl d w) = 0 := by
  rw [vanish, eval_prod]
  exact Finset.prod_eq_zero hw (by simp)

theorem gridObj_add (F G : ℝ[X]) (c : ℝ) :
    gridObj d (F + C c * G) = gridObj d F + c * gridObj d G := by
  unfold gridObj
  simp only [eval_add, eval_mul, eval_C, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- **One pivot step.** A grid-feasible density with fewer than `k` grid zeros can be moved,
without lowering the objective, to one with strictly more grid zeros. -/
theorem pivot (hkd : k ≤ d) {F : ℝ[X]} (hF : GridFeasible d k F)
    (hz : (gridZeros d F).card < k) :
    ∃ F', GridFeasible d k F' ∧ gridObj d F ≤ gridObj d F' ∧
      (gridZeros d F).card < (gridZeros d F').card := by
  classical
  set Z := gridZeros d F
  set P := vanish d Z
  set A := ∑ s : Mask d, P.eval (signSum s)
  set B := ∑ s : Mask d, signSum s * P.eval (signSum s)
  have hPdeg : P.natDegree = Z.card := vanish_natDegree Z
  obtain ⟨G0, hG0ne, hG0deg, hG0Z, hG0sum⟩ : ∃ G : ℝ[X], G ≠ 0 ∧ G.natDegree ≤ k ∧
      (∀ w ∈ Z, G.eval (lvl d w) = 0) ∧ (∑ s : Mask d, G.eval (signSum s)) = 0 := by
    by_cases hAB : A = 0 ∧ B = 0
    · exact ⟨P, (vanish_monic Z).ne_zero, by omega, fun w hw => vanish_eval_zero hw, hAB.1⟩
    · have hlin : C B - C A * X ≠ 0 := by
        intro h
        apply hAB
        have h0 := congrArg (fun q => q.coeff 0) h
        have h1 := congrArg (fun q => q.coeff 1) h
        simp at h0 h1
        exact ⟨h1, h0⟩
      refine ⟨P * (C B - C A * X), mul_ne_zero (vanish_monic Z).ne_zero hlin, ?_, ?_, ?_⟩
      · refine natDegree_mul_le.trans ?_
        have : (C B - C A * X).natDegree ≤ 1 := by
          refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (natDegree_C_mul_le _ _).trans (by simp)
        omega
      · intro w hw
        rw [eval_mul, vanish_eval_zero hw, zero_mul]
      · simp only [eval_mul, eval_sub, eval_C, eval_X]
        have : ∀ s : Mask d, P.eval (signSum s) * (B - A * signSum s) =
            B * P.eval (signSum s) - A * (signSum s * P.eval (signSum s)) := fun s => by ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
  obtain ⟨G, hGne, hGdeg, hGZ, hGsum, hGobj⟩ : ∃ G : ℝ[X], G ≠ 0 ∧ G.natDegree ≤ k ∧
      (∀ w ∈ Z, G.eval (lvl d w) = 0) ∧ (∑ s : Mask d, G.eval (signSum s)) = 0 ∧
      0 ≤ gridObj d G := by
    by_cases h : 0 ≤ gridObj d G0
    · exact ⟨G0, hG0ne, hG0deg, hG0Z, hG0sum, h⟩
    · refine ⟨-G0, neg_ne_zero.mpr hG0ne, by rwa [natDegree_neg], fun w hw => ?_, ?_, ?_⟩
      · rw [eval_neg, hG0Z w hw, neg_zero]
      · simp [hG0sum]
      · unfold gridObj at h ⊢
        simp only [eval_neg, mul_neg, Finset.sum_neg_distrib]
        linarith
  have hneg : ∃ s : Mask d, G.eval (signSum s) < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := exists_grid_ne_zero hGne (hGdeg.trans hkd)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hcon s)).mp hGsum
    apply hw
    rw [← signSum_prefix]
    exact hall _ (Finset.mem_univ _)
  set N := Finset.univ.filter fun s : Mask d => G.eval (signSum s) < 0
  have hN : N.Nonempty := by
    obtain ⟨s, hs⟩ := hneg
    exact ⟨s, by simp [N, hs]⟩
  obtain ⟨s0, hs0N, hmin⟩ :=
    Finset.exists_min_image N (fun s => F.eval (signSum s) / -G.eval (signSum s)) hN
  have hGs0 : G.eval (signSum s0) < 0 := (Finset.mem_filter.mp hs0N).2
  set lam := F.eval (signSum s0) / -G.eval (signSum s0)
  have hlam : 0 ≤ lam := div_nonneg (hF.nonneg s0) (by linarith)
  refine ⟨F + C lam * G, ⟨?_, fun s => ?_, ?_⟩, ?_, ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le hF.deg ((natDegree_C_mul_le _ _).trans hGdeg))
  · rw [eval_add, eval_mul, eval_C]
    by_cases hs : G.eval (signSum s) < 0
    · have := hmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · push Not at hs
      have := hF.nonneg s
      positivity
  · simp only [eval_add, eval_mul, eval_C, Finset.sum_add_distrib, ← Finset.mul_sum, hGsum,
      mul_zero, add_zero, hF.norm]
  · rw [gridObj_add]
    have := mul_nonneg hlam hGobj
    linarith
  · apply Finset.card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · rw [mem_gridZeros] at hw ⊢
      rw [eval_add, eval_mul, eval_C, hw, hGZ w (mem_gridZeros.mpr hw), mul_zero, add_zero]
    · have hin : levelOf s0 ∈ gridZeros d (F + C lam * G) := by
        rw [mem_gridZeros, eval_add, eval_mul, eval_C, ← signSum_levelOf]
        have : G.eval (signSum s0) ≠ 0 := hGs0.ne
        simp only [lam]
        field_simp
        ring
      have hZ := hsub hin
      have := hGZ _ hZ
      rw [← signSum_levelOf] at this
      linarith

/-- **Reaching a vertex.** Every grid-feasible density is dominated, in the objective, by a
grid-feasible density with at least `k` grid zeros. -/
theorem to_vertex (hkd : k ≤ d) : ∀ (n : Nat) (F : ℝ[X]), GridFeasible d k F →
    k - (gridZeros d F).card ≤ n →
    ∃ F', GridFeasible d k F' ∧ gridObj d F ≤ gridObj d F' ∧ k ≤ (gridZeros d F').card
  | 0, F, hF, hn => ⟨F, hF, le_rfl, by omega⟩
  | n + 1, F, hF, hn => by
    by_cases hk : k ≤ (gridZeros d F).card
    · exact ⟨F, hF, le_rfl, hk⟩
    · obtain ⟨F1, hF1, hobj, hcard⟩ := pivot hkd hF (by omega)
      obtain ⟨F2, hF2, hobj2, hk2⟩ := to_vertex hkd n F1 hF1 (by omega)
      exact ⟨F2, hF2, hobj.trans hobj2, hk2⟩

/-- The normalized vertex density with zero set `R`. -/
def candPoly (d : Nat) (R : Finset (Fin (d + 1))) : ℝ[X] :=
  C (scale d / ∑ s : Mask d, (vanish d R).eval (signSum s)) * vanish d R

/-- **A vertex is determined by its zeros.** A grid-feasible density vanishing on `k` grid levels
`R` is the normalized product `c · Π_{w ∈ R} (t − (d − 2w))`. -/
theorem vertex_eq {F : ℝ[X]} (hF : GridFeasible d k F) {R : Finset (Fin (d + 1))}
    (hR : R ⊆ gridZeros d F) (hRk : R.card = k) : F = candPoly d R := by
  have hdvd : vanish d R ∣ F := by
    apply Finset.prod_dvd_of_coprime
    · exact (pairwise_coprime_X_sub_C (lvl_injective d)).set_pairwise _
    · intro w hw
      rw [dvd_iff_isRoot]
      exact mem_gridZeros.mp (hR hw)
  obtain ⟨Q, hQ⟩ := hdvd
  have hS := scale_pos d
  have hF0 : F ≠ 0 := by
    intro h
    have := hF.norm
    simp [h] at this
    linarith
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ
    exact hF0 hQ
  have hdeg := hF.deg
  rw [hQ, natDegree_mul (vanish_monic R).ne_zero hQ0, vanish_natDegree, hRk] at hdeg
  have hQc : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hnorm := hF.norm
  rw [hQ, hQc] at hnorm
  simp only [eval_mul, eval_C] at hnorm
  rw [← Finset.sum_mul] at hnorm
  have hsum : (∑ s : Mask d, (vanish d R).eval (signSum s)) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hnorm
    linarith
  rw [hQ, hQc, candPoly, mul_comm]
  congr 2
  field_simp
  linarith

end Vertex

/-! ## The k-root theorem -/

/-- **The all-degree finite-LP vertex theorem.** For every `1 ≤ k ≤ d`, `p_{d,k}` exists and is
attained by the sign law with density `2^{-d} F(T)`, where `F = c · Π_{w ∈ R} (t − (d − 2w))` is a
polynomial of degree `≤ k` in the sign sum, nonnegative on the grid `G_d = {−d, −d + 2, …, d}`,
vanishing at the `k` distinct grid points `d − 2w`, `w ∈ R`. -/
theorem retention_roots {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∃ (R : Finset (Fin (d + 1))) (c p : ℝ),
      R.card = k ∧ IsGreatest {p | RetentionFeasible d k p} p ∧
      (C c * vanish d R).natDegree ≤ k ∧
      (∀ w, 0 ≤ (C c * vanish d R).eval (lvl d w)) ∧
      (∀ w ∈ R, (C c * vanish d R).eval (lvl d w) = 0) ∧
      ∃ μ : Law d, (∀ s, μ.mass s = (scale d)⁻¹ * (C c * vanish d R).eval (signSum s)) ∧
        (∀ i, moment μ.mass (singletonMask i) = p) ∧ (∀ a, k < degree a → moment μ.mass a = 0) := by
  classical
  have hd : 1 ≤ d := hk.trans hkd
  have hS := scale_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set V := ((Finset.univ : Finset (Fin (d + 1))).powersetCard k).filter
    fun R => GridFeasible d k (candPoly d R)
  -- every grid-feasible density is dominated by a vertex in `V`
  have hdom : ∀ F, GridFeasible d k F → ∃ R ∈ V, gridObj d F ≤ gridObj d (candPoly d R) := by
    intro F hF
    obtain ⟨F', hF', hobj, hcard⟩ := to_vertex hkd k F hF (by omega)
    obtain ⟨R, hRsub, hRk⟩ := Finset.exists_subset_card_eq hcard
    have hFR := vertex_eq hF' hRsub hRk
    refine ⟨R, ?_, hobj.trans (le_of_eq (by rw [hFR]))⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hRk⟩, hFR ▸ hF'⟩
  have hone : GridFeasible d k (1 : ℝ[X]) :=
    ⟨by simp, fun s => by simp, by simp [scale]⟩
  obtain ⟨R1, hR1, -⟩ := hdom 1 hone
  obtain ⟨R, hRV, hmax⟩ := V.exists_max_image (fun R => gridObj d (candPoly d R)) ⟨R1, hR1⟩
  have hRV' := Finset.mem_filter.mp hRV
  have hfeas : GridFeasible d k (candPoly d R) := hRV'.2
  have hRk : R.card = k := (Finset.mem_powersetCard.mp hRV'.1).2
  refine ⟨R, scale d / ∑ s : Mask d, (vanish d R).eval (signSum s),
    gridObj d (candPoly d R) / (scale d * d), hRk, ⟨polyLaw_feasible hd hfeas, ?_⟩,
    hfeas.deg, fun w => ?_, fun w hw => ?_, polyLaw hfeas, fun s => rfl,
    polyLaw_single hd hfeas, polyLaw_high hfeas⟩
  · rintro p hp
    obtain ⟨F, hF, hobj⟩ := feasible_to_grid hp
    obtain ⟨R', hR'V, hle⟩ := hdom F hF
    have := hmax R' hR'V
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · have := hfeas.nonneg (prefixMask d w)
    rwa [signSum_prefix] at this
  · rw [eval_mul, vanish_eval_zero hw, mul_zero]

end
end Obelisk.Substrate.CliffordSign
