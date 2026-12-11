import ObeliskV6.Analysis.Junction.Compensator

/-!
# Covariance forces central rank, and q-type seams need their marking

Follows `Junction.Compensator`. Three results about carrying the transfer `U` (with `U² = P`)
through a network of junctions.

Taken from the literature (prose, not hypotheses): `2n` Ising defects with vacuum total charge
have fusion space `Hom(1, D^{⊗2n})` of dimension `2^{n−1}`, realised by `2n` Majorana operators on
which braiding acts by signed permutations (Ivanov, *Non-Abelian statistics of half-quantum
vortices in p-wave superconductors*, Phys. Rev. Lett. 86 (2001) 268; Nayak–Wilczek, Nucl. Phys. B
479 (1996) 529). An even subset `x ⊆ {1,…,N}` of the Majoranas labels the even monomial `γ^x`; on a
fixed total charge, `x` and its complement label the same operator up to phase. So the logical
labels are `V_N = {x ∈ 𝔽₂^N : Σ xᵢ = 0} / ⟨𝟙⟩`, of dimension `N − 2`. Fermionic sewing across a
q-type object tensors over its Clifford algebra `Cl₁` (Aasen–Lake–Walker, J. Math. Phys. 60
(2019) 121901, §2): with odd actions `R`, `L` of the odd generator on the two pieces, the sewn
space is the `+1` eigenspace of `S = R ⊗ L`.

## 1. Covariance forces the central square map to be injective

Lift `V_N` abelianly with a central kernel `K` of exponent 2; the square map `q : V_N → K` is
additive. One pair `f* = {1,2}` (here `{0,1}`) carries the physical transfer: `q f* = P ≠ 0`.
* `full_covariance_fails`: if every strand permutation fixed `P`, then all pair labels would have
  square `P`; but `{i,j} + {j,k} = {i,k}`, so `P + P = P` and `P = 0`.
* `invariant_contains_pair`: with `N = n + 2` and `n` even, a subspace of `𝔽₂^N` that contains `𝟙`,
  is invariant under the permutations keeping `{0,1}`, and contains some `x ∉ {0, 𝟙}`, contains
  the pair `{0,1}`. Every nonzero invariant subspace of `V_N` contains `f*`.
* `square_map_injective`: so an equivariant `q` with `q f* ≠ 0` (whose kernel contains `𝟙`) has
  kernel `{0, 𝟙}`: it is injective on `V_N`, and `K` has rank at least `N − 2`.
* `square_map_attained`: on `L_N = {x ∈ (ℤ/4)^N : Σ xᵢ = 0}`, if `2x` is a multiple of `𝟙` then
  `x mod 2` is constant, i.e. `0` or `𝟙`. When `4 ∣ N`, `𝟙 ∈ L_N` (`one_mem_L`), and the square map
  of `L_N/⟨𝟙⟩ → V_N` is injective: the bound `N − 2` is attained when `4 ∣ N`, and only then is it
  proved attained here; for `N ≡ 2 mod 4` it is open whether `N − 2` is attained.

## 2. A q-type seam needs its marking

In any ring with `2` invertible, write `S` for the matching operator (`S² = 1`) and
`Π± = (1 ± S)/2`.
* `parity_flips_marking`: an operator `A` anticommuting with `S` (a single grading `P_V ⊗ 1`)
  carries `Π₊` to `Π₋`: `A Π₊ = Π₋ A`; one that commutes with `S` (the total grading
  `P_V ⊗ P_W`) keeps it.
* `sewn_parity_vanishes`: `Π₊ A Π₊ = 0`.
* `controlled_compensator_projects`: for reference projectors `Q₊ + Q₋ = 1` commuting with `S`,
  the unitary `K = Q₊ + A Q₋` becomes `Π₊ K Π₊ = Q₊ Π₊` on the sewn sector: a projection, not a
  unitary. The rest of `K` has moved to the other marking `Π₋`. So the compensator of
  `Junction.GateCochain` acts on a fixed, unmarked seam only if the marking is kept.

## 3. On the even sector the transfer is the harmonic recoupling

On the four-Majorana space of `Junction.Compensator`, the two sewing observables
`S₀ = iγ₁γ₃`, `S₁ = −iγ₂γ₄`:
* `S0_mul_S1`: `S₀ S₁ = P`; `T_S0`: time reversal exchanges them; `PA_S0`: `P_A` anticommutes
  with `S₀`.
* `U_even`: `U P₊ = S₀ P₊`, the transfer is `S₀` on the even sector.
* `Xs`, `Zs` `= (S₀ ± P_A)/√2`: `Xs_sq`, `Zs_sq`, `Xs_Zs`: two anticommuting involutions, and
  `harmonic_is_S0`: their recoupling `(Xs + Zs)/√2` is `S₀`. So on the even sector the physical
  transfer is the harmonic recoupling of a pair of fusion observables.
* On the odd sector time reversal squares to `−1` (`T_sq` of `Compensator`: `T² = P`), while the
  harmonic exchange `H ∘ conj` with real `H` squares to `+1`; the two antiunitaries are not
  equivalent there.

Next: the gauge law of seam markings on a graph (`z ↦ z + δg`, holonomy invariant, the count
`|E| = (|V| − c) + b₁`) as a join to `Bridges.ToricAction`; the identification of the conjugate
doubled space with the operator algebra.
-/

namespace Obelisk.Junction

open Matrix Complex

noncomputable section

/-! ### 1. Central rank -/

/-- **Full permutation covariance fails.** If three pair labels with `a + b = c` all square to
`P`, then `P = 0`. -/
theorem full_covariance_fails {V K : Type*} [AddCommGroup V] [AddCommGroup K] (q : V →+ K)
    (a b c : V) (habc : a + b = c) (P : K) (ha : q a = P) (hb : q b = P) (hc : q c = P) :
    P = 0 := by
  have := congrArg q habc
  rw [map_add, ha, hb, hc] at this
  simpa using this

variable {n : ℕ}

/-- The all-ones vector. -/
def one' : Fin (n + 2) → ZMod 2 := fun _ => 1
/-- The pair label `{i, j}`. -/
def pair (i j : Fin (n + 2)) : Fin (n + 2) → ZMod 2 := Pi.single i 1 + Pi.single j 1

/-- The permutations that keep the marked pair `{0, 1}`. -/
def KeepsPair (σ : Equiv.Perm (Fin (n + 2))) : Prop := ∀ i, (i = 0 ∨ i = 1) ↔ (σ i = 0 ∨ σ i = 1)

/-- A subspace invariant under the permutations that keep the marked pair. -/
def PairInvariant (W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)) : Prop :=
  ∀ σ, KeepsPair σ → ∀ x ∈ W, (x ∘ σ) ∈ W

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem swap_keeps_high {i j : Fin (n + 2)} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    KeepsPair (Equiv.swap i j) := by
  intro k
  rcases eq_or_ne k i with rfl | hki
  · simp only [Equiv.swap_apply_left]
    constructor <;> rintro (h | h) <;> (subst h; simp at hi hj)
  rcases eq_or_ne k j with rfl | hkj
  · simp only [Equiv.swap_apply_right]
    constructor <;> rintro (h | h) <;> (subst h; simp at hi hj)
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem swap01_keeps : KeepsPair (Equiv.swap (0 : Fin (n + 2)) 1) := by
  intro k
  rcases eq_or_ne k 0 with rfl | h0
  · simp
  rcases eq_or_ne k 1 with rfl | h1
  · simp
  rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- `x + x ∘ (i j)` is the pair `{i, j}` when `x i ≠ x j`. -/
private theorem add_swap_eq_pair (x : Fin (n + 2) → ZMod 2) (i j : Fin (n + 2)) (hij : i ≠ j)
    (hx : x i ≠ x j) : x + x ∘ Equiv.swap i j = pair i j := by
  ext k
  simp only [Pi.add_apply, Function.comp_apply, pair]
  rcases eq_or_ne k i with rfl | hki
  · simp [hij]
    rcases zmod2_cases (x k) with h | h <;> rcases zmod2_cases (x j) with h' | h' <;>
      simp_all
  rcases eq_or_ne k j with rfl | hkj
  · simp [hki]
    rcases zmod2_cases (x k) with h | h <;> rcases zmod2_cases (x i) with h' | h' <;>
      simp_all
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  simp only [Pi.single_apply, hki, hkj, ite_false, add_zero]
  rcases zmod2_cases (x k) with h | h <;> rw [h] <;> decide

/-- The complement of the marked pair. -/
def compl' : Fin (n + 2) → ZMod 2 := fun k => if 2 ≤ k.val then 1 else 0

private theorem trichot (k : Fin (n + 2)) : k = 0 ∨ k = 1 ∨ 2 ≤ k.val := by
  rcases k with ⟨k, hk⟩
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k
    · left; rfl
    · right; left; ext; simp
  · right; right; exact h

private theorem ne0 {k : Fin (n + 2)} (h : 2 ≤ k.val) : k ≠ 0 := by
  intro e; subst e; simp at h
private theorem ne1 {k : Fin (n + 2)} (h : 2 ≤ k.val) : k ≠ 1 := by
  intro e; subst e; simp at h
private theorem one_ne_zero' : (1 : Fin (n + 2)) ≠ 0 := by simp

theorem one_eq_pair_add_compl : (one' : Fin (n + 2) → ZMod 2) = pair 0 1 + compl' := by
  ext k
  simp only [one', pair, compl', Pi.add_apply, Pi.single_apply]
  rcases trichot k with rfl | rfl | h
  · simp [one_ne_zero'.symm]
  · simp
  · simp [ne0 h, ne1 h, h]

theorem pair_eq_one_sub_compl : (pair 0 1 : Fin (n + 2) → ZMod 2) = one' - compl' := by
  rw [one_eq_pair_add_compl]; abel

/-- With an even complement, the complement is the sum of the pairs `{i, k}` over the other `k`
in it. -/
private theorem compl_eq_sum (hn : Even n) (i : Fin (n + 2)) (hi : 2 ≤ i.val) :
    (compl' : Fin (n + 2) → ZMod 2) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => 2 ≤ k.val ∧ k ≠ i), pair i k := by
  set F := Finset.univ.filter (fun k : Fin (n + 2) => 2 ≤ k.val ∧ k ≠ i) with hF
  have hcard : F.card = n - 1 := by
    have hC : (Finset.univ.filter (fun k : Fin (n + 2) => 2 ≤ k.val)).card = n := by
      have : (Finset.univ.filter (fun k : Fin (n + 2) => 2 ≤ k.val)) =
          ((Finset.univ : Finset (Fin (n + 2))).erase 0).erase 1 := by
        ext k; rcases trichot k with rfl | rfl | h
        · simp
        · simp
        · simp [h, ne0 h, ne1 h]
      rw [this, Finset.card_erase_of_mem (by simp),
        Finset.card_erase_of_mem (by simp), Finset.card_univ, Fintype.card_fin]
      omega
    have : F = (Finset.univ.filter (fun k : Fin (n + 2) => 2 ≤ k.val)).erase i := by
      ext k; simp [hF, and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [hi]), hC]
  have hodd : ((n - 1 : ℕ) : ZMod 2) = 1 := by
    obtain ⟨r, rfl⟩ := hn
    have : 1 ≤ r := by
      have := i.isLt; omega
    rw [show r + r - 1 = 2 * (r - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add, Nat.cast_one]
  ext m
  rw [Finset.sum_apply]
  simp only [pair, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
  rw [Finset.sum_const, Finset.sum_ite_eq, hcard, nsmul_eq_mul]
  simp only [compl', hF, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases trichot m with rfl | rfl | h
  · have : (0 : Fin (n + 2)) ≠ i := (ne0 hi).symm
    simp [this]
  · have : (1 : Fin (n + 2)) ≠ i := (ne1 hi).symm
    simp [this]
  · by_cases hmi : m = i
    · subst hmi; simp [h, hodd]
    · simp [h, hmi]

/-- Moving the second point of a pair. -/
private theorem pair_comp_swap (i j l : Fin (n + 2)) (hij : i ≠ j) (hil : i ≠ l) :
    pair i j ∘ Equiv.swap j l = pair i l := by
  ext k
  simp only [Function.comp_apply, pair, Pi.add_apply, Pi.single_apply, Equiv.swap_apply_def]
  by_cases hkj : k = j <;> by_cases hkl : k = l <;> by_cases hki : k = i <;> subst_vars <;>
    simp_all [eq_comm]

/-- **Every invariant subspace that meets `V_N` nontrivially contains the marked pair.** -/
theorem invariant_contains_pair (hn : Even n) (W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2))
    (hW : PairInvariant W) (h1 : one' ∈ W) (x : Fin (n + 2) → ZMod 2) (hx : x ∈ W)
    (hx0 : x ≠ 0) (hx1 : x ≠ one') : pair 0 1 ∈ W := by
  have hcompl : compl' ∈ W → pair 0 1 ∈ W := fun h => by
    rw [pair_eq_one_sub_compl]; exact W.sub_mem h1 h
  by_cases h01 : x 0 = x 1
  · by_cases hC : ∃ i j : Fin (n + 2), 2 ≤ i.val ∧ 2 ≤ j.val ∧ x i ≠ x j
    · obtain ⟨i, j, hi, hj, hxij⟩ := hC
      have hij : i ≠ j := fun e => hxij (by rw [e])
      have hpij : pair i j ∈ W := by
        rw [← add_swap_eq_pair x i j hij hxij]
        exact W.add_mem hx (hW _ (swap_keeps_high hi hj) x hx)
      apply hcompl
      rw [compl_eq_sum hn i hi]
      apply Submodule.sum_mem
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      by_cases hlj : l = j
      · rw [hlj]; exact hpij
      · rw [← pair_comp_swap i j l hij (Ne.symm hl.2)]
        exact hW _ (swap_keeps_high hj hl.1) _ hpij
    · push Not at hC
      -- `x` is constant on the complement
      by_cases hz : ∃ k : Fin (n + 2), 2 ≤ k.val ∧ x k = 1
      · obtain ⟨k, hk, hxk⟩ := hz
        have hc : ∀ m : Fin (n + 2), 2 ≤ m.val → x m = 1 := fun m hm => (hC m k hm hk).trans hxk
        rcases zmod2_cases (x 0) with h0 | h0
        · apply hcompl
          have : x = compl' := by
            ext m; rcases trichot m with rfl | rfl | h
            · simp [compl', h0]
            · simp [compl', ← h01, h0]
            · simp [compl', h, hc m h]
          exact this ▸ hx
        · exact absurd (by
            ext m; rcases trichot m with rfl | rfl | h
            · simp [one', h0]
            · simp [one', ← h01, h0]
            · simp [one', hc m h]) hx1
      · push Not at hz
        have hc : ∀ m : Fin (n + 2), 2 ≤ m.val → x m = 0 := fun m hm => by
          rcases zmod2_cases (x m) with h | h
          · exact h
          · exact absurd h (hz m hm)
        rcases zmod2_cases (x 0) with h0 | h0
        · exact absurd (by
            ext m; rcases trichot m with rfl | rfl | h
            · simp [h0]
            · simp [← h01, h0]
            · simp [hc m h]) hx0
        · have : x = pair 0 1 := by
            ext m; rcases trichot m with rfl | rfl | h
            · simp [pair, h0]
            · simp [pair, ← h01, h0]
            · simp [pair, ne0 h, ne1 h, hc m h]
          exact this ▸ hx
  · rw [← add_swap_eq_pair x 0 1 one_ne_zero'.symm h01]
    exact W.add_mem hx (hW _ swap01_keeps x hx)

/-- **Covariance forces the square map to be injective.** A linear `q` on `𝔽₂^N` that kills `𝟙`
(so it is defined on `V_N`), whose kernel is invariant under the permutations keeping the marked
pair (as it is when `q` is equivariant), and that does not kill the marked pair, kills only
`0` and `𝟙`. -/
theorem square_map_injective (hn : Even n) {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    (q : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] K) (hq1 : q one' = 0)
    (hinv : ∀ σ, KeepsPair σ → ∀ x, q x = 0 → q (x ∘ σ) = 0) (hP : q (pair 0 1) ≠ 0)
    (x : Fin (n + 2) → ZMod 2) (hx : q x = 0) : x = 0 ∨ x = one' := by
  by_contra h
  push Not at h
  exact hP (invariant_contains_pair hn (LinearMap.ker q) (fun σ hσ y hy => hinv σ hσ y hy)
    hq1 x hx h.1 h.2)

/-- Reduction mod 2 on `ℤ/4`. -/
def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) _

private theorem red_of_two_mul : ∀ a b : ZMod 4, 2 * a = 2 * b → red a = red b := by decide

/-- **The bound is attained when `4 ∣ N`.** If `2x` is a multiple of `𝟙` in `(ℤ/4)^N`, then
`x mod 2` is constant: `0` or `𝟙`. -/
theorem square_map_attained {N : ℕ} (x : Fin N → ZMod 4) (c : ZMod 4) (h : ∀ i, 2 * x i = c) :
    ∀ i j, red (x i) = red (x j) := fun i j =>
  red_of_two_mul _ _ ((h i).trans (h j).symm)

/-- When `4 ∣ N`, the all-ones vector of `(ℤ/4)^N` has coordinate sum `0`. -/
theorem one_mem_L {N : ℕ} (hN : 4 ∣ N) : ∑ _i : Fin N, (1 : ZMod 4) = 0 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  obtain ⟨k, rfl⟩ := hN
  push_cast
  rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]


/-! ### 2. The seam marking -/

section Seam

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The sewing projector `Π₊ = (1 + S)/2`. -/
def piP (S : R) : R := (2⁻¹ : ℚ) • (1 + S)
/-- The other marking `Π₋ = (1 − S)/2`. -/
def piM (S : R) : R := (2⁻¹ : ℚ) • (1 - S)

theorem piP_mul_piM (S : R) (hS : S * S = 1) : piP S * piM S = 0 := by
  rw [piP, piM, smul_mul_smul_comm, show (1 + S) * (1 - S) = (0 : R) by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hS]; abel]
  simp

theorem piP_sq (S : R) (hS : S * S = 1) : piP S * piP S = piP S := by
  rw [piP, smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, hS]
  rw [show (1 : R) + S + (S + 1) = (2 : ℚ) • (1 + S) by
    rw [two_smul]; abel, smul_smul]
  norm_num

/-- **A single grading flips the marking.** An operator anticommuting with the matching
operator `S` carries `Π₊` to `Π₋`. -/
theorem parity_flips_marking (S A : R) (hA : A * S = -(S * A)) : A * piP S = piM S * A := by
  rw [piP, piM, mul_smul_comm, smul_mul_assoc, mul_add, sub_mul, mul_one, one_mul, hA,
    sub_eq_add_neg]

/-- The total grading keeps the marking. -/
theorem total_parity_keeps_marking (S A : R) (hA : A * S = S * A) : A * piP S = piP S * A := by
  rw [piP, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hA]

/-- **The single grading vanishes on the sewn sector**: `Π₊ A Π₊ = 0`. -/
theorem sewn_parity_vanishes (S A : R) (hS : S * S = 1) (hA : A * S = -(S * A)) :
    piP S * A * piP S = 0 := by
  rw [mul_assoc, parity_flips_marking S A hA, ← mul_assoc, piP_mul_piM S hS, zero_mul]

/-- **The controlled compensator becomes a projection on the sewn sector.** With reference
projectors `Q₊ + Q₋ = 1` commuting with `S`, and `A` anticommuting with `S`,
`Π₊ (Q₊ + A Q₋) Π₊ = Q₊ Π₊`. -/
theorem controlled_compensator_projects (S A Qp Qm : R) (hS : S * S = 1)
    (hA : A * S = -(S * A)) (hp : Qp * S = S * Qp) (hm : Qm * S = S * Qm) :
    piP S * (Qp + A * Qm) * piP S = Qp * piP S := by
  have cp := total_parity_keeps_marking S Qp hp
  have cm := total_parity_keeps_marking S Qm hm
  rw [mul_add, add_mul, ← cp, mul_assoc Qp, piP_sq S hS, ← mul_assoc (piP S) A Qm,
    mul_assoc (piP S * A) Qm, cm, ← mul_assoc, sewn_parity_vanishes S A hS hA, zero_mul,
    add_zero]

end Seam

/-! ### 3. The even sector: the transfer is the harmonic recoupling -/

/-- The sewing observable `S₀ = iγ₁γ₃`. -/
def S0 : Matrix (Fin 4) (Fin 4) ℂ := I • (g1 * g3)
/-- The sewing observable `S₁ = −iγ₂γ₄`. -/
def S1 : Matrix (Fin 4) (Fin 4) ℂ := (-I) • (g2 * g4)
/-- The projector on the even sector, `P₊ = (1 + P)/2`. -/
def Pplus : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ)⁻¹ • (1 + P)

theorem S0_sq : S0 * S0 = 1 := by rw [S0]; mcalc
theorem PA_sq : PA * PA = 1 := by mcalc
/-- **The two sewing observables multiply to total parity.** -/
theorem S0_mul_S1 : S0 * S1 = P := by rw [S0, S1]; mcalc
/-- Time reversal exchanges the two sewing observables. -/
theorem T_S0 : tr S0 = S1 := by rw [S0, S1]; mcalc
/-- The relative parity of `A` anticommutes with `S₀`. -/
theorem PA_S0 : PA * S0 = -(S0 * PA) := by rw [S0]; mcalc
/-- **On the even sector the transfer is `S₀`.** -/
theorem U_even : U * Pplus = S0 * Pplus := by rw [U_eq, S0, Pplus]; mcalc

/-- Two anticommuting involutions `a`, `b` give the anticommuting involutions `(a ± b)/√2`. -/
theorem harmonic_pair {A : Type*} [Ring A] [Algebra ℂ A] (a b : A) (ha : a * a = 1)
    (hb : b * b = 1) (hab : b * a = -(a * b)) (r : ℂ) (hr : r * r = 2⁻¹) :
    (r • (a + b)) * (r • (a + b)) = 1 ∧ (r • (a - b)) * (r • (a - b)) = 1 ∧
      (r • (a + b)) * (r • (a - b)) = -((r • (a - b)) * (r • (a + b))) := by
  have e1 : (a + b) * (a + b) = (2 : ℂ) • (1 : A) := by
    rw [add_mul, mul_add, mul_add, ha, hb, hab, two_smul]; abel
  have e2 : (a - b) * (a - b) = (2 : ℂ) • (1 : A) := by
    rw [sub_mul, mul_sub, mul_sub, ha, hb, hab, two_smul]; abel
  have e3 : (a + b) * (a - b) = -((a - b) * (a + b)) := by
    rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, ha, hb, hab]; abel
  simp only [smul_mul_smul_comm, hr, e1, e2, e3, smul_smul, smul_neg]
  norm_num

private theorem rr : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The rotated pair of fusion observables `(S₀ ± P_A)/√2`. -/
def Xs : Matrix (Fin 4) (Fin 4) ℂ := ((Real.sqrt 2 : ℂ))⁻¹ • (S0 + PA)
def Zs : Matrix (Fin 4) (Fin 4) ℂ := ((Real.sqrt 2 : ℂ))⁻¹ • (S0 - PA)

/-- **The rotated observables are anticommuting involutions.** -/
theorem Xs_Zs : Xs * Xs = 1 ∧ Zs * Zs = 1 ∧ Xs * Zs = -(Zs * Xs) :=
  harmonic_pair S0 PA S0_sq PA_sq PA_S0 _ rr

/-- **Their harmonic recoupling is `S₀`**, the transfer on the even sector. -/
theorem harmonic_is_S0 : ((Real.sqrt 2 : ℂ))⁻¹ • (Xs + Zs) = S0 := by
  rw [Xs, Zs, ← smul_add, smul_smul, rr,
    show S0 + PA + (S0 - PA) = (2 : ℂ) • S0 by rw [two_smul]; abel, smul_smul]
  norm_num


end

end Obelisk.Junction
