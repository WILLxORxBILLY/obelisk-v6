import Mathlib
import ObeliskV6.Bridges.LadderSix

/-!
# Analysis — the `2ⁿ − 2` bound: where a class seen only by all `n` generators first occurs

Mathlib layer. Continues `Bridges.LadderN`, `Bridges.LadderThree` and `Bridges.LadderSix`. On
`(ℤ/2)ⁿ`, the group of words in `n` anticommuting generators, a class over `ℚ/ℤ` that is nonzero
and vanishes on every proper subgroup first occurs in degree `2ⁿ − 2`, once
(`research/essential-classes/`: degree 2 at `n = 2`, 6 at `n = 3`, 14 at `n = 4`). Here that is
stated on bar cochains and proved, with the computation of the cohomology ring taken as cited
hypotheses (`def … : Prop`, never `axiom`).

**The argument.** Read a `ℚ/ℤ` class `f` of degree `d + 1` through its Bockstein: `δf` is
integral, and `δf mod 2` (`bock`) is a mod-2 class of degree `d + 2`, which reads as a homogeneous
polynomial `P` in `𝔽₂[x₁, …, xₙ]`. If `f` vanishes on the hyperplane `ker l_v`, then `P` restricts
to `0` there, so the linear form `l_v` divides `P` (`form_dvd_of_pullPoly`). Distinct nonzero
forms are non-associate irreducibles (`form_irreducible`, `form_not_dvd`), so their product
`L = ∏_{v ≠ 0} l_v`, of degree `2ⁿ − 1` (`totalDegree_L`), divides `P` (`L_dvd`). If `f` is not a
coboundary, `P ≠ 0`, so `d + 2 ≥ 2ⁿ − 1`.

**Cited** (each a `def … : Prop`, taken as a hypothesis where used):
* `QuillenPolynomial Θ` (Quillen 1971): mod-2 cohomology of `(ℤ/2)ᵐ` is the polynomial ring,
  naturally: a reading `Θ` of mod-2 bar cocycles as polynomials that is homogeneous of the
  cocycle's degree, additive, zero exactly on coboundaries, and turns restriction along
  `φ : V m' → V m` into the substitution `pullPoly φ`.
* `BocksteinExponentTwo` (Brown III; integral cohomology of `(ℤ/2)ᵐ` killed by `2`): a `ℚ/ℤ`
  cocycle whose `bock` is a mod-2 coboundary is a `ℚ/ℤ` coboundary.
* `SqOneImage Θ` (Steenrod–Epstein; with the above): every homogeneous polynomial of degree
  `≥ 2` killed by `Sq¹` (the derivation `xᵢ ↦ xᵢ²`) is the reading of some `bock f`. Used only
  for existence.

**Proved** (no hypothesis):
* the polynomial algebra: `form_irreducible`, `form_not_dvd`, `L_dvd`, `totalDegree_L`,
  `degree_bound` (nonzero and divisible by every nonzero form ⇒ degree `≥ 2ⁿ − 1`), `eq_L` (in
  degree `2ⁿ − 1` such a polynomial is `L`), `form_dvd_of_pullPoly` (zero on `ker l_v` ⇒ `l_v`
  divides), `pullPoly_L` (`L` is zero on every proper subgroup), `L_isHomogeneous`;
* `Sq1_L`: `Sq¹ L = L · Σ_{v ≠ 0} l_v = 0` for `n ≥ 2`, since `Sq¹ l = l²` and each coordinate is
  `1` on `2ⁿ⁻¹` words;
* the cochain half of the Bockstein: `dQ_dQ` (`δδ = 0`, from Mathlib's
  `groupCohomology.inhomogeneousCochains.d_comp_d`), `bock_cocycle`, `bock_coboundary` (the
  elementary direction), naturality `bock_pull`, `bock_sub`;
* at `n = 3`: `Sq1_y3`, `Sq¹ det[x; x²; x³] = L` (the seven forms), the polynomial whose class
  `Bridges.LadderSix` writes out as the cochain `ỹ/2`.

**Proved from the cited hypotheses:**
* `ladder_bound` (Quillen, exponent 2): nonzero, vanishing on every proper subgroup ⇒ degree
  `≥ 2ⁿ − 2`;
* `ladder_reading`: in degree `2ⁿ − 2` its Bockstein reads as `L`;
* `ladder_unique`: two such classes in degree `2ⁿ − 2` differ by a coboundary;
* `ladder_exists` (with `SqOneImage`): for every `n ≥ 2` there is one;
* `ladder_three`: at `n = 3` the degree is `≥ 6` and in degree `6` the Bockstein reads as
  `Sq¹ y`, `y = det[x; x²; x³]`; `Bridges.LadderSix` (kernel-checked, no hypothesis) gives the
  class itself, so the bound is attained there.

**Next:** the general cocycle written out. Its Bockstein reads as `L` (`ladder_exists`); the
candidate preimage is the determinant `det[x; x²; …; x^{2ⁿ⁻²}; x^{2ⁿ⁻¹−1}]` of `OPEN.md`, whose
`Sq¹` should be `L` for every `n ≥ 3` (at `n = 3` this is `Sq1_y3`). With it, `SqOneImage` is no
longer needed for existence.
-/

open MvPolynomial Finset

namespace ObeliskV6.Analysis.LadderBound

/-- Words in `n` generators. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- The polynomial ring `𝔽₂[x₁, …, xₙ]`. -/
abbrev R (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)

/-- The linear form `l_v = Σ vᵢ xᵢ`. -/
noncomputable def form {n : ℕ} (v : V n) : R n := ∑ i, v i • X i

/-- The nonzero words. -/
def nonzero (n : ℕ) : Finset (V n) := univ.filter (· ≠ 0)

/-- The product of all nonzero linear forms. -/
noncomputable def L (n : ℕ) : R n := ∏ v ∈ nonzero n, form v

/-- `Sq¹`: the derivation with `Sq¹ xᵢ = xᵢ²`. -/
noncomputable def Sq1 (n : ℕ) : Derivation (ZMod 2) (R n) (R n) :=
  MvPolynomial.mkDerivation (ZMod 2) (fun i => (X i : R n) ^ 2)

theorem coeff_form {n : ℕ} (v : V n) (i : Fin n) :
    (form v).coeff (Finsupp.single i 1) = v i := by
  classical
  simp [form, coeff_X, Finsupp.single_eq_single_iff]

theorem form_ne_zero {n : ℕ} {v : V n} (hv : v ≠ 0) : form v ≠ 0 := by
  intro h
  apply hv; funext i
  simpa [h] using (coeff_form v i).symm

theorem totalDegree_form_le {n : ℕ} (v : V n) : (form v).totalDegree ≤ 1 := by
  unfold form
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i _ => ?_
  exact (totalDegree_smul_le _ _).trans (by simp [totalDegree_X])

theorem totalDegree_form {n : ℕ} {v : V n} (hv : v ≠ 0) : (form v).totalDegree = 1 := by
  refine le_antisymm (totalDegree_form_le v) ?_
  by_contra h
  have h0 : (form v).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  apply hv; funext i
  have := coeff_form v i
  rw [h0, coeff_C, ite_eq_right_iff.2 fun h => absurd h (Finsupp.single_ne_zero.2 one_ne_zero).symm] at this
  exact this.symm


/-- A polynomial of total degree `0` that is nonzero is a unit. -/
theorem isUnit_of_totalDegree_zero {n : ℕ} {a : R n} (ha : a ≠ 0) (h : a.totalDegree = 0) :
    IsUnit a := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at ha ⊢
  have hc : a.coeff 0 ≠ 0 := fun h' => ha (by rw [h', C_0])
  exact (isUnit_iff_ne_zero.mpr hc).map C

/-- **A nonzero linear form is irreducible.** -/
theorem form_irreducible {n : ℕ} {v : V n} (hv : v ≠ 0) : Irreducible (form v) := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨u, hu⟩ := hu.exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have := totalDegree_mul_of_isDomain (form_ne_zero hv) hu0
    rw [hu, totalDegree_one, totalDegree_form hv] at this
    omega
  · have ha : a ≠ 0 := by rintro rfl; exact form_ne_zero hv (by simpa using hab)
    have hb : b ≠ 0 := by rintro rfl; exact form_ne_zero hv (by simpa using hab)
    have := totalDegree_mul_of_isDomain ha hb
    rw [← hab, totalDegree_form hv] at this
    rcases Nat.eq_zero_or_pos a.totalDegree with h | h
    · exact Or.inl (isUnit_of_totalDegree_zero ha h)
    · exact Or.inr (isUnit_of_totalDegree_zero hb (by omega))

/-- In `ZMod 2` a nonzero element is `1`. -/
theorem zmod2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

/-- **Distinct nonzero forms do not divide each other.** -/
theorem form_not_dvd {n : ℕ} {v w : V n} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) :
    ¬ form v ∣ form w := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by rintro rfl; exact form_ne_zero hw (by simpa using hq)
  have := totalDegree_mul_of_isDomain (form_ne_zero hv) hq0
  rw [← hq, totalDegree_form hv, totalDegree_form hw] at this
  have h0 : q.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  set c := q.coeff 0
  have hc : c ≠ 0 := fun h' => hq0 (by rw [h0, h', C_0])
  have hc1 : c = 1 := zmod2_eq_one hc
  rw [h0, hc1, C_1, mul_one] at hq
  exact hvw (funext fun i => by rw [← coeff_form v i, ← coeff_form w i, hq])

theorem form_isRelPrime {n : ℕ} {v w : V n} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) :
    IsRelPrime (form v) (form w) :=
  (form_irreducible hv).isRelPrime_iff_not_dvd.2 (form_not_dvd hv hw hvw)

/-- **Divisible by every nonzero form, so by their product `L`.** -/
theorem L_dvd {n : ℕ} {P : R n} (h : ∀ v : V n, v ≠ 0 → form v ∣ P) : L n ∣ P := by
  unfold L
  refine Finset.prod_dvd_of_isRelPrime ?_ fun v hv => h v (by simpa [nonzero] using hv)
  intro v hv w hw hvw
  exact form_isRelPrime (by simpa [nonzero] using hv) (by simpa [nonzero] using hw) hvw

theorem card_nonzero (n : ℕ) : (nonzero n).card = 2 ^ n - 1 := by
  classical
  have : nonzero n = univ.erase 0 := by ext v; simp [nonzero]
  rw [this, card_erase_of_mem (mem_univ _), card_univ]
  simp [V]

theorem L_ne_zero (n : ℕ) : L n ≠ 0 := by
  unfold L
  rw [Finset.prod_ne_zero_iff]
  intro v hv
  exact form_ne_zero (by simpa [nonzero] using hv)

theorem totalDegree_prod_forms {n : ℕ} (s : Finset (V n)) (hs : ∀ v ∈ s, v ≠ 0) :
    (∏ v ∈ s, form v).totalDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ v ∈ s, v ≠ 0 := fun v hv => hs v (mem_insert_of_mem hv)
    have hne : ∏ v ∈ s, form v ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v hv => form_ne_zero (hs' v hv)
    rw [prod_insert ha, totalDegree_mul_of_isDomain (form_ne_zero (hs a (mem_insert_self _ _))) hne,
      totalDegree_form (hs a (mem_insert_self _ _)), ih hs', card_insert_of_notMem ha]
    omega

/-- **`L` has degree `2ⁿ − 1`.** -/
theorem totalDegree_L (n : ℕ) : (L n).totalDegree = 2 ^ n - 1 := by
  rw [L, totalDegree_prod_forms _ (fun v hv => by simpa [nonzero] using hv), card_nonzero]

/-- **The degree bound.** A nonzero polynomial divisible by every nonzero linear form has
degree at least `2ⁿ − 1`. -/
theorem degree_bound {n : ℕ} {P : R n} (hP : P ≠ 0) (h : ∀ v : V n, v ≠ 0 → form v ∣ P) :
    2 ^ n - 1 ≤ P.totalDegree := by
  rw [← totalDegree_L]
  exact totalDegree_le_of_dvd_of_isDomain (L_dvd h) hP

/-- **In degree `2ⁿ − 1` there is one such polynomial**: a homogeneous polynomial of degree
`2ⁿ − 1` divisible by every nonzero form is `0` or `L`. -/
theorem eq_L {n k : ℕ} {P : R n} (hP : P ≠ 0) (hk : k = 2 ^ n - 1) (hhom : P.IsHomogeneous k)
    (h : ∀ v : V n, v ≠ 0 → form v ∣ P) : P = L n := by
  subst hk
  obtain ⟨q, hq⟩ := L_dvd h
  have hq0 : q ≠ 0 := by rintro rfl; exact hP (by simpa using hq)
  have := totalDegree_mul_of_isDomain (L_ne_zero n) hq0
  rw [← hq, hhom.totalDegree hP, totalDegree_L] at this
  have h0 : q.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  have hc : q.coeff 0 ≠ 0 := fun h' => hq0 (by rw [h0, h', C_0])
  rw [hq, h0, zmod2_eq_one hc, C_1, mul_one]


/-! ## `Sq¹` of the product of all forms -/

theorem Sq1_X {n : ℕ} (i : Fin n) : Sq1 n (X i) = X i ^ 2 := mkDerivation_X _ _ _

theorem form_sq {n : ℕ} (v : V n) : form v * form v = ∑ i, v i • (X i : R n) ^ 2 := by
  rw [← sq, form, sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_pow, ZMod.pow_card]

/-- `Sq¹ l = l²` for a linear form. -/
theorem Sq1_form {n : ℕ} (v : V n) : Sq1 n (form v) = form v * form v := by
  rw [form_sq, form, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.map_smul, Sq1_X]

/-- If `D l = l²` for each factor, `D (∏ l) = (∏ l) · Σ l`. -/
theorem Sq1_prod {n : ℕ} (s : Finset (V n)) :
    Sq1 n (∏ v ∈ s, form v) = (∏ v ∈ s, form v) * ∑ v ∈ s, form v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Derivation.leibniz, ih, Sq1_form, smul_eq_mul, smul_eq_mul]
    ring

/-- The `i`-th coordinate summed over all words is `0` once `n ≥ 2`. -/
theorem sum_coord {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∑ v : V n, v i = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  let g : V n → V n := fun v => Function.update v j (v j + 1)
  refine Finset.sum_involution (fun v _ => g v) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro v _
    simp only [g, Function.update_of_ne hj.symm]
    exact CharTwo.add_self_eq_zero _
  · intro v _ _ h
    have := congrFun h j
    simp [g] at this
  · intro v _
    funext k
    by_cases hk : k = j
    · subst hk; simp [g, add_assoc, CharTwo.add_self_eq_zero]
    · simp [g, Function.update_of_ne hk]

/-- **The sum of all linear forms is `0` for `n ≥ 2`.** -/
theorem sum_forms {n : ℕ} (hn : 2 ≤ n) : ∑ v ∈ nonzero n, form v = 0 := by
  classical
  have h0 : form (0 : V n) = 0 := by simp [form]
  have : ∑ v ∈ nonzero n, form v = ∑ v : V n, form v := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ≠ 0)]
    have : univ.filter (fun v : V n => ¬ v ≠ 0) = {0} := by ext v; simp
    rw [this, sum_singleton, h0, add_zero]; rfl
  rw [this]
  simp only [form]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_smul, sum_coord hn i, zero_smul]

/-- **`Sq¹ L = 0` for `n ≥ 2`**: the product of all nonzero forms is a `Sq¹`-cycle, so it is a
legitimate image of an integral class. -/
theorem Sq1_L {n : ℕ} (hn : 2 ≤ n) : Sq1 n (L n) = 0 := by
  rw [L, Sq1_prod, sum_forms hn, mul_zero]


/-! ## Restriction to a hyperplane, on polynomials -/

/-- The linear functional `y ↦ Σ vᵢ yᵢ`. -/
def lin {n : ℕ} (v : V n) (y : V n) : ZMod 2 := ∑ i, v i * y i

theorem lin_add {n : ℕ} (v y z : V n) : lin v (y + z) = lin v y + lin v z := by
  simp [lin, mul_add, sum_add_distrib]

/-- The projection onto the hyperplane `ker l_v` along the pivot `p`:
`y ↦ y + l_v(y) · e_p`. -/
def proj {n : ℕ} (v : V n) (p : Fin n) : V n →+ V n where
  toFun y := y + lin v y • Pi.single p 1
  map_zero' := by simp [lin]
  map_add' y z := by rw [lin_add, add_smul]; abel

theorem lin_single {n : ℕ} (v : V n) (p : Fin n) : lin v (Pi.single p 1) = v p := by
  classical
  simp [lin, Pi.single_apply]

theorem lin_proj {n : ℕ} {v : V n} {p : Fin n} (hp : v p = 1) (y : V n) :
    lin v (proj v p y) = 0 := by
  show lin v (y + lin v y • Pi.single p 1) = 0
  rw [lin_add]
  have : lin v (lin v y • Pi.single p 1) = lin v y * v p := by
    classical
    simp only [lin, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', mem_univ, ite_true]
    ring
  rw [this, hp, mul_one, CharTwo.add_self_eq_zero]

/-- The projection lands in a proper subgroup. -/
theorem proj_not_surjective {n : ℕ} {v : V n} {p : Fin n} (hp : v p = 1) :
    ¬ Function.Surjective (proj v p) := by
  intro h
  obtain ⟨y, hy⟩ := h (Pi.single p 1)
  have := lin_proj hp y
  rw [hy, lin_single, hp] at this
  exact one_ne_zero this

/-- The map of polynomial rings dual to a homomorphism `φ : V m → V n`:
`xᵢ ↦ Σⱼ φ(eⱼ)ᵢ xⱼ`, the coordinate function `xᵢ` composed with `φ`. -/
noncomputable def pullPoly {m n : ℕ} (φ : V m →+ V n) : R n →ₐ[ZMod 2] R m :=
  aeval fun i => ∑ j, φ (Pi.single j 1) i • (X j : R m)

theorem pullPoly_proj_X {n : ℕ} (v : V n) (p i : Fin n) :
    pullPoly (proj v p) (X i) = X i + (Pi.single (M := fun _ => ZMod 2) p 1 i) • form v := by
  classical
  simp only [pullPoly, aeval_X]
  have hφ : ∀ j, proj v p (Pi.single j 1) =
      (Pi.single j 1 : V n) + v j • (Pi.single p 1 : V n) := fun j => by
    show (Pi.single j 1 : V n) + lin v (Pi.single j 1) • Pi.single p 1 = _
    rw [lin_single]
  simp only [hφ, Pi.add_apply, Pi.smul_apply, add_smul, sum_add_distrib, form,
    Finset.smul_sum, smul_eq_mul]
  congr 1
  · simp [Pi.single_apply, ite_smul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul, smul_comm]

/-- **Zero on the hyperplane means divisible by its form.** If the pullback of `P` along the
projection onto `ker l_v` is `0`, then `l_v ∣ P`. -/
theorem form_dvd_of_pullPoly {n : ℕ} {v : V n} {p : Fin n} {P : R n}
    (h : pullPoly (proj v p) P = 0) : form v ∣ P := by
  let π := Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {form v})
  have hl : π (form v) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hcomp : π.comp (pullPoly (proj v p)) = π := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, pullPoly_proj_X, map_add, map_smul, hl, smul_zero, add_zero]
  have : π P = 0 := by rw [← hcomp, AlgHom.comp_apply, h, map_zero]
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)


/-! ## Cochains on `(ℤ/2)ⁿ` -/

/-- A `d`-cochain with values in `ℚ`, read modulo `ℤ`. -/
abbrev QCochain (n d : ℕ) := (Fin d → V n) → ℚ

/-- A mod-2 `d`-cochain. -/
abbrev BCochain (n d : ℕ) := (Fin d → V n) → ZMod 2

/-- The bar coboundary with trivial coefficients:
`δf(g₀, …, g_d) = f(g₁, …, g_d) + Σⱼ (−1)^{j+1} f(…, gⱼ + gⱼ₊₁, …)`, the last term (`j = d`)
being `(−1)^{d+1} f(g₀, …, g_{d−1})`. -/
def dQ {n d : ℕ} (f : QCochain n d) : QCochain n (d + 1) := fun g =>
  f (fun i => g i.succ) + ∑ j : Fin (d + 1), (-1 : ℚ) ^ (j.val + 1) * f (Fin.contractNth j (· + ·) g)

/-- The bar coboundary mod 2. -/
def dB {n d : ℕ} (c : BCochain n d) : BCochain n (d + 1) := fun g =>
  c (fun i => g i.succ) + ∑ j : Fin (d + 1), c (Fin.contractNth j (· + ·) g)

/-- A cocycle over `ℚ/ℤ`: its coboundary is integral. -/
def CocycleQ {n d : ℕ} (f : QCochain n d) : Prop := ∀ g, ∃ k : ℤ, dQ f g = k

/-- A coboundary over `ℚ/ℤ`: `f = δβ + k` with `k` integral. -/
def CoboundaryQ {n d : ℕ} (f : QCochain n (d + 1)) : Prop :=
  ∃ (β : QCochain n d) (k : (Fin (d + 1) → V n) → ℤ), ∀ g, f g = dQ β g + k g

/-- A mod-2 cocycle. -/
def CocycleB {n d : ℕ} (c : BCochain n d) : Prop := ∀ g, dB c g = 0

/-- A mod-2 coboundary. -/
def CoboundaryB {n d : ℕ} (c : BCochain n (d + 1)) : Prop := ∃ b : BCochain n d, ∀ g, c g = dB b g

/-- The Bockstein, read mod 2: `f ↦ δf mod 2`. For a cocycle over `ℚ/ℤ`, `δf` is integral, and
this is the image of `f` under `H^d(−; ℚ/ℤ) ≅ H^{d+1}(−; ℤ) → H^{d+1}(−; 𝔽₂)`. -/
noncomputable def bock {n d : ℕ} (f : QCochain n d) : BCochain n (d + 1) :=
  fun g => ((⌊dQ f g⌋ : ℤ) : ZMod 2)

/-- Restriction of a `ℚ/ℤ` cochain along a homomorphism. -/
def pullQ {m n d : ℕ} (φ : V m →+ V n) (f : QCochain n d) : QCochain m d := fun g => f (φ ∘ g)

/-- Restriction of a mod-2 cochain along a homomorphism. -/
def pullB {m n d : ℕ} (φ : V m →+ V n) (c : BCochain n d) : BCochain m d := fun g => c (φ ∘ g)

/-- **Seen by no proper subgroup**: the restriction along every homomorphism that is not onto is
a coboundary over `ℚ/ℤ`. (Every proper subgroup is the image of such a map, and every such map
lands in a proper subgroup.) -/
def VanishesOnProper {n d : ℕ} (f : QCochain n (d + 1)) : Prop :=
  ∀ (m : ℕ) (φ : V m →+ V n), ¬ Function.Surjective φ → CoboundaryQ (pullQ φ f)

theorem contractNth_comp {m n d : ℕ} (φ : V m →+ V n) (j : Fin (d + 1)) (g : Fin (d + 1) → V m) :
    Fin.contractNth j (· + ·) (φ ∘ g) = φ ∘ Fin.contractNth j (· + ·) g := by
  funext k
  simp only [Fin.contractNth, Function.comp_apply]
  split_ifs <;> simp [map_add]

theorem dQ_pull {m n d : ℕ} (φ : V m →+ V n) (f : QCochain n d) (g : Fin (d + 1) → V m) :
    dQ (pullQ φ f) g = dQ f (φ ∘ g) := by
  simp only [dQ, pullQ, contractNth_comp]
  rfl

theorem cocycleQ_pull {m n d : ℕ} (φ : V m →+ V n) {f : QCochain n d} (hf : CocycleQ f) :
    CocycleQ (pullQ φ f) := fun g => by rw [dQ_pull]; exact hf _

theorem bock_pull {m n d : ℕ} (φ : V m →+ V n) (f : QCochain n d) :
    bock (pullQ φ f) = pullB φ (bock f) := by
  funext g; simp only [bock, pullB, dQ_pull]

theorem dQ_sub {n d : ℕ} (f f' : QCochain n d) (g : Fin (d + 1) → V n) :
    dQ (f - f') g = dQ f g - dQ f' g := by
  simp only [dQ, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring

theorem cocycleQ_sub {n d : ℕ} {f f' : QCochain n d} (hf : CocycleQ f) (hf' : CocycleQ f') :
    CocycleQ (f - f') := fun g => by
  obtain ⟨k, hk⟩ := hf g; obtain ⟨k', hk'⟩ := hf' g
  exact ⟨k - k', by rw [dQ_sub, hk, hk']; push_cast; ring⟩

theorem bock_sub {n d : ℕ} {f f' : QCochain n d} (hf : CocycleQ f) (hf' : CocycleQ f') :
    bock (f - f') = bock f + bock f' := by
  funext g
  obtain ⟨k, hk⟩ := hf g; obtain ⟨k', hk'⟩ := hf' g
  have h : dQ (f - f') g = ((k - k' : ℤ) : ℚ) := by rw [dQ_sub, hk, hk']; push_cast; ring
  simp only [bock, Pi.add_apply, h, hk, hk', Int.floor_intCast]
  push_cast
  exact CharTwo.sub_eq_add _ _

/-! ## `δδ = 0`, and the elementary half of the Bockstein -/

/-- `dQ` is Mathlib's inhomogeneous coboundary for the trivial representation `ℚ` of
`Multiplicative (V n)`. -/
theorem dQ_eq {n d : ℕ} (f : QCochain n d) (g : Fin (d + 1) → V n) :
    dQ f g = (inhomogeneousCochains.d (Rep.trivial ℚ (Multiplicative (V n)) ℚ) d).hom
      (fun h => f (fun i => Multiplicative.toAdd (h i))) (fun i => Multiplicative.ofAdd (g i)) := by
  rw [inhomogeneousCochains.d_hom_apply]
  have hc : ∀ j : Fin (d + 1), (fun i => Multiplicative.toAdd
      (Fin.contractNth j (· * ·) (fun i => Multiplicative.ofAdd (g i)) i)) =
      Fin.contractNth j (· + ·) g := by
    intro j; funext k; simp only [Fin.contractNth]; split_ifs <;> rfl
  simp [dQ, hc]

/-- **`δδ = 0`** (from `groupCohomology.inhomogeneousCochains.d_comp_d`). -/
theorem dQ_dQ {n d : ℕ} (f : QCochain n d) (g : Fin (d + 2) → V n) : dQ (dQ f) g = 0 := by
  set A := Rep.trivial ℚ (Multiplicative (V n)) ℚ
  have h1 : (fun h : Fin (d + 1) → Multiplicative (V n) =>
      dQ f (fun i => Multiplicative.toAdd (h i))) =
      (inhomogeneousCochains.d A d).hom (fun h => f (fun i => Multiplicative.toAdd (h i))) := by
    funext h; rw [dQ_eq]; rfl
  rw [dQ_eq, h1]
  have := congrArg (fun φ => φ.hom (fun h : Fin d → Multiplicative (V n) =>
    f (fun i => Multiplicative.toAdd (h i)))) (groupCohomology.inhomogeneousCochains.d_comp_d d A)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at this
  rw [this]; rfl

/-- The bar coboundary of an integral cochain, over `ℤ`. -/
def dZ {n d : ℕ} (K : (Fin d → V n) → ℤ) (g : Fin (d + 1) → V n) : ℤ :=
  K (fun i => g i.succ) + ∑ j : Fin (d + 1), (-1 : ℤ) ^ (j.val + 1) * K (Fin.contractNth j (· + ·) g)

theorem dQ_cast {n d : ℕ} (K : (Fin d → V n) → ℤ) (g : Fin (d + 1) → V n) :
    dQ (fun x => (K x : ℚ)) g = dZ K g := by
  simp [dQ, dZ]

theorem dB_cast {n d : ℕ} (K : (Fin d → V n) → ℤ) (g : Fin (d + 1) → V n) :
    dB (fun x => (K x : ZMod 2)) g = dZ K g := by
  have h1 : (-1 : ZMod 2) = 1 := by decide
  simp [dB, dZ, h1]

theorem dQ_add {n d : ℕ} (f f' : QCochain n d) (g : Fin (d + 1) → V n) :
    dQ (f + f') g = dQ f g + dQ f' g := by
  simp only [dQ, Pi.add_apply, mul_add, sum_add_distrib]; ring

/-- The integral coboundary of a `ℚ/ℤ` cocycle. -/
theorem floor_dQ {n d : ℕ} {f : QCochain n d} (hf : CocycleQ f) :
    (fun x => ((⌊dQ f x⌋ : ℤ) : ℚ)) = dQ f := by
  funext x; obtain ⟨k, hk⟩ := hf x; rw [hk, Int.floor_intCast]

/-- **The Bockstein of a `ℚ/ℤ` cocycle is a mod-2 cocycle** (proved; `δδ = 0`). -/
theorem bock_cocycle {n d : ℕ} {f : QCochain n d} (hf : CocycleQ f) : CocycleB (bock f) := by
  intro g
  have h0 : (dZ (fun x => ⌊dQ f x⌋) g : ℚ) = 0 := by
    rw [← dQ_cast, floor_dQ hf, dQ_dQ]
  have : dZ (fun x => ⌊dQ f x⌋) g = 0 := by exact_mod_cast h0
  have hb : bock f = fun x => ((⌊dQ f x⌋ : ℤ) : ZMod 2) := rfl
  rw [hb, dB_cast, this, Int.cast_zero]

/-- **The Bockstein of a `ℚ/ℤ` coboundary is a mod-2 coboundary** (proved; `δδ = 0`). -/
theorem bock_coboundary {n d : ℕ} {f : QCochain n (d + 1)} (hf : CoboundaryQ f) :
    CoboundaryB (bock f) := by
  obtain ⟨β, k, hk⟩ := hf
  refine ⟨fun x => (k x : ZMod 2), fun g => ?_⟩
  have hfe : f = dQ β + fun x => (k x : ℚ) := funext hk
  have : dQ f g = dZ k g := by rw [hfe, dQ_add, dQ_dQ, zero_add, dQ_cast]
  simp only [bock, this, Int.floor_intCast, dB_cast]

/-! ## The cited input

A *reading* assigns to each mod-2 cochain on `(ℤ/2)ᵐ` a polynomial in `𝔽₂[x₁, …, x_m]`. -/

/-- A reading of mod-2 cochains as polynomials. -/
abbrev Reading := ∀ m k : ℕ, BCochain m k → R m

/-- **Cited (Quillen): the mod-2 cohomology of `(ℤ/2)ᵐ` is the polynomial ring on the degree-one
classes, naturally.**

D. Quillen, "The mod 2 cohomology rings of extra-special 2-groups and the spinor groups",
*Math. Ann.* 194 (1971), 197–212: for an elementary abelian 2-group `E`, `H*(E; 𝔽₂)` is the
symmetric algebra on `H¹(E; 𝔽₂) = Hom(E, 𝔽₂)`, naturally in `E`. (The statement is classical, by
the Künneth formula; the reference is given for the form used, not checked line by line against
a scan.)

Stated for a reading `Θ` of bar cocycles: a cocycle of degree `k` reads as a homogeneous
polynomial of degree `k`; the reading is additive on cocycles; a cocycle of positive degree reads
as `0` exactly when it is a coboundary; and restriction along `φ : V m' → V m` reads as the
substitution `xᵢ ↦ Σⱼ φ(eⱼ)ᵢ xⱼ` (`pullPoly`). -/
def QuillenPolynomial (Θ : Reading) : Prop :=
  (∀ m k (c : BCochain m k), CocycleB c → (Θ m k c).IsHomogeneous k) ∧
  (∀ m k (c c' : BCochain m k), CocycleB c → CocycleB c' → Θ m k (c + c') = Θ m k c + Θ m k c') ∧
  (∀ m k (c : BCochain m (k + 1)), CocycleB c → (Θ m (k + 1) c = 0 ↔ CoboundaryB c)) ∧
  (∀ m m' k (φ : V m' →+ V m) (c : BCochain m k), CocycleB c →
    Θ m' k (pullB φ c) = pullPoly φ (Θ m k c))

/-- **Cited (the integral cohomology of `(ℤ/2)ᵐ` has exponent 2): over `ℚ/ℤ`, a class is
determined by its Bockstein read mod 2.**

Two classical facts, composed. (1) For a finite group `G`, `H^{>0}(G; ℚ) = 0`, so the
connecting map of `0 → ℤ → ℚ → ℚ/ℤ → 0` is an isomorphism `H^d(G; ℚ/ℤ) ≅ H^{d+1}(G; ℤ)` for
`d ≥ 1` (K. S. Brown, *Cohomology of Groups*, GTM 87, Springer 1982, Ch. III). (2) For
`G = (ℤ/2)ᵐ`, `H^{>0}(G; ℤ)` is killed by `2` (Künneth formula for integral cohomology; e.g.
A. Adem and R. J. Milgram, *Cohomology of Finite Groups*, 2nd ed., Springer 2004), so reduction
mod 2 is injective on it: its kernel is the image of `·2` in `0 → ℤ → ℤ → 𝔽₂ → 0`. Section
numbers are not given: the statement was not copied from a scan.

Stated on cochains: for a `ℚ/ℤ` cocycle `f` of degree `d + 1 ≥ 1`, if `δf mod 2` (`bock`) is a
mod-2 coboundary then `f` is a `ℚ/ℤ` coboundary. The converse and the fact that `bock f` is a
mod-2 cocycle are proved here (`bock_coboundary`, `bock_cocycle`, from `δδ = 0`). -/
def BocksteinExponentTwo : Prop :=
  ∀ m d (f : QCochain m (d + 1)), CocycleQ f → CoboundaryB (bock f) → CoboundaryQ f

/-! ## The bound -/

section Bound

variable {Θ : Reading} (hQ : QuillenPolynomial Θ) (hB : BocksteinExponentTwo)
include hQ hB

/-- The reading of an essential class: nonzero, homogeneous of degree `d + 2`, and divisible by
every nonzero linear form. -/
theorem reading_essential {n d : ℕ} {f : QCochain n (d + 1)} (hf : CocycleQ f)
    (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) :
    Θ n (d + 2) (bock f) ≠ 0 ∧ (Θ n (d + 2) (bock f)).IsHomogeneous (d + 2) ∧
      ∀ v : V n, v ≠ 0 → form v ∣ Θ n (d + 2) (bock f) := by
  obtain ⟨hhom, -, hzero, hnat⟩ := hQ
  have hc : CocycleB (bock f) := bock_cocycle hf
  refine ⟨fun h => hnz (hB n d f hf ((hzero n (d + 1) _ hc).1 h)), hhom _ _ _ hc, ?_⟩
  intro v hv
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hp1 : v p = 1 := zmod2_eq_one hp
  have hf' := cocycleQ_pull (proj v p) hf
  have hcb : CoboundaryB (pullB (proj v p) (bock f)) := by
    rw [← bock_pull]
    exact bock_coboundary (hvan n (proj v p) (proj_not_surjective hp1))
  have hcc : CocycleB (pullB (proj v p) (bock f)) := by
    rw [← bock_pull]; exact bock_cocycle hf'
  have h0 := (hzero n (d + 1) _ hcc).2 hcb
  rw [hnat n n (d + 2) (proj v p) _ hc] at h0
  exact form_dvd_of_pullPoly h0

/-- **The `2ⁿ − 2` bound.** A class over `ℚ/ℤ` on `(ℤ/2)ⁿ` that is nonzero and vanishes on every
proper subgroup has degree at least `2ⁿ − 2`. -/
theorem ladder_bound {n d : ℕ} {f : QCochain n (d + 1)} (hf : CocycleQ f)
    (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) : 2 ^ n - 2 ≤ d + 1 := by
  obtain ⟨hP, hhom, hdiv⟩ := reading_essential hQ hB hf hvan hnz
  have := degree_bound hP hdiv
  rw [hhom.totalDegree hP] at this
  omega

/-- **In degree `2ⁿ − 2` the Bockstein of an essential class reads as `L`**, the product of the
`2ⁿ − 1` nonzero linear forms. -/
theorem ladder_reading {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) :
    Θ n (d + 2) (bock f) = L n := by
  obtain ⟨hP, hhom, hdiv⟩ := reading_essential hQ hB hf hvan hnz
  have h2 : d + 2 = 2 ^ n - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  exact eq_L hP h2 hhom hdiv

/-- **At most one essential class in degree `2ⁿ − 2`**: two of them differ by a coboundary. -/
theorem ladder_unique {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f f' : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f)
    (hf' : CocycleQ f') (hvan' : VanishesOnProper f') (hnz' : ¬ CoboundaryQ f') :
    CoboundaryQ (f - f') := by
  have hr := ladder_reading hQ hB hd hf hvan hnz
  have hr' := ladder_reading hQ hB hd hf' hvan' hnz'
  have hs := cocycleQ_sub hf hf'
  refine hB n d _ hs ((hQ.2.2.1 n (d + 1) _ (bock_cocycle hs)).1 ?_)
  rw [bock_sub hf hf', hQ.2.1 n (d + 2) _ _ (bock_cocycle hf) (bock_cocycle hf'), hr, hr',
    CharTwo.add_self_eq_zero]

end Bound

/-! ## Existence in degree `2ⁿ − 2` -/

theorem form_isHomogeneous {n : ℕ} (v : V n) : (form v).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  exact (isHomogeneous_X _ i).C_mul _

theorem L_isHomogeneous (n : ℕ) : (L n).IsHomogeneous (2 ^ n - 1) := by
  have := IsHomogeneous.prod (nonzero n) (fun v => form v) (fun _ => 1)
    (fun v _ => form_isHomogeneous v)
  simpa [card_nonzero, L] using this

theorem pullPoly_form {m n : ℕ} (φ : V m →+ V n) (v : V n) :
    pullPoly φ (form v) = ∑ j, lin v (φ (Pi.single j 1)) • (X j : R m) := by
  simp only [form, map_sum, map_smul, pullPoly, aeval_X, Finset.smul_sum, smul_smul, lin,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- A homomorphism that is not onto is killed by some nonzero form. -/
theorem exists_annihilator {m n : ℕ} (φ : V m →+ V n) (h : ¬ Function.Surjective φ) :
    ∃ v : V n, v ≠ 0 ∧ ∀ y, lin v (φ y) = 0 := by
  classical
  let ψ : V m →ₗ[ZMod 2] V n := φ.toZModLinearMap 2
  have hlt : LinearMap.range ψ < ⊤ :=
    lt_top_iff_ne_top.2 fun htop => h (LinearMap.range_eq_top.1 htop)
  obtain ⟨f, hf0, hle⟩ := (LinearMap.range ψ).exists_le_ker_of_lt_top hlt
  have hfv : ∀ x : V n, f x = lin (fun i => f (fun j => if i = j then 1 else 0)) x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x, lin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨fun i => f (fun j => if i = j then 1 else 0), fun hv => hf0 ?_, fun y => ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [hfv, hv]; simp [lin]
  · rw [← hfv]
    exact hle ⟨y, rfl⟩

/-- **`L` restricts to `0` on every proper subgroup.** -/
theorem pullPoly_L {m n : ℕ} (φ : V m →+ V n) (h : ¬ Function.Surjective φ) :
    pullPoly φ (L n) = 0 := by
  obtain ⟨v, hv, hann⟩ := exists_annihilator φ h
  rw [L, map_prod]
  refine Finset.prod_eq_zero (i := v) (by simpa [nonzero] using hv) ?_
  rw [pullPoly_form]
  simp [hann]

/-- **Cited (the image of the Bockstein is the `Sq¹`-cycles).** For `(ℤ/2)ᵐ`, a mod-2 class of
degree `≥ 2` is the reduction of an integral class exactly when `Sq¹` kills it, with `Sq¹` the
derivation `xᵢ ↦ xᵢ²` (Cartan formula); composed with `H^{d+1}(−; ℚ/ℤ) ≅ H^{d+2}(−; ℤ)`.
Sources: N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Ann. of Math. Studies 50
(1962) (`Sq¹` is the mod-2 Bockstein; Cartan formula); with `BocksteinExponentTwo` (reduction
is injective, so `ker β = ker ρβ = ker Sq¹`). Section numbers are not given.

Stated for a reading `Θ`: every homogeneous `Sq¹`-cycle of degree `d + 2` is the reading of the
Bockstein of some `ℚ/ℤ` cocycle of degree `d + 1`. Used only for existence (`ladder_exists`). -/
def SqOneImage (Θ : Reading) : Prop :=
  ∀ m d (P : R m), P.IsHomogeneous (d + 2) → Sq1 m P = 0 →
    ∃ f : QCochain m (d + 1), CocycleQ f ∧ Θ m (d + 2) (bock f) = P

/-- **Existence: for every `n ≥ 2` there is an essential class in degree `2ⁿ − 2`**, and its
Bockstein reads as `L`. With `ladder_bound` and `ladder_unique`: the first degree is `2ⁿ − 2`,
once. -/
theorem ladder_exists {Θ : Reading} (hQ : QuillenPolynomial Θ) (hB : BocksteinExponentTwo)
    (hS : SqOneImage Θ) {n d : ℕ} (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
    ∃ f : QCochain n (d + 1), CocycleQ f ∧ VanishesOnProper f ∧ ¬ CoboundaryQ f ∧
      Θ n (d + 2) (bock f) = L n := by
  obtain ⟨-, -, hzero, hnat⟩ := hQ
  have h2 : d + 2 = 2 ^ n - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have hhom : (L n).IsHomogeneous (d + 2) := by rw [h2]; exact L_isHomogeneous n
  obtain ⟨f, hf, hfL⟩ := hS n d (L n) hhom (Sq1_L hn)
  refine ⟨f, hf, fun m φ hφ => ?_, fun hcb => ?_, hfL⟩
  · refine hB m d _ (cocycleQ_pull φ hf) ?_
    rw [bock_pull]
    have hc : CocycleB (pullB φ (bock f)) := by rw [← bock_pull]; exact bock_cocycle (cocycleQ_pull φ hf)
    refine (hzero m (d + 1) _ hc).1 ?_
    rw [hnat n m (d + 2) φ _ (bock_cocycle hf), hfL, pullPoly_L φ hφ]
  · have := (hzero n (d + 1) _ (bock_cocycle hf)).2 (bock_coboundary hcb)
    rw [hfL] at this
    exact L_ne_zero n this

/-! ## `n = 3`, against `Bridges.LadderSix` -/

/-- `y = det[x; x²; x³] = Σ_σ x_{σ1} x_{σ2}² x_{σ3}³` (mod 2), the polynomial whose class
`Bridges.LadderSix` writes out as the cochain `yB` (same six permutations, `perms`). -/
noncomputable def y3 : R 3 :=
  X 0 * X 1 ^ 2 * X 2 ^ 3 + X 0 * X 2 ^ 2 * X 1 ^ 3 + X 1 * X 0 ^ 2 * X 2 ^ 3 +
    X 1 * X 2 ^ 2 * X 0 ^ 3 + X 2 * X 0 ^ 2 * X 1 ^ 3 + X 2 * X 1 ^ 2 * X 0 ^ 3

theorem nonzero_three : nonzero 3 =
    {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]} := by
  decide

/-- `L` at `n = 3`: the seven nonzero forms. -/
theorem L_three : L 3 = X 0 * X 1 * X 2 * (X 0 + X 1) * (X 0 + X 2) * (X 1 + X 2) *
    (X 0 + X 1 + X 2) := by
  rw [L, nonzero_three]
  simp [form, Fin.sum_univ_three]
  ring

/-- **`Sq¹ y = L` at `n = 3`**: `Sq¹ det[x; x²; x³] = det[x; x²; x⁴]` is the product of the
seven nonzero forms, the class `ladder_reading` names. -/
theorem Sq1_y3 : Sq1 3 y3 = L 3 := by
  rw [L_three]
  simp only [y3, map_add, Derivation.leibniz, Derivation.leibniz_pow, Sq1_X, smul_eq_mul,
    nsmul_eq_mul]
  rw [← sub_eq_zero]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, add_zero, sub_zero]

/-- **`n = 3`.** An essential class of three generators has degree at least `6`; in degree `6`
its Bockstein reads as `Sq¹ y`, `y = det[x; x²; x³]`. `Bridges.LadderSix` writes such a class out
(`ỹ/2`, kernel-checked cocycle, not a coboundary, zero on every proper subgroup), so the bound is
attained at `n = 3`. -/
theorem ladder_three {Θ : Reading} (hQ : QuillenPolynomial Θ) (hB : BocksteinExponentTwo)
    {d : ℕ} {f : QCochain 3 (d + 1)} (hf : CocycleQ f) (hvan : VanishesOnProper f)
    (hnz : ¬ CoboundaryQ f) :
    6 ≤ d + 1 ∧ (d + 1 = 6 → Θ 3 (d + 2) (bock f) = Sq1 3 y3) := by
  refine ⟨by simpa using ladder_bound hQ hB hf hvan hnz, fun hd => ?_⟩
  rw [Sq1_y3]
  exact ladder_reading hQ hB (by simpa using hd) hf hvan hnz

end ObeliskV6.Analysis.LadderBound
