import Mathlib
import ObeliskV6.Analysis.Information.AreaLawN
import ObeliskV6.Analysis.Information.StabiliserReduction

/-!
# End-to-end Pauli stabiliser reduction and area law for every number of cells

Mathlib (`ObeliskV6.Analysis.Information`). Joins `Analysis.Information.AreaLawN` (the symplectic
dimension identity `|A| − dim L_A = |Aᶜ| − dim L_{Aᶜ}` on `V n = Fin n → ZMod 2 × ZMod 2`) to
`Analysis.Information.StabiliserReduction` (`proj`, `proj_idem`, `trace_proj`, `reduce_proj`),
proving for **every** `n : ℕ` the two `n`-cell Pauli-word facts previously left as hypotheses above
three cells, together with constructive existence of a signed stabiliser homomorphism for every
isotropic subspace `L ≤ V n`:

1. `pauliWord_trace_eq_zero`: every nonzero `n`-cell Pauli word `v : V n` (`v ≠ 0`) has matrix
   trace `0` on `Fin n → Bool`, while `pauliWord n 0 = 1` has trace `2 ^ n`.
2. `partialTrace_pauliWord_mem` and `partialTrace_pauliWord_not_mem`: for every cut `A ⊆ Fin n`,
   the partial trace over `Aᶜ` sends `pauliWord n v` to `(2 : ℂ) ^ (Aᶜ).card • pauliSubWord A v`
   when `v ∈ AreaLawN.U n A`, and to `0` when `v ∉ AreaLawN.U n A`.
3. `stabiliser_proj_idem_trace` and `stabiliser_reduced_proj`: for any signed stabiliser
   representation of `L ≤ V n`, the group projector `P_L` is idempotent of trace
   `2 ^ n / |L|` (`= 1` when `L` is Lagrangian, `dim L = n`), and its partial trace onto `A` is
   `((2 : ℂ) ^ (Aᶜ).card * |L_A| / |L|) • P_{L_A}`, whose support projector `P_{L_A}` is idempotent
   of trace `2 ^ |A| / |L_A| = 2 ^ (|A| − dim L_A)`.
4. `isotropic_nonempty_signedStabiliser` and `lagrangian_cut_entropy_bits`: every isotropic
   subspace `L ≤ V n` admits an explicit signed stabiliser homomorphism
   `Multiplicative L →* Matrix (Fin n → Bool) (Fin n → Bool) ℂ` (built from a `ZMod 2`-basis of
   pairwise commuting Hermitian Pauli involutions), and for every Lagrangian `L` (`dim L = n`) the
   exponent `|A| − dim L_A` of the reduced flat support rank equals `|Aᶜ| − dim L_{Aᶜ}`.

**Reading:** `n`-cell complex tensor space `ℂ^{2ⁿ}` indexed by `Fin n → Bool`, with single-cell
Hermitian Pauli operators `I, X, Z, Y`.
-/

namespace ObeliskV6.Analysis.Information.PauliAreaLawN

open Matrix Complex
open ObeliskV6.Analysis.Information.AreaLawN
open ObeliskV6.Analysis.Information.StabiliserReduction

noncomputable section

/-! ## 1. Single-cell and `n`-cell Pauli word matrices -/

/-- Single-cell Hermitian Pauli matrix indexed by `(a, b) : ZMod 2 × ZMod 2`:
`(0, 0) ↦ I`, `(1, 0) ↦ X`, `(0, 1) ↦ Z`, `(1, 1) ↦ Y`. -/
def pauli1 (p : ZMod 2 × ZMod 2) : Matrix Bool Bool ℂ :=
  Matrix.of fun x y =>
    if p.1 = 0 then
      if p.2 = 0 then (if x = y then 1 else 0)
      else (if x = y then (if x then -1 else 1) else 0)
    else
      if p.2 = 0 then (if (!x) = y then 1 else 0)
      else (if (!x) = y then (if x then Complex.I else -Complex.I) else 0)

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl
private theorem zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
private theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide
private theorem zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

theorem pauli1_zero : pauli1 (0, 0) = (1 : Matrix Bool Bool ℂ) := by
  ext x y; cases x <;> cases y <;> rfl

theorem pauli1_zero' : pauli1 0 = (1 : Matrix Bool Bool ℂ) := pauli1_zero

theorem pauli1_trace_zero_iff (p : ZMod 2 × ZMod 2) :
    (pauli1 p).trace = if p = 0 then 2 else 0 := by
  rcases p with ⟨a, b⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num [pauli1, Matrix.trace, Matrix.diag, Fintype.sum_bool, Prod.mk_eq_zero,
      zmod2_one_ne_zero]

theorem pauli1_sq (p : ZMod 2 × ZMod 2) : pauli1 p * pauli1 p = 1 := by
  rcases p with ⟨a, b⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    (ext x y; cases x <;> cases y <;>
      norm_num [pauli1, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply,
        zmod2_one_ne_zero, Complex.I_mul_I])

/-- Single-cell phase `φ(p, q) ∈ {±1, ±i}` in `pauli1 p * pauli1 q = φ(p, q) • pauli1 (p + q)`. -/
def phase1 (p q : ZMod 2 × ZMod 2) : ℂ :=
  if p.1 = 0 then
    if p.2 = 0 then 1
    else if q.1 = 0 then 1
    else if q.2 = 0 then Complex.I else -Complex.I
  else if p.2 = 0 then
    if q.2 = 0 then 1
    else if q.1 = 0 then -Complex.I else Complex.I
  else
    if q.1 = 0 then (if q.2 = 0 then 1 else Complex.I)
    else (if q.2 = 0 then -Complex.I else 1)

theorem phase1_ne_zero (p q : ZMod 2 × ZMod 2) : phase1 p q ≠ 0 := by
  rcases p with ⟨a1, b1⟩
  rcases q with ⟨a2, b2⟩
  rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one a2 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;>
    norm_num [phase1, zmod2_one_ne_zero, Complex.I_ne_zero]

theorem phase1_zero_zero : phase1 0 0 = 1 := by simp [phase1]

theorem pauli1_mul (p q : ZMod 2 × ZMod 2) :
    pauli1 p * pauli1 q = phase1 p q • pauli1 (p + q) := by
  rcases p with ⟨a1, b1⟩
  rcases q with ⟨a2, b2⟩
  rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one a2 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;>
    (ext x y; cases x <;> cases y <;>
      (simp only [Prod.mk_add_mk, add_zero, zero_add, zmod2_one_add_one];
       norm_num [pauli1, phase1, zmod2_one_ne_zero, Matrix.mul_apply, Matrix.smul_apply,
         smul_eq_mul, Fintype.sum_bool, Complex.I_mul_I]))

theorem phase1_comm (p q : ZMod 2 × ZMod 2) :
    phase1 p q = ((-1 : ℂ) ^ (p.1 * q.2 + p.2 * q.1).val) * phase1 q p := by
  rcases p with ⟨a1, b1⟩
  rcases q with ⟨a2, b2⟩
  rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one a2 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b2 with rfl | rfl <;>
    (simp only [mul_zero, mul_one, add_zero, zero_add, zmod2_one_add_one,
       zmod2_val_zero, zmod2_val_one];
     norm_num [phase1, zmod2_one_ne_zero])

/-- The `n`-cell Pauli word matrix on `Fin n → Bool`. -/
def pauliWord (n : ℕ) (v : V n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun x y => ∏ i : Fin n, pauli1 (v i) (x i) (y i)

/-- The restricted Pauli word matrix on the cells of `A ⊆ Fin n`. -/
def pauliSubWord {n : ℕ} (A : Finset (Fin n)) (v : V n) :
    Matrix (A → Bool) (A → Bool) ℂ :=
  fun xA yA => ∏ i : A, pauli1 (v i.1) (xA i) (yA i)

theorem pauliWord_zero (n : ℕ) : pauliWord n 0 = 1 := by
  ext x y
  change (∏ i : Fin n, pauli1 0 (x i) (y i)) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y
  rw [pauli1_zero']
  by_cases h : x = y
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [Matrix.one_apply, h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem pauliSubWord_zero {n : ℕ} (A : Finset (Fin n)) : pauliSubWord A 0 = 1 := by
  ext xA yA
  change (∏ i : A, pauli1 0 (xA i) (yA i)) = (1 : Matrix (A → Bool) (A → Bool) ℂ) xA yA
  rw [pauli1_zero']
  by_cases h : xA = yA
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [Matrix.one_apply, h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ## 2. Trace and partial trace of `n`-cell Pauli words -/

theorem pauliWord_trace_prod (n : ℕ) (v : V n) :
    (pauliWord n v).trace = ∏ i : Fin n, (pauli1 (v i)).trace := by
  change (∑ x : Fin n → Bool, ∏ i : Fin n, pauli1 (v i) (x i) (x i)) =
    ∏ i : Fin n, ∑ b : Bool, pauli1 (v i) b b
  exact (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => pauli1 (v i) b b)).symm

/-- **Fact 1 (all `n`):** every nonzero `n`-cell Pauli word is traceless. -/
theorem pauliWord_trace_eq_zero {n : ℕ} {v : V n} (hv : v ≠ 0) :
    (pauliWord n v).trace = 0 := by
  rw [pauliWord_trace_prod]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pauli1_trace_zero_iff, hi'])

theorem pauliSubWord_trace_prod {n : ℕ} (A : Finset (Fin n)) (v : V n) :
    (pauliSubWord A v).trace = ∏ i : A, (pauli1 (v i.1)).trace := by
  change (∑ xA : A → Bool, ∏ i : A, pauli1 (v i.1) (xA i) (xA i)) =
    ∏ i : A, ∑ b : Bool, pauli1 (v i.1) b b
  exact (Fintype.prod_sum (fun (i : A) (b : Bool) => pauli1 (v i.1) b b)).symm

theorem pauliSubWord_trace_eq_zero {n : ℕ} (A : Finset (Fin n)) {v : V n}
    (hvA : v ∈ U n A) (hv : v ≠ 0) :
    (pauliSubWord A v).trace = 0 := by
  rw [pauliSubWord_trace_prod]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  have hiA : i ∈ A := by
    by_contra hnot
    exact hi' (hvA i hnot)
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, hiA⟩) (by simp [pauli1_trace_zero_iff, hi'])

/-- Merging configurations on `A` and `Aᶜ` into a configuration on `Fin n`. -/
def merge {n : ℕ} (A : Finset (Fin n)) (xA : A → Bool) (xB : (Aᶜ : Finset (Fin n)) → Bool) :
    Fin n → Bool :=
  fun i => if h : i ∈ A then xA ⟨i, h⟩ else xB ⟨i, Finset.mem_compl.mpr h⟩

/-- Partial trace over `Aᶜ`, as a `ℂ`-linear map onto matrices on `A → Bool`. -/
def partialTrace (n : ℕ) (A : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (A → Bool) (A → Bool) ℂ where
  toFun M := Matrix.of fun xA yA => ∑ xB : (Aᶜ : Finset (Fin n)) → Bool, M (merge A xA xB) (merge A yA xB)
  map_add' M N := by ext xA yA; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext xA yA; simp [Finset.mul_sum]

theorem prod_fin_split {n : ℕ} (A : Finset (Fin n)) (f : Fin n → ℂ) :
    (∏ i : Fin n, f i) = (∏ i : A, f i.1) * (∏ j : (Aᶜ : Finset (Fin n)), f j.1) := by
  have hunion : (Finset.univ : Finset (Fin n)) = A ∪ Aᶜ := by ext i; simp
  rw [hunion, Finset.prod_union disjoint_compl_right,
    ← Finset.prod_coe_sort A, ← Finset.prod_coe_sort Aᶜ]

theorem partialTrace_pauliWord_factor (n : ℕ) (A : Finset (Fin n)) (v : V n) :
    partialTrace n A (pauliWord n v) =
      (∏ j : (Aᶜ : Finset (Fin n)), (pauli1 (v j.1)).trace) • pauliSubWord A v := by
  ext xA yA
  change (∑ xB : (Aᶜ : Finset (Fin n)) → Bool,
      ∏ i : Fin n, pauli1 (v i) (merge A xA xB i) (merge A yA xB i)) =
    (∏ j : (Aᶜ : Finset (Fin n)), ∑ b : Bool, pauli1 (v j.1) b b) *
      (∏ i : A, pauli1 (v i.1) (xA i) (yA i))
  have hterm : ∀ xB : (Aᶜ : Finset (Fin n)) → Bool,
      (∏ i : Fin n, pauli1 (v i) (merge A xA xB i) (merge A yA xB i)) =
        (∏ i : A, pauli1 (v i.1) (xA i) (yA i)) *
          (∏ j : (Aᶜ : Finset (Fin n)), pauli1 (v j.1) (xB j) (xB j)) := by
    intro xB
    rw [prod_fin_split A]
    congr 1
    · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_; simp [merge, hi]
    · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
      have hnot : j ∉ A := Finset.mem_compl.mp hj
      simp [merge, hnot]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← (Fintype.prod_sum (fun (j : (Aᶜ : Finset (Fin n))) (b : Bool) => pauli1 (v j.1) b b)),
    mul_comm]

/-- **Fact 2a (all `n`):** for `v ∈ U n A`, the partial trace over `Aᶜ` scales `pauliSubWord A v`
by `2 ^ |Aᶜ|`. -/
theorem partialTrace_pauliWord_mem (n : ℕ) (A : Finset (Fin n)) {v : V n} (hv : v ∈ U n A) :
    partialTrace n A (pauliWord n v) = ((2 : ℂ) ^ (Aᶜ).card) • pauliSubWord A v := by
  rw [partialTrace_pauliWord_factor]
  congr 1
  have h2 : ∀ j : (Aᶜ : Finset (Fin n)), (pauli1 (v j.1)).trace = 2 := by
    intro ⟨j, hj⟩
    have hj0 : v j = 0 := hv j (Finset.mem_compl.mp hj)
    simp [pauli1_trace_zero_iff, hj0]
  simp [h2]

/-- **Fact 2b (all `n`):** for `v ∉ U n A`, the partial trace over `Aᶜ` vanishes. -/
theorem partialTrace_pauliWord_not_mem (n : ℕ) (A : Finset (Fin n)) {v : V n} (hv : v ∉ U n A) :
    partialTrace n A (pauliWord n v) = 0 := by
  rw [partialTrace_pauliWord_factor]
  have hex : ∃ j, j ∉ A ∧ v j ≠ 0 := by
    by_contra h
    apply hv
    intro j hjA
    by_contra hj0
    exact h ⟨j, hjA, hj0⟩
  obtain ⟨j, hjA, hj0⟩ := hex
  have hprod : (∏ k : (Aᶜ : Finset (Fin n)), (pauli1 (v k.1)).trace) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j, Finset.mem_compl.mpr hjA⟩) ?_
    simp [pauli1_trace_zero_iff, hj0]
  rw [hprod, zero_smul]

/-! ## 3. Multiplication, commutation, and end-to-end reduction on `Multiplicative L` -/

theorem pauliWord_mul (n : ℕ) (v w : V n) :
    pauliWord n v * pauliWord n w = (∏ i : Fin n, phase1 (v i) (w i)) • pauliWord n (v + w) := by
  ext x z
  change (∑ y : Fin n → Bool,
      (∏ i : Fin n, pauli1 (v i) (x i) (y i)) * (∏ i : Fin n, pauli1 (w i) (y i) (z i))) =
    (∏ i : Fin n, phase1 (v i) (w i)) * (∏ i : Fin n, pauli1 ((v + w) i) (x i) (z i))
  simp_rw [← Finset.prod_mul_distrib]
  rw [← (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => pauli1 (v i) (x i) b * pauli1 (w i) b (z i)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm := congr_fun (congr_fun (pauli1_mul (v i) (w i)) (x i)) (z i)
  simpa [Matrix.mul_apply] using hm

theorem pauliSubWord_mul {n : ℕ} (A : Finset (Fin n)) (v w : V n) :
    pauliSubWord A v * pauliSubWord A w =
      (∏ i : A, phase1 (v i.1) (w i.1)) • pauliSubWord A (v + w) := by
  ext xA zA
  change (∑ yA : A → Bool,
      (∏ i : A, pauli1 (v i.1) (xA i) (yA i)) * (∏ i : A, pauli1 (w i.1) (yA i) (zA i))) =
    (∏ i : A, phase1 (v i.1) (w i.1)) * (∏ i : A, pauli1 ((v + w) i.1) (xA i) (zA i))
  simp_rw [← Finset.prod_mul_distrib]
  rw [← (Fintype.prod_sum (fun (i : A) (b : Bool) => pauli1 (v i.1) (xA i) b * pauli1 (w i.1) b (zA i)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm := congr_fun (congr_fun (pauli1_mul (v i.1) (w i.1)) (xA i)) (zA i)
  simpa [Matrix.mul_apply] using hm

theorem pauliWord_sq (n : ℕ) (v : V n) : pauliWord n v * pauliWord n v = 1 := by
  ext x z
  change (∑ y : Fin n → Bool,
      (∏ i : Fin n, pauli1 (v i) (x i) (y i)) * (∏ i : Fin n, pauli1 (v i) (y i) (z i))) =
    (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x z
  simp_rw [← Finset.prod_mul_distrib]
  rw [← (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => pauli1 (v i) (x i) b * pauli1 (v i) b (z i)))]
  have h1 : ∀ i : Fin n, (∑ b : Bool, pauli1 (v i) (x i) b * pauli1 (v i) b (z i)) =
      (1 : Matrix Bool Bool ℂ) (x i) (z i) := by
    intro i
    have hm := congr_fun (congr_fun (pauli1_sq (v i)) (x i)) (z i)
    simpa [Matrix.mul_apply] using hm
  simp_rw [h1]
  have h0 := congr_fun (congr_fun (pauliWord_zero n) x) z
  change (∏ i : Fin n, pauli1 0 (x i) (z i)) = _ at h0
  rwa [pauli1_zero'] at h0

theorem pauliWord_ne_zero (n : ℕ) (v : V n) : pauliWord n v ≠ 0 := by
  intro h0
  have hsq := pauliWord_sq n v
  rw [h0, zero_mul] at hsq
  have h1 : (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (fun _ => false) (fun _ => false) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (fun _ => false) (fun _ => false) :=
    congr_fun (congr_fun hsq _) _
  simp at h1

theorem pauliWord_comm_of_omega_eq_zero {n : ℕ} {v w : V n} (hω : omega n v w = 0) :
    pauliWord n v * pauliWord n w = pauliWord n w * pauliWord n v := by
  rw [pauliWord_mul, pauliWord_mul, add_comm v w]
  congr 1
  have hph : (∏ i : Fin n, phase1 (v i) (w i)) =
      (∏ i : Fin n, (-1 : ℂ) ^ ((v i).1 * (w i).2 + (v i).2 * (w i).1).val) *
        (∏ i : Fin n, phase1 (w i) (v i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => phase1_comm (v i) (w i)
  rw [hph, Finset.prod_pow_eq_pow_sum]
  have hdvd : 2 ∣ ∑ i : Fin n, ((v i).1 * (w i).2 + (v i).2 * (w i).1).val := by
    have hcast : ((∑ i : Fin n, ((v i).1 * (w i).2 + (v i).2 * (w i).1).val : ℕ) : ZMod 2) =
        omega n v w := by
      rw [omega_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hω] at hcast
    exact (ZMod.natCast_eq_zero_iff _ 2).mp hcast
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, pow_mul, neg_one_sq, one_pow, one_mul]

/-- A signed stabiliser homomorphism on `Multiplicative L` (`L ≤ V n`): each `g` acts by a nonzero
scalar `sign g` times `pauliWord n (toAdd g)`. -/
structure SignedStabiliser (n : ℕ) (L : Submodule (ZMod 2) (V n)) where
  rep : Multiplicative L →* Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  sign : L → ℂ
  sign_ne_zero : ∀ x : L, sign x ≠ 0
  rep_eq : ∀ g : Multiplicative L,
    rep g = sign (Multiplicative.toAdd g) • pauliWord n (Multiplicative.toAdd g).1

theorem SignedStabiliser.sign_zero {n : ℕ} {L : Submodule (ZMod 2) (V n)}
    (S : SignedStabiliser n L) : S.sign 0 = 1 := by
  have h1 : S.rep 1 = 1 := map_one S.rep
  rw [S.rep_eq 1] at h1
  change S.sign 0 • pauliWord n 0 = 1 at h1
  rw [pauliWord_zero] at h1
  have hentry := congr_fun (congr_fun h1 (fun _ => false)) (fun _ => false)
  simpa using hentry

theorem SignedStabiliser.sign_mul {n : ℕ} {L : Submodule (ZMod 2) (V n)}
    (S : SignedStabiliser n L) (x y : L) :
    S.sign (x + y) = S.sign x * S.sign y * ∏ i : Fin n, phase1 (x.1 i) (y.1 i) := by
  have hm := map_mul S.rep (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  rw [← ofAdd_add] at hm
  simp only [S.rep_eq, toAdd_ofAdd, Submodule.coe_add] at hm
  rw [smul_mul_smul_comm, pauliWord_mul, smul_smul] at hm
  have hdiff : (S.sign (x + y) - S.sign x * S.sign y * ∏ i : Fin n, phase1 (x.1 i) (y.1 i)) •
      pauliWord n (x.1 + y.1) = 0 := by
    rw [sub_smul, hm, sub_self]
  rcases smul_eq_zero.mp hdiff with hz | hmat
  · exact sub_eq_zero.mp hz
  · exact False.elim (pauliWord_ne_zero n _ hmat)

/-- The subgroup of `Multiplicative L` consisting of words supported on `A`. -/
def subGroupOn {n : ℕ} (L : Submodule (ZMod 2) (V n)) (A : Finset (Fin n)) :
    Subgroup (Multiplicative L) where
  carrier := {g | (Multiplicative.toAdd g).1 ∈ U n A}
  mul_mem' := fun {g h} hg hh => by
    change ((Multiplicative.toAdd g + Multiplicative.toAdd h : L) : V n) ∈ U n A
    exact (U n A).add_mem hg hh
  one_mem' := (U n A).zero_mem
  inv_mem' := fun {g} hg => by
    change (-(Multiplicative.toAdd g) : L).1 ∈ U n A
    exact (U n A).neg_mem hg

/-- Restricted signed stabiliser homomorphism on `A → Bool` for `subGroupOn L A`. -/
def subRepOn {n : ℕ} {L : Submodule (ZMod 2) (V n)} (S : SignedStabiliser n L)
    (A : Finset (Fin n)) :
    subGroupOn L A →* Matrix (A → Bool) (A → Bool) ℂ where
  toFun h := S.sign (Multiplicative.toAdd h.1) • pauliSubWord A (Multiplicative.toAdd h.1).1
  map_one' := by
    change S.sign 0 • pauliSubWord A 0 = 1
    rw [S.sign_zero, one_smul, pauliSubWord_zero]
  map_mul' h1 h2 := by
    have hA1 : (Multiplicative.toAdd h1.1).1 ∈ U n A := h1.2
    have hA2 : (Multiplicative.toAdd h2.1).1 ∈ U n A := h2.2
    change S.sign (Multiplicative.toAdd h1.1 + Multiplicative.toAdd h2.1) •
        pauliSubWord A ((Multiplicative.toAdd h1.1).1 + (Multiplicative.toAdd h2.1).1) =
      (S.sign (Multiplicative.toAdd h1.1) • pauliSubWord A (Multiplicative.toAdd h1.1).1) *
        (S.sign (Multiplicative.toAdd h2.1) • pauliSubWord A (Multiplicative.toAdd h2.1).1)
    rw [smul_mul_smul_comm, pauliSubWord_mul, smul_smul, S.sign_mul]
    congr 1
    rw [prod_fin_split A]
    have hcompl : (∏ j : (Aᶜ : Finset (Fin n)),
        phase1 ((Multiplicative.toAdd h1.1).1 j.1) ((Multiplicative.toAdd h2.1).1 j.1)) = 1 := by
      refine Finset.prod_eq_one fun ⟨j, hj⟩ _ => ?_
      have hnot : j ∉ A := Finset.mem_compl.mp hj
      rw [hA1 j hnot, hA2 j hnot, phase1_zero_zero]
    rw [hcompl, mul_one]

/-- **All-`n` global projector theorem:** `proj S.rep` is idempotent of trace `2^n / |L|`. -/
theorem stabiliser_proj_idem_trace {n : ℕ} {L : Submodule (ZMod 2) (V n)}
    [Fintype L] (S : SignedStabiliser n L) :
    proj S.rep * proj S.rep = proj S.rep ∧
      (proj S.rep).trace = ((2 : ℂ) ^ n) / (Fintype.card L : ℂ) := by
  refine ⟨proj_idem S.rep, ?_⟩
  have htr : ∀ g : Multiplicative L, g ≠ 1 → (S.rep g).trace = 0 := by
    intro g hg
    rw [S.rep_eq, trace_smul]
    have hne : (Multiplicative.toAdd g).1 ≠ 0 := by
      intro h0
      apply hg
      exact Multiplicative.toAdd.injective (Subtype.ext h0)
    rw [pauliWord_trace_eq_zero hne, smul_zero]
  rw [trace_proj S.rep htr]
  have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
    simp [Fintype.card_pi]
  have hL : Fintype.card (Multiplicative L) = Fintype.card L :=
    Fintype.card_congr Multiplicative.toAdd
  rw [hcard, hL]

/-- **All-`n` end-to-end stabiliser reduction:** the partial trace of `proj S.rep` over `Aᶜ` is
`((2 : ℂ) ^ |Aᶜ| * |L_A| / |L|) • proj (subRepOn S A)`, with `proj (subRepOn S A)` idempotent of
trace `2 ^ |A| / |L_A|`. -/
theorem stabiliser_reduced_proj {n : ℕ} {L : Submodule (ZMod 2) (V n)}
    [Fintype L] (S : SignedStabiliser n L) (A : Finset (Fin n))
    [Fintype (subGroupOn L A)] :
    partialTrace n A (proj S.rep) =
      (((2 : ℂ) ^ (Aᶜ).card) * (Fintype.card (subGroupOn L A) : ℂ) /
        (Fintype.card L : ℂ)) • proj (subRepOn S A) ∧
    proj (subRepOn S A) * proj (subRepOn S A) = proj (subRepOn S A) ∧
    (proj (subRepOn S A)).trace =
      ((2 : ℂ) ^ A.card) / (Fintype.card (subGroupOn L A) : ℂ) := by
  have hin : ∀ h : subGroupOn L A,
      partialTrace n A (S.rep h) = ((2 : ℂ) ^ (Aᶜ).card) • subRepOn S A h := by
    intro h
    rw [S.rep_eq, map_smul, partialTrace_pauliWord_mem n A h.2, smul_comm]
    rfl
  have hout : ∀ g : Multiplicative L, g ∉ subGroupOn L A → partialTrace n A (S.rep g) = 0 := by
    intro g hg
    rw [S.rep_eq, map_smul, partialTrace_pauliWord_not_mem n A hg, smul_zero]
  have hred := reduce_proj S.rep (subGroupOn L A) (subRepOn S A) (partialTrace n A)
    ((2 : ℂ) ^ (Aᶜ).card) hin hout
  have htrA : ∀ h : subGroupOn L A, h ≠ 1 → (subRepOn S A h).trace = 0 := by
    intro h hh
    change (S.sign (Multiplicative.toAdd h.1) • pauliSubWord A (Multiplicative.toAdd h.1).1).trace = 0
    rw [trace_smul]
    have hne : (Multiplicative.toAdd h.1).1 ≠ 0 := by
      intro h0
      apply hh
      apply Subtype.ext
      exact Multiplicative.toAdd.injective (Subtype.ext h0)
    rw [pauliSubWord_trace_eq_zero A h.2 hne, smul_zero]
  have htraceA := trace_proj (subRepOn S A) htrA
  have hcardA : (Fintype.card (A → Bool) : ℂ) = (2 : ℂ) ^ A.card := by
    simp [Fintype.card_pi]
  rw [hcardA] at htraceA
  have hL : Fintype.card (Multiplicative L) = Fintype.card L :=
    Fintype.card_congr Multiplicative.toAdd
  rw [hL] at hred
  exact ⟨hred, proj_idem (subRepOn S A), htraceA⟩

/-! ## 4. Constructive existence of `SignedStabiliser` for every isotropic subspace `L` -/

lemma zmod2_bit_mul {R : Type*} [Monoid R] {M : R} (hM : M * M = 1) (a b : ZMod 2) :
    (if a = 1 then M else 1) * (if b = 1 then M else 1) = (if a + b = 1 then M else 1) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp only [zmod2_zero_ne_one, add_zero, zero_add, zmod2_one_add_one, ↓reduceIte,
      mul_one, one_mul, hM]

def foldCommBasis {n : ℕ} : ∀ (d : ℕ), (Fin d → V n) → (Fin d → ZMod 2) →
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _, _ => 1
  | d + 1, f, c =>
      (if c 0 = 1 then pauliWord n (f 0) else 1) *
        foldCommBasis d (f ∘ Fin.succ) (c ∘ Fin.succ)

lemma commute_foldCommBasis {n : ℕ} (u : V n) :
    ∀ (d : ℕ) (f : Fin d → V n) (c : Fin d → ZMod 2),
      (∀ k : Fin d, omega n u (f k) = 0) →
      Commute (pauliWord n u) (foldCommBasis d f c)
  | 0, _, _, _ => Commute.one_right _
  | d + 1, f, c, hω => by
      unfold foldCommBasis
      apply Commute.mul_right
      · by_cases hc : c 0 = 1
        · simp only [hc, ↓reduceIte]; exact pauliWord_comm_of_omega_eq_zero (hω 0)
        · simp only [hc, ↓reduceIte]; exact Commute.one_right _
      · exact commute_foldCommBasis u d (f ∘ Fin.succ) (c ∘ Fin.succ) (fun k => hω k.succ)

lemma foldCommBasis_zero {n : ℕ} :
    ∀ (d : ℕ) (f : Fin d → V n), foldCommBasis d f 0 = 1
  | 0, _ => rfl
  | d + 1, f => by
      simp [foldCommBasis, foldCommBasis_zero d (f ∘ Fin.succ)]

lemma foldCommBasis_add {n : ℕ} :
    ∀ (d : ℕ) (f : Fin d → V n) (c1 c2 : Fin d → ZMod 2),
      (∀ j k : Fin d, omega n (f j) (f k) = 0) →
      foldCommBasis d f (c1 + c2) = foldCommBasis d f c1 * foldCommBasis d f c2
  | 0, _, _, _, _ => by simp [foldCommBasis]
  | d + 1, f, c1, c2, hω => by
      simp only [foldCommBasis, Pi.add_apply]
      have hcomp_add : ((c1 + c2) ∘ Fin.succ) = (c1 ∘ Fin.succ) + (c2 ∘ Fin.succ) := rfl
      rw [hcomp_add, foldCommBasis_add d (f ∘ Fin.succ) (c1 ∘ Fin.succ) (c2 ∘ Fin.succ)
        (fun j k => hω j.succ k.succ)]
      have hcomm : Commute (if c2 0 = 1 then pauliWord n (f 0) else 1)
          (foldCommBasis d (f ∘ Fin.succ) (c1 ∘ Fin.succ)) := by
        by_cases hc : c2 0 = 1
        · simp only [hc, ↓reduceIte]
          exact commute_foldCommBasis (f 0) d (f ∘ Fin.succ) (c1 ∘ Fin.succ) (fun k => hω 0 k.succ)
        · simp only [hc, ↓reduceIte]; exact Commute.one_left _
      calc (if c1 0 + c2 0 = 1 then pauliWord n (f 0) else 1) *
            (foldCommBasis d (f ∘ Fin.succ) (c1 ∘ Fin.succ) *
              foldCommBasis d (f ∘ Fin.succ) (c2 ∘ Fin.succ))
          = ((if c1 0 = 1 then pauliWord n (f 0) else 1) *
              (if c2 0 = 1 then pauliWord n (f 0) else 1)) *
            (foldCommBasis d (f ∘ Fin.succ) (c1 ∘ Fin.succ) *
              foldCommBasis d (f ∘ Fin.succ) (c2 ∘ Fin.succ)) := by
              rw [zmod2_bit_mul (pauliWord_sq n (f 0))]
        _ = (if c1 0 = 1 then pauliWord n (f 0) else 1) *
            ((if c2 0 = 1 then pauliWord n (f 0) else 1) *
              foldCommBasis d (f ∘ Fin.succ) (c1 ∘ Fin.succ)) *
            foldCommBasis d (f ∘ Fin.succ) (c2 ∘ Fin.succ) := by
              simp only [mul_assoc]
        _ = ((if c1 0 = 1 then pauliWord n (f 0) else 1) *
              foldCommBasis d (f ∘ Fin.succ) (c1 ∘ Fin.succ)) *
            ((if c2 0 = 1 then pauliWord n (f 0) else 1) *
              foldCommBasis d (f ∘ Fin.succ) (c2 ∘ Fin.succ)) := by
              rw [hcomm.eq]; simp only [mul_assoc]

lemma foldCommBasis_word {n : ℕ} :
    ∀ (d : ℕ) (f : Fin d → V n) (c : Fin d → ZMod 2),
      ∃ s : ℂ, s ≠ 0 ∧ foldCommBasis d f c = s • pauliWord n (∑ k : Fin d, c k • f k)
  | 0, _, _ => ⟨1, one_ne_zero, by simp [foldCommBasis, pauliWord_zero]⟩
  | d + 1, f, c => by
      obtain ⟨s, hs, ih⟩ := foldCommBasis_word d (f ∘ Fin.succ) (c ∘ Fin.succ)
      rw [Fin.sum_univ_succ]
      unfold foldCommBasis
      rw [ih]
      by_cases hc : c 0 = 1
      · simp only [hc, ↓reduceIte, one_smul, mul_smul_comm, pauliWord_mul, smul_smul]
        refine ⟨s * ∏ i : Fin n, phase1 (f 0 i) ((∑ x : Fin d, c x.succ • f x.succ) i), ?_, rfl⟩
        exact mul_ne_zero hs (Finset.prod_ne_zero_iff.mpr fun i _ => phase1_ne_zero _ _)
      · have hc0 : c 0 = 0 := by
          rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
          · exact h0
          · exact False.elim (hc h1)
        simp only [hc0, zmod2_zero_ne_one, ↓reduceIte, zero_smul, zero_add, one_mul]
        exact ⟨s, hs, rfl⟩

/-- **Non-vacuity for every `n` and every isotropic `L`:** every isotropic subspace `L ≤ V n`
admits a `SignedStabiliser n L` homomorphism over `ℂ`. -/
theorem isotropic_nonempty_signedStabiliser (n : ℕ) (L : Submodule (ZMod 2) (V n))
    (hiso : ∀ v ∈ L, ∀ w ∈ L, omega n v w = 0) :
    Nonempty (SignedStabiliser n L) := by
  classical
  let d := Module.finrank (ZMod 2) L
  let b := Module.finBasis (ZMod 2) L
  let f : Fin d → V n := fun k => (b k).1
  let coord : L →ₗ[ZMod 2] (Fin d → ZMod 2) := b.equivFun.toLinearMap
  have hω : ∀ j k : Fin d, omega n (f j) (f k) = 0 :=
    fun j k => hiso (b j).1 (b j).2 (b k).1 (b k).2
  have hsum : ∀ x : L, (∑ k : Fin d, coord x k • f k) = x.1 := by
    intro x
    have hx := b.sum_equivFun x
    have hcoe := congr_arg L.subtype hx
    rw [map_sum] at hcoe
    exact (Finset.sum_congr rfl fun k _ => rfl).trans hcoe
  have hex : ∀ x : L, ∃ s : ℂ, s ≠ 0 ∧ foldCommBasis d f (coord x) = s • pauliWord n x.1 := by
    intro x
    obtain ⟨s, hs, heq⟩ := foldCommBasis_word d f (coord x)
    rw [hsum x] at heq
    exact ⟨s, hs, heq⟩
  choose s hs heq using hex
  refine ⟨{
    rep := {
      toFun := fun g => foldCommBasis d f (coord (Multiplicative.toAdd g))
      map_one' := by
        change foldCommBasis d f (coord 0) = 1
        rw [map_zero, foldCommBasis_zero]
      map_mul' := fun g1 g2 => by
        change foldCommBasis d f (coord (Multiplicative.toAdd g1 + Multiplicative.toAdd g2)) = _
        rw [map_add, foldCommBasis_add d f _ _ hω]
    }
    sign := s
    sign_ne_zero := hs
    rep_eq := fun g => heq (Multiplicative.toAdd g)
  }⟩

/-- **Equal cut ranks for every Lagrangian `L` (all `n`):** combining `AreaLawN.area_law` with
`isotropic_nonempty_signedStabiliser`, every Lagrangian `L` (`dim L = n`) has a signed stabiliser
state whose reduced support exponents `(A.card : ℤ) − finrank L_A` and
`((Aᶜ).card : ℤ) − finrank L_{Aᶜ}` coincide across every cut `A ⊆ Fin n`. -/
theorem lagrangian_cut_entropy_bits (n : ℕ) (L : Submodule (ZMod 2) (V n))
    (hiso : ∀ v ∈ L, ∀ w ∈ L, omega n v w = 0)
    (hdim : Module.finrank (ZMod 2) L = n) (A : Finset (Fin n)) :
    Nonempty (SignedStabiliser n L) ∧
      ((A.card : ℤ) - Module.finrank (ZMod 2) ↥(L ⊓ U n A)) =
        (((Aᶜ : Finset (Fin n)).card : ℤ) -
          Module.finrank (ZMod 2) ↥(L ⊓ U n (Aᶜ))) :=
  ⟨isotropic_nonempty_signedStabiliser n L hiso, AreaLawN.area_law hiso hdim A⟩

end

end ObeliskV6.Analysis.Information.PauliAreaLawN
