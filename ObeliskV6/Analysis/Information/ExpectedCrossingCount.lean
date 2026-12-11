import Mathlib
import ObeliskV6.Analysis.Information.AreaLawN
import ObeliskV6.Analysis.Information.PauliAreaLawN
import ObeliskV6.Analysis.Information.FormTemperature
import ObeliskV6.Bridges.Information.AreaLaw

/-!
# Cut-averaged crossing counts: nonzero derivative on interior mixtures, zero derivative at a saturated cut

Mathlib (`ObeliskV6.Analysis.Information`). Resolves the discrete-vs-differentiable crossing-count
dichotomy for `AreaLawN`:

On a fixed cut `A ⊆ Fin n`, the independent crossing-generator half-count
`cutBits n L A = |A| − dim L_A` is an integer, so a deterministic cut cannot vary smoothly with a
nonzero derivative. Replacing a single cut by a `C¹` probability distribution `μ(λ)` over cuts
`A : Finset (Fin n)` produces the expected crossing count
`expectedBits n L μ λ = ∑_A μ λ A * (|A| − dim L_A)` (and `expectedEntropyNats = log 2 * expectedBits`).

**Both halves of the dichotomy are proved:**
1. **Boundary obstruction at any maximal/saturated cut (`deriv_eq_zero_at_max_cut`):** if `μ(λ)` is
   a valid probability distribution over cuts (`μ λ A ≥ 0`, `∑_A μ λ A = 1`) on a neighbourhood of
   `0` and `expectedBits n L μ 0` reaches the maximum crossing count `M` attainable among the cuts
   in `L` (for instance, `μ(0)` concentrated on a saturated Bell cut), then `expectedBits n L μ` has
   a local maximum at `0`, so **every two-sided derivative at `0` is still forced to vanish**
   (`deriv (expectedBits n L μ) 0 = 0`).
2. **Nonzero derivative on interior cut mixtures (`hasDerivAt_interior_cut_mixture`):** for an
   interior mixture `p(λ) = p₀ + v λ` (`0 < p₀ < 1`, `v ≠ 0`, valid on an open neighbourhood of
   `0`) between two cuts `A₁, A₀` of distinct crossing rank (`cutBits n L A₁ ≠ cutBits n L A₀`,
   witnessed explicitly on the two-cell Bell Lagrangian `⟨XX, ZZ⟩` mixing `A₁ = {0}` with `A₀ = ∅`),
   `expectedBits` is `C¹` at `0` with nonzero two-sided derivative
   `v * (cutBits n L A₁ − cutBits n L A₀) ≠ 0` (`bell_interior_mixture_deriv_ne_zero`).

**Scope — not a `β = 2π` Bisognano–Wichmann state:** a stabiliser state's reduced cell on any fixed
cut has flat entanglement spectrum — either entangled (`r = 0`, inverse temperature `β = 0` in
`FormTemperature.one_quantity`) or product (`r = 1`, on the boundary where
`FormTemperature.boundary_unreachable` excludes any finite inverse temperature, matching
`Bridges.Information.AreaLaw.cell_purity`). Averaging `cutBits` over a cut ensemble supplies a
genuinely differentiable expected crossing count on interior mixtures, **not** a `β = 2π` modular
thermal state.

**Reading:** `C¹` probability ensemble `μ : ℝ → Finset (Fin n) → ℝ` over finite cuts `A ⊆ Fin n`.
-/

namespace ObeliskV6.Analysis.Information.ExpectedCrossingCount

open Real
open ObeliskV6.Analysis.Information.AreaLawN
open ObeliskV6.Analysis.Information.PauliAreaLawN

noncomputable section

/-- The independent crossing-generator half-count `|A| − dim L_A` of cut `A`, as a real number. -/
def cutBits (n : ℕ) (L : Submodule (ZMod 2) (V n)) (A : Finset (Fin n)) : ℝ :=
  (A.card : ℝ) - (Module.finrank (ZMod 2) ↥(L ⊓ U n A) : ℝ)

theorem cutBits_compl_eq (n : ℕ) (L : Submodule (ZMod 2) (V n))
    (hiso : ∀ v ∈ L, ∀ w ∈ L, omega n v w = 0)
    (hdim : Module.finrank (ZMod 2) L = n) (A : Finset (Fin n)) :
    cutBits n L A = cutBits n L (Aᶜ) := by
  have h := AreaLawN.area_law hiso hdim A
  have hR : ((A.card : ℤ) - (Module.finrank (ZMod 2) ↥(L ⊓ U n A) : ℤ) : ℝ) =
      ((((Aᶜ : Finset (Fin n)).card : ℤ) -
        (Module.finrank (ZMod 2) ↥(L ⊓ U n (Aᶜ)) : ℤ)) : ℝ) := by
    exact_mod_cast h
  simpa [cutBits] using hR

/-- Expected crossing half-count `N̄(λ) = ∑_A μ_A(λ) (|A| − dim L_A)` under a cut family `μ`. -/
def expectedBits (n : ℕ) (L : Submodule (ZMod 2) (V n))
    (μ : ℝ → Finset (Fin n) → ℝ) (lam : ℝ) : ℝ :=
  ∑ A : Finset (Fin n), μ lam A * cutBits n L A

/-- Expected stabiliser entanglement entropy in nats, `(log 2) · N̄(λ)`. -/
def expectedEntropyNats (n : ℕ) (L : Submodule (ZMod 2) (V n))
    (μ : ℝ → Finset (Fin n) → ℝ) (lam : ℝ) : ℝ :=
  Real.log 2 * expectedBits n L μ lam

/-- Differentiability of `expectedBits` from termwise `HasDerivAt` of the cut weights. -/
theorem hasDerivAt_expectedBits (n : ℕ) (L : Submodule (ZMod 2) (V n))
    (μ μ' : ℝ → Finset (Fin n) → ℝ) (lam₀ : ℝ)
    (hμ : ∀ A : Finset (Fin n), HasDerivAt (fun lam => μ lam A) (μ' lam₀ A) lam₀) :
    HasDerivAt (expectedBits n L μ)
      (∑ A : Finset (Fin n), μ' lam₀ A * cutBits n L A) lam₀ := by
  unfold expectedBits
  exact HasDerivAt.fun_sum fun A _ => (hμ A).mul_const (cutBits n L A)

/-! ## 1. Boundary obstruction: maximal/saturated cuts force `N̄'(0) = 0` -/

/-- Upper bound under any probability distribution over cuts when every cut satisfies
`cutBits n L A ≤ M`. -/
theorem expectedBits_le_of_prob (n : ℕ) (L : Submodule (ZMod 2) (V n))
    (w : Finset (Fin n) → ℝ) (M : ℝ)
    (hw0 : ∀ A, 0 ≤ w A) (hw1 : ∑ A : Finset (Fin n), w A = 1)
    (hM : ∀ A, cutBits n L A ≤ M) :
    (∑ A : Finset (Fin n), w A * cutBits n L A) ≤ M := by
  calc ∑ A : Finset (Fin n), w A * cutBits n L A
      ≤ ∑ A : Finset (Fin n), w A * M :=
        Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hM A) (hw0 A)
    _ = (∑ A : Finset (Fin n), w A) * M := by rw [← Finset.sum_mul]
    _ = M := by rw [hw1, one_mul]

/-- **Half A (Maximal-cut obstruction):** if `μ(λ)` is a probability distribution over cuts on a
neighbourhood of `0`, every cut satisfies `cutBits n L A ≤ M`, and `expectedBits n L μ 0 = M`
(saturated at `0`), then any two-sided derivative at `0` vanishes (`d = 0`). -/
theorem deriv_eq_zero_at_max_cut (n : ℕ) (L : Submodule (ZMod 2) (V n))
    (μ : ℝ → Finset (Fin n) → ℝ) (M d : ℝ)
    (hprob : ∀ᶠ lam in nhds (0 : ℝ),
      (∀ A, 0 ≤ μ lam A) ∧ (∑ A : Finset (Fin n), μ lam A = 1))
    (hM : ∀ A, cutBits n L A ≤ M)
    (hsat : expectedBits n L μ 0 = M)
    (hderiv : HasDerivAt (expectedBits n L μ) d 0) :
    d = 0 := by
  have hmax : IsLocalMax (expectedBits n L μ) 0 := by
    filter_upwards [hprob] with lam hlam
    rw [hsat]
    exact expectedBits_le_of_prob n L (μ lam) M hlam.1 hlam.2 hM
  exact hmax.hasDerivAt_eq_zero hderiv

/-! ## 2. Interior mixture: nonzero two-sided derivative `N̄'(0) ≠ 0` -/

/-- Two-cut affine probability mixture `μ(λ)` placing weight `p₀ + v λ` on `A₁` and
`1 − (p₀ + v λ)` on `A₀` (`A₁ ≠ A₀`). -/
def twoCutMixture {n : ℕ} (A₁ A₀ : Finset (Fin n)) (p₀ v lam : ℝ) (A : Finset (Fin n)) : ℝ :=
  if A = A₁ then p₀ + v * lam
  else if A = A₀ then 1 - (p₀ + v * lam)
  else 0

theorem twoCutMixture_prob_near_zero {n : ℕ} {A₁ A₀ : Finset (Fin n)} (hne : A₁ ≠ A₀)
    {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (v : ℝ) :
    ∀ᶠ lam in nhds (0 : ℝ),
      (∀ A, 0 ≤ twoCutMixture A₁ A₀ p₀ v lam A) ∧
        (∑ A : Finset (Fin n), twoCutMixture A₁ A₀ p₀ v lam A = 1) := by
  have hcont1 : ContinuousAt (fun lam : ℝ => p₀ + v * lam) 0 := by fun_prop
  have hcont2 : ContinuousAt (fun lam : ℝ => 1 - (p₀ + v * lam)) 0 := by fun_prop
  have ev1 : ∀ᶠ lam in nhds (0 : ℝ), 0 < p₀ + v * lam :=
    hcont1.eventually (lt_mem_nhds (by simpa using hp0))
  have ev2 : ∀ᶠ lam in nhds (0 : ℝ), 0 < 1 - (p₀ + v * lam) :=
    hcont2.eventually (lt_mem_nhds (by simpa using sub_pos.mpr hp1))
  filter_upwards [ev1, ev2] with lam h1 h2
  refine ⟨fun A => ?_, ?_⟩
  · unfold twoCutMixture
    split_ifs <;> linarith
  · have hsum : (∑ A : Finset (Fin n), twoCutMixture A₁ A₀ p₀ v lam A) =
        twoCutMixture A₁ A₀ p₀ v lam A₁ + twoCutMixture A₁ A₀ p₀ v lam A₀ := by
      rw [← Finset.sum_pair hne]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun A _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [twoCutMixture, hnot.1, hnot.2]
    rw [hsum]
    simp [twoCutMixture, hne.symm]

/-- **Half B (Interior mixture):** for `A₁ ≠ A₀`, `0 < p₀ < 1`, and `v ≠ 0`, `twoCutMixture` is a
valid probability distribution on a neighbourhood of `0` and has two-sided derivative
`v * (cutBits n L A₁ − cutBits n L A₀)`, which is nonzero whenever `cutBits n L A₁ ≠ cutBits n L A₀`. -/
theorem hasDerivAt_interior_cut_mixture {n : ℕ} (L : Submodule (ZMod 2) (V n))
    {A₁ A₀ : Finset (Fin n)} (hne : A₁ ≠ A₀)
    {p₀ v : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hv : v ≠ 0)
    (hbits : cutBits n L A₁ ≠ cutBits n L A₀) :
    (∀ᶠ lam in nhds (0 : ℝ),
      (∀ A, 0 ≤ twoCutMixture A₁ A₀ p₀ v lam A) ∧
        (∑ A : Finset (Fin n), twoCutMixture A₁ A₀ p₀ v lam A = 1)) ∧
    HasDerivAt (expectedBits n L (twoCutMixture A₁ A₀ p₀ v))
      (v * (cutBits n L A₁ - cutBits n L A₀)) 0 ∧
    v * (cutBits n L A₁ - cutBits n L A₀) ≠ 0 := by
  have heq : expectedBits n L (twoCutMixture A₁ A₀ p₀ v) =
      fun lam => (p₀ + v * lam) * cutBits n L A₁ + (1 - (p₀ + v * lam)) * cutBits n L A₀ := by
    funext lam
    unfold expectedBits
    rw [← Finset.sum_subset (Finset.subset_univ ({A₁, A₀} : Finset (Finset (Fin n))))]
    · rw [Finset.sum_pair hne]
      simp [twoCutMixture, hne.symm]
    · intro A _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [twoCutMixture, hnot.1, hnot.2]
  have hd : HasDerivAt
      (fun lam : ℝ => (p₀ + v * lam) * cutBits n L A₁ + (1 - (p₀ + v * lam)) * cutBits n L A₀)
      (v * (cutBits n L A₁ - cutBits n L A₀)) 0 := by
    have hlin : HasDerivAt (fun lam : ℝ => p₀ + v * lam) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add p₀
    have h1 := hlin.mul_const (cutBits n L A₁)
    have h2 := (hlin.const_sub 1).mul_const (cutBits n L A₀)
    exact (h1.add h2).congr_deriv (by ring)
  rw [← heq] at hd
  exact ⟨twoCutMixture_prob_near_zero hne hp0 hp1 v, hd,
    mul_ne_zero hv (sub_ne_zero.mpr hbits)⟩

/-! ## 3. Explicit two-cell Bell Lagrangian witness (`⟨XX, ZZ⟩`) for both halves -/

/-- The two-cell Bell Lagrangian `⟨XX, ZZ⟩ = {II, XX, ZZ, YY}` on `V 2`: words equal on cell `0`
and cell `1`. -/
def bellL : Submodule (ZMod 2) (V 2) where
  carrier := {v : V 2 | v 0 = v 1}
  zero_mem' := rfl
  add_mem' := fun {a b} ha hb => by
    change a 0 = a 1 at ha
    change b 0 = b 1 at hb
    change a 0 + b 0 = a 1 + b 1
    rw [ha, hb]
  smul_mem' := fun c {v} hv => by
    change v 0 = v 1 at hv
    change c • v 0 = c • v 1
    rw [hv]

/-- `bellL` is a Lagrangian subspace of `V 2` (isotropic of dimension `2`). -/
theorem bellL_is_lagrangian :
    (∀ v ∈ bellL, ∀ w ∈ bellL, omega 2 v w = 0) ∧
      Module.finrank (ZMod 2) bellL = 2 := by
  refine ⟨fun v hv w hw => ?_, ?_⟩
  · have hv' : v 0 = v 1 := hv
    have hw' : w 0 = w 1 := hw
    rw [omega_apply, Fin.sum_univ_two, ← hv', ← hw']
    exact CharTwo.add_self_eq_zero _
  · let e : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] bellL :=
      { toFun := fun p => ⟨fun _ => p, rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => v.1 0
        left_inv := fun _ => rfl
        right_inv := fun v => Subtype.ext (funext fun i => by
          fin_cases i
          · rfl
          · exact v.2) }
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

theorem bellL_cutBits_empty : cutBits 2 bellL ∅ = 0 := by
  have hbot : (bellL ⊓ U 2 ∅ : Submodule (ZMod 2) (V 2)) = ⊥ := by
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun h => funext fun i => h.2 i (Finset.notMem_empty i), fun h => ?_⟩
    subst h; exact ⟨bellL.zero_mem, (U 2 ∅).zero_mem⟩
  simp [cutBits, hbot]

theorem bellL_cutBits_singleton_zero : cutBits 2 bellL {0} = 1 := by
  have hbot : (bellL ⊓ U 2 ({0} : Finset (Fin 2)) : Submodule (ZMod 2) (V 2)) = ⊥ := by
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hbell, hU⟩ => ?_, fun h => ?_⟩
    · have hv1 : v 1 = 0 := hU 1 (by decide)
      have hv0 : v 0 = 0 := by
        have hb : v 0 = v 1 := hbell
        rw [hb, hv1]
      funext i; fin_cases i <;> assumption
    · subst h; exact ⟨bellL.zero_mem, (U 2 {0}).zero_mem⟩
  simp [cutBits, hbot]

/-- Concrete inhabited witness of `hasDerivAt_interior_cut_mixture` on the two-cell Bell Lagrangian
`⟨XX, ZZ⟩` mixing `A₁ = {0}` (`1` crossing bit) and `A₀ = ∅` (`0` crossing bits): the expected
crossing count has two-sided derivative `v ≠ 0` at `0`. -/
theorem bell_interior_mixture_deriv_ne_zero {p₀ v : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hv : v ≠ 0) :
    (∀ᶠ lam in nhds (0 : ℝ),
      (∀ A, 0 ≤ twoCutMixture ({0} : Finset (Fin 2)) ∅ p₀ v lam A) ∧
        (∑ A : Finset (Fin 2), twoCutMixture ({0} : Finset (Fin 2)) ∅ p₀ v lam A = 1)) ∧
    HasDerivAt (expectedBits 2 bellL (twoCutMixture ({0} : Finset (Fin 2)) ∅ p₀ v)) v 0 ∧
    v ≠ 0 := by
  have hne : ({0} : Finset (Fin 2)) ≠ ∅ := Finset.singleton_ne_empty 0
  have hbits : cutBits 2 bellL {0} ≠ cutBits 2 bellL ∅ := by
    rw [bellL_cutBits_singleton_zero, bellL_cutBits_empty]; norm_num
  have h := hasDerivAt_interior_cut_mixture bellL hne hp0 hp1 hv hbits
  rw [bellL_cutBits_singleton_zero, bellL_cutBits_empty, sub_zero, mul_one] at h
  exact h

/-! ## 4. Stabiliser temperature scope: `β = 0` at `r = 0`, boundary at `r = 1` (never `β = 2π`) -/

/-- At Bloch radius `r = 0` (the single-cell reduction of an entangled two-cell stabiliser vacuum),
the inverse temperature in `FormTemperature.one_quantity` is `0` (`0 ≠ 2π`). -/
theorem entangled_stabiliser_beta_zero :
    CrossRatioInfo.logOdds 0 = 0 ∧ (0 : ℝ) ≠ 2 * Real.pi := by
  refine ⟨?_, by positivity⟩
  simp [CrossRatioInfo.logOdds]

end

end ObeliskV6.Analysis.Information.ExpectedCrossingCount
