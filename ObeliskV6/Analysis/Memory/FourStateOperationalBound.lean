import Mathlib
import ObeliskV6.Analysis.Memory.FourStatePolygon
import ObeliskV6.Analysis.Memory.CommonFaceGram
import ObeliskV6.Analysis.Memory.CommonMemoryFour
import ObeliskV6.Analysis.Memory.PairNeedsFour
import ObeliskV6.Analysis.Information.MemoryContact

/-!
# Four states, operationally: the hidden-state minimum, the 56-number record, and the Gram contact

Mathlib, over `ℝ` (and `ℂ` for the contact side). Joins `FourStatePolygon` to the four-state
results of `PairNeedsFour` / `CommonMemoryFour`, and `CommonFaceGram` to
`Information.MemoryContact`.

**Unrestricted hidden-state models.** `RealizesN n G p` is an `n`-state hidden Markov realisation
of the response-plane gates `G a` holding the preparations `p i`: response points `W` (first row
`1`), column-stochastic tables `T a` with `W T_a = G_a W`, and every preparation a mixture of the
states. Nothing else is asked: no invariant (stationary) measure, no bound on the means, no
nondegeneracy of `W`. `RealizesN 4` is `FourStatePolygon.Realizes4` (`realizesN_four`), and
`realizesN_iff_polygonN` is the invariant polygon form for every `n`.

**Proved.**
* `spans_of_holds`: a realisation holding the diamond `(±l, 0), (0, ±l)` (`l ≠ 0`) has response rows
  with no left kernel. So `n ≥ 3` (`three_le_of_holds`), and at `n = 3` the response matrix is
  invertible (`det_ne_zero_of_holds`).
* `three_bound`: an unrestricted three-state realisation of the pair `a S₀, b S₁` holding the
  diamond forces `a⁻² + b⁻² ≥ 4`: the sharp bound of `CommonMemory.common_memory_bound`, with its
  invertibility hypothesis now derived from the preparations.
* `least_hidden_states`: for `0 < a, b ≤ 1`, `0 < l ≤ 1/2`, four states always realise the pair
  (the axis square of `CommonMemoryFour`), three exactly on the cone `a⁻² + b⁻² ≥ 4`, and two or
  fewer never. `minimum_off_cone_unrestricted`: off the cone every realisation has at least four
  hidden states, and four is attained. `no_invariant_triangle` / `invariant_square`: the same in
  polygon form, the obstruction of `PairNeedsFour` lifted to every hidden model.
* `record_eq_gates`: for any realisation the record `W T_w P` of a word is the gate word applied to
  the preparation response points, so two hidden models of the same gates and preparations have
  the same record on every word (`record_determined`), with no invariant measure.
* `square_closure`: the axis-square model with the diamond preparations meets the hypotheses of
  `FourStatePolygon.closure` (`det P = −l²`, `rank (W P) = 3`); so any four-state linear model with
  invertible preparations that matches its `56` length-≤2 probabilities matches it on every word,
  and its record is the gate word on the diamond (`square_record_all`).

**The Gram contact.** `reflQ a ω` is the real `2 × 2` matrix of `v ↦ a ω v̄` on `v = x + iz`
(`reflQ_apply`), the damped reflections of `MemoryContact`. `gateU a`, `gateV b` are the lifts of
`reflQ a 1`, `reflQ b i` (`gateU_eq`, `gateV_eq`).
* `gram_of_model`: for any three-state model, with `W` invertible, column-stochastic `U, V`,
  `W U = Ĝ_L W` and `W V = Ĝ_M W`, the quotient pairing of `CommonFaceGram` on the tables read on
  functions is the pairing of the plane gates: `⟪quot Uᵀ, quot Vᵀ⟫ = ⟪L, M⟫`. It does not depend on
  the model.
* `pair_gram`: for the contact pair, `Gram_q = a² [[1, Re ω], [Re ω, 1]]` and the memory invariant
  `𝓘 = 2a²(1 + Re ω)` of `MemoryContact` is `Gram₁₁ + 2 Gram₁₂ + Gram₂₂ = q(A + B)`
  (`invariant_eq_gram`, `model_invariant_eq_gram`).
* `contact_gram`: at index-placement contact, `q(A + B) = 2 + 2 Re ρ` for the contact rotation `ρ`.
* `model_common_face`: a three-state model of the contact pair with `a²(1 − |Re ω|) ≥ g` has the
  common face of `CommonFaceGram.common_face_of_gram`.
* `symmetric_ladder`: at `a = b` the pair of `PairNeedsFour` is the contact pair at `ω = i` with
  `𝓘 = 2a²`; three states exist exactly when `𝓘 ≤ 4 cos²(π/3)` and four always, where
  `𝓘 ≤ 4 cos²(π/4)`.
-/

namespace ObeliskV6.Analysis.Memory.FourStateOperationalBound

open Matrix
open ObeliskV6.Analysis.Memory.CommonMemory
open ObeliskV6.Analysis.Memory.CommonMemorySuff
open ObeliskV6.Analysis.Memory.CommonMemoryFour
open ObeliskV6.Analysis.Memory.FourStatePolygon

noncomputable section

/-! ## 1. Unrestricted hidden-state realisations -/

/-- An `n`-state hidden Markov realisation of the gates `G a` holding the preparations `p i`. No
invariant measure is assumed. -/
def RealizesN (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*} (p : ι → Fin 3 → ℝ) :
    Prop :=
  ∃ (W : Matrix (Fin 3) (Fin n) ℝ) (T : Fin 2 → Matrix (Fin n) (Fin n) ℝ),
    (∀ j, W 0 j = 1) ∧ (∀ a i j, 0 ≤ T a i j) ∧ (∀ a j, ∑ i, T a i j = 1) ∧
      (∀ a, W * T a = G a * W) ∧
      ∀ i, ∃ μ : Fin n → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧ W *ᵥ μ = p i

theorem realizesN_four (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*} (p : ι → Fin 3 → ℝ) :
    RealizesN 4 G p ↔ Realizes4 G p := Iff.rfl

/-- An invariant response polygon with at most `n` vertices. -/
def InvariantPolygonN (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*}
    (p : ι → Fin 3 → ℝ) : Prop :=
  ∃ v : Fin n → Fin 3 → ℝ, (∀ j, v j 0 = 1) ∧
    (∀ a, ∀ x ∈ convexHull ℝ (Set.range v), G a *ᵥ x ∈ convexHull ℝ (Set.range v)) ∧
    ∀ i, p i ∈ convexHull ℝ (Set.range v)

/-- **An `n`-state realisation is an invariant polygon with at most `n` vertices.** -/
theorem realizesN_iff_polygonN (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*}
    (p : ι → Fin 3 → ℝ) : RealizesN n G p ↔ InvariantPolygonN n G p := by
  constructor
  · rintro ⟨W, T, hW0, hT0, hT1, hWT, hp⟩
    refine ⟨fun j r => W r j, fun j => hW0 j, fun a x hx => ?_, fun i => ?_⟩
    · obtain ⟨μ, hμ0, hμ1, rfl⟩ := (mem_hull_iff _ x).mp hx
      refine (mem_hull_iff _ _).mpr ⟨fun i => ∑ j, T a i j * μ j, fun i =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hT0 a i j) (hμ0 j), ?_, ?_⟩
      · rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hT1, one_mul, hμ1]
      · funext r
        have hc : ∀ j, ∑ i, W r i * T a i j = ∑ c, G a r c * W c j := fun j => by
          have := congrFun (congrFun (hWT a) r) j
          simpa [Matrix.mul_apply] using this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        calc ∑ i, (∑ j, T a i j * μ j) * W r i = ∑ j, μ j * ∑ i, W r i * T a i j := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j, μ j * ∑ c, G a r c * W c j := by simp_rw [hc]
          _ = ∑ c, G a r c * ∑ j, μ j * W c j := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    · obtain ⟨μ, hμ0, hμ1, hμ⟩ := hp i
      refine (mem_hull_iff _ _).mpr ⟨μ, hμ0, hμ1, ?_⟩
      rw [← hμ]; funext r
      simp [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨v, hv0, hinv, hp⟩
    have hvert : ∀ a j, ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
        ∑ i, t i • v i = G a *ᵥ v j := fun a j =>
      (mem_hull_iff _ _).mp (hinv a _ (subset_convexHull ℝ _ (Set.mem_range_self j)))
    choose t ht0 ht1 htv using hvert
    refine ⟨Matrix.of fun r j => v j r, fun a => Matrix.of fun i j => t a j i, fun j => hv0 j,
      fun a i j => ht0 a j i, fun a j => ht1 a j, fun a => ?_, fun i => ?_⟩
    · ext r j
      have := congrFun (htv a j) r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm (v i r) (t a j i)
    · obtain ⟨μ, hμ0, hμ1, hμ⟩ := (mem_hull_iff _ _).mp (hp i)
      refine ⟨μ, hμ0, hμ1, ?_⟩
      rw [← hμ]; funext r
      simp [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]

/-! ## 2. The pair and the diamond -/

/-- The two damped reflections of `PairNeedsFour` on the response plane. -/
def pairGate (a b : ℝ) : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![gateU a, gateV b]

/-- The preparation diamond `(l, 0), (−l, 0), (0, l), (0, −l)`, with the normalisation row. -/
def diamond (l : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![1, l, 0], ![1, -l, 0], ![1, 0, l], ![1, 0, -l]]

/-- **The diamond spans.** If every diamond point is a mixture of the columns of `W`, a row vector
killing `W` is zero. -/
theorem spans_of_holds {n : ℕ} (l : ℝ) (hl : l ≠ 0) (W : Matrix (Fin 3) (Fin n) ℝ)
    (hp : ∀ i, ∃ μ : Fin n → ℝ, W *ᵥ μ = diamond l i) (y : Fin 3 → ℝ) (hy : y ᵥ* W = 0) :
    y = 0 := by
  have key : ∀ i, y ⬝ᵥ diamond l i = 0 := by
    intro i
    obtain ⟨μ, hμ⟩ := hp i
    rw [← hμ, Matrix.dotProduct_mulVec, hy, zero_dotProduct]
  have e0 := key 0; have e1 := key 1; have e2 := key 2
  simp [diamond, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  have h1 : y 1 * l = 0 := by linarith
  have h2 : y 2 * l = 0 := by linarith
  have y1 : y 1 = 0 := (mul_eq_zero.mp h1).resolve_right hl
  have y2 : y 2 = 0 := (mul_eq_zero.mp h2).resolve_right hl
  have y0 : y 0 = 0 := by rw [y1] at e0; linarith
  funext k; fin_cases k <;> simp [y0, y1, y2]

/-- At least three hidden states hold the diamond. -/
theorem three_le_of_holds {n : ℕ} (l : ℝ) (hl : l ≠ 0) (W : Matrix (Fin 3) (Fin n) ℝ)
    (hp : ∀ i, ∃ μ : Fin n → ℝ, W *ᵥ μ = diamond l i) : 3 ≤ n := by
  have hinj : Function.Injective (Matrix.mulVecLin Wᵀ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    apply spans_of_holds l hl W hp y
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hy
    exact hy
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

/-- Three hidden states holding the diamond have an invertible response matrix. -/
theorem det_ne_zero_of_holds (l : ℝ) (hl : l ≠ 0) (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hp : ∀ i, ∃ μ : Fin 3 → ℝ, W *ᵥ μ = diamond l i) : W.det ≠ 0 := by
  intro h
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  exact hy0 (spans_of_holds l hl W hp y hy)

/-- **The three-state bound for unrestricted models.** -/
theorem three_bound (a b l : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0)
    (h : RealizesN 3 (pairGate a b) (diamond l)) : 4 ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  obtain ⟨W, T, -, hT0, hT1, hWT, hp⟩ := h
  have hW := det_ne_zero_of_holds l hl W fun i => by
    obtain ⟨μ, -, -, hμ⟩ := hp i; exact ⟨μ, hμ⟩
  exact common_memory_bound a b ha hb W (T 0) (T 1) hW (by simpa [pairGate] using hWT 0)
    (by simpa [pairGate] using hWT 1) (hT0 0) (hT0 1)
    (fun j => by simpa [Fin.sum_univ_three] using hT1 0 j)
    (fun j => by simpa [Fin.sum_univ_three] using hT1 1 j)

/-- Two or fewer hidden states never hold the diamond. -/
theorem not_realizes_le_two (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) (hl : l ≠ 0) (n : ℕ)
    (hn : n ≤ 2) : ¬ RealizesN n G (diamond l) := by
  rintro ⟨W, -, -, -, -, -, hp⟩
  have := three_le_of_holds l hl W fun i => by
    obtain ⟨μ, -, -, hμ⟩ := hp i; exact ⟨μ, hμ⟩
  omega

/-- A common three-state model of `CommonMemorySuff` is a three-state realisation. -/
theorem realizes_of_common (a b l : ℝ) (h : CommonModel a b l) :
    RealizesN 3 (pairGate a b) (diamond l) := by
  obtain ⟨W, U, V, -, hU, hV, hU0, hV0, hU1, hV1, hm, hp⟩ := h
  refine ⟨W, ![U, V], fun j => (hm j).1, ?_, ?_, ?_, ?_⟩
  · intro a i j; fin_cases a
    · exact hU0 i j
    · exact hV0 i j
  · intro a j; fin_cases a
    · simpa [Fin.sum_univ_three] using hU1 j
    · simpa [Fin.sum_univ_three] using hV1 j
  · intro a; fin_cases a
    · simpa [pairGate] using hU
    · simpa [pairGate] using hV
  · intro i
    have pt : ∀ p1 p2 : ℝ, ((p1 = l ∨ p1 = -l) ∧ p2 = 0) ∨ (p1 = 0 ∧ (p2 = l ∨ p2 = -l)) →
        ∃ μ : Fin 3 → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧ W *ᵥ μ = ![1, p1, p2] := by
      intro p1 p2 hpp
      obtain ⟨w, hw0, hw1, hx, hz⟩ := hp p1 p2 hpp
      refine ⟨w, hw0, by simpa [Fin.sum_univ_three] using hw1, ?_⟩
      funext r; fin_cases r
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hm 0).1, (hm 1).1, (hm 2).1]
        linarith
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith
    fin_cases i
    · simpa [diamond] using pt l 0 (Or.inl ⟨Or.inl rfl, rfl⟩)
    · simpa [diamond] using pt (-l) 0 (Or.inl ⟨Or.inr rfl, rfl⟩)
    · simpa [diamond] using pt 0 l (Or.inr ⟨rfl, Or.inl rfl⟩)
    · simpa [diamond] using pt 0 (-l) (Or.inr ⟨rfl, Or.inr rfl⟩)

/-- The preparations of the diamond on the axis square: columns `diaX l (±1)`, `diaZ l (±1)`. -/
def diaP (l : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j i => ![diaX l 1, diaX l (-1), diaZ l 1, diaZ l (-1)] i j

theorem sq_holds (l : ℝ) (i : Fin 4) : sqW *ᵥ (fun j => diaP l j i) = diamond l i := by
  funext r
  fin_cases i <;> fin_cases r <;>
    simp [diaP, diamond, sqW, diaX, diaZ, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- **Four states realise the pair** at every strength, by the axis square. -/
theorem four_realizes (a b l : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : RealizesN 4 (pairGate a b) (diamond l) := by
  refine ⟨sqW, ![sqU a, sqV b], fun j => (sq_means j).1, ?_, ?_, ?_, fun i =>
    ⟨fun j => diaP l j i, ?_, ?_, sq_holds l i⟩⟩
  · intro c i j; fin_cases c
    · exact sqU_nonneg a ha0 ha1 i j
    · exact sqV_nonneg b hb0 hb1 i j
  · intro c j; fin_cases c
    · exact sqU_col a j
    · exact sqV_col b j
  · intro c; fin_cases c
    · simpa [pairGate] using sq_carries_U a
    · simpa [pairGate] using sq_carries_V b
  · intro j
    fin_cases i
    · exact diaX_nonneg l 1 hl0 hl1 (Or.inl rfl) j
    · exact diaX_nonneg l (-1) hl0 hl1 (Or.inr rfl) j
    · exact diaZ_nonneg l 1 hl0 hl1 (Or.inl rfl) j
    · exact diaZ_nonneg l (-1) hl0 hl1 (Or.inr rfl) j
  · fin_cases i
    · exact diaX_sum l 1
    · exact diaX_sum l (-1)
    · exact diaZ_sum l 1
    · exact diaZ_sum l (-1)

/-- **The least number of hidden states.** For `0 < a, b ≤ 1` and `0 < l ≤ 1/2`: four states
always realise the pair holding the diamond, three exactly on the cone `a⁻² + b⁻² ≥ 4`, two or
fewer never. No invariant measure is assumed. -/
theorem least_hidden_states (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
    RealizesN 4 (pairGate a b) (diamond l) ∧
      (RealizesN 3 (pairGate a b) (diamond l) ↔ 4 ≤ 1 / a ^ 2 + 1 / b ^ 2) ∧
      ∀ n ≤ 2, ¬ RealizesN n (pairGate a b) (diamond l) :=
  ⟨four_realizes a b l ha.le ha1 hb.le hb1 hl.le (hl1.trans (by norm_num)),
    ⟨three_bound a b l ha hb hl.ne', fun h4 =>
      realizes_of_common a b l (common_memory_suff a b l ha ha1 hb hb1 hl.le hl1 h4)⟩,
    fun n hn => not_realizes_le_two _ l hl.ne' n hn⟩

/-- **Off the cone the minimum is four, for every hidden model.** -/
theorem minimum_off_cone_unrestricted (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) (h : 1 / a ^ 2 + 1 / b ^ 2 < 4) :
    (∀ n, RealizesN n (pairGate a b) (diamond l) → 4 ≤ n) ∧
      RealizesN 4 (pairGate a b) (diamond l) := by
  obtain ⟨h4, h3, h2⟩ := least_hidden_states a b l ha ha1 hb hb1 hl hl1
  refine ⟨fun n hn => ?_, h4⟩
  by_contra hlt
  push Not at hlt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt2 | rfl
  · exact h2 n (by omega) hn
  · exact not_le.mpr h (h3.mp hn)

/-- **No invariant triangle off the cone**, in polygon form. -/
theorem no_invariant_triangle (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1 / 2) (h : 1 / a ^ 2 + 1 / b ^ 2 < 4) :
    ¬ InvariantPolygonN 3 (pairGate a b) (diamond l) := fun hP =>
  absurd ((minimum_off_cone_unrestricted a b l ha ha1 hb hb1 hl hl1 h).1 3
    ((realizesN_iff_polygonN _ _ _).mpr hP)) (by norm_num)

/-- **The invariant square.** The axis square is an invariant polygon with four vertices. -/
theorem invariant_square (a b l : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : InvariantPolygon4 (pairGate a b) (diamond l) :=
  (realizes_iff_polygon _ _).mp (four_realizes a b l ha0 ha1 hb0 hb1 hl0 hl1)

/-- `PairNeedsFour` in unrestricted form: wherever `a⁻² + b⁻² < 4`, no hidden model with three or
fewer states exists. -/
theorem pair_needs_four_unrestricted (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) (h : 1 / a ^ 2 + 1 / b ^ 2 < 4) (n : ℕ)
    (hn : n ≤ 3) : ¬ RealizesN n (pairGate a b) (diamond l) := fun hR => by
  have := (minimum_off_cone_unrestricted a b l ha ha1 hb hb1 hl hl1 h).1 n hR
  omega

/-! ## 3. The record is the gate word: no invariant measure -/

/-- The gate word `G_{a₁} ⋯ G_{aₖ}` on the response plane. -/
def gword (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (w : List (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (w.map G).prod

theorem intertwine_word (W : Matrix (Fin 3) (Fin 4) ℝ) (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
    (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (hWT : ∀ a, W * T a = G a * W) (w : List (Fin 2)) :
    W * word T w = gword G w * W := by
  induction w with
  | nil => simp [gword]
  | cons a w ih =>
    rw [word_cons, ← Matrix.mul_assoc, hWT, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
    simp [gword]

/-- **The record is the gate word on the prepared points.** For any four-state linear model whose
tables carry the gates, `W T_w P = G_w (W P)`. -/
theorem record_eq_gates (M : Model) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (hWT : ∀ a, M.W * M.T a = G a * M.W) (w : List (Fin 2)) :
    M.record w = gword G w * (M.W * M.P) := by
  rw [Model.record, intertwine_word M.W M.T G hWT, Matrix.mul_assoc]

/-- **Two hidden models of the same gates and the same prepared points have the same record on
every word.** Nothing about an invariant measure enters. -/
theorem record_determined (M M' : Model) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (hWT : ∀ a, M.W * M.T a = G a * M.W) (hWT' : ∀ a, M'.W * M'.T a = G a * M'.W)
    (hprep : M.W * M.P = M'.W * M'.P) (w : List (Fin 2)) : M.record w = M'.record w := by
  rw [record_eq_gates M G hWT, record_eq_gates M' G hWT', hprep]

/-- The diamond as a `3 × 4` matrix of prepared response points. -/
def diamondMat (l : ℝ) : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun r i => diamond l i r

/-- The axis-square model with the diamond preparations. -/
def squareModel (a b l : ℝ) : Model := ⟨sqW, ![sqU a, sqV b], diaP l⟩

theorem square_prep (l : ℝ) : sqW * diaP l = diamondMat l := by
  ext r i
  have := congrFun (sq_holds l i) r
  simpa [diamondMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

theorem diaP_eq (l : ℝ) : diaP l = !![(1 + l) / 2, (1 - l) / 2, 0, 0; 0, 0, (1 + l) / 2, (1 - l) / 2;
    (1 - l) / 2, (1 + l) / 2, 0, 0; 0, 0, (1 - l) / 2, (1 + l) / 2] := by
  ext j i
  fin_cases j <;> fin_cases i <;> simp [diaP, diaX, diaZ] <;> ring

theorem diaP_det (l : ℝ) : (diaP l).det = -l ^ 2 := by
  rw [diaP_eq, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, show (Fin.succAbove 1 2 : Fin 4) = 3 from rfl]
  ring

/-- The prepared points span the response plane: `rank (W P) = 3` for `l ≠ 0`. -/
theorem diamondMat_rank (l : ℝ) (hl : l ≠ 0) : (diamondMat l).rank = 3 := by
  apply le_antisymm (Matrix.rank_le_height _)
  set E : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j => if i = Fin.castLE (by decide) j then 1 else 0
  have hE : diamondMat l * E = !![1, 1, 1; l, -l, 0; 0, 0, l] := by
    ext r j
    fin_cases r <;> fin_cases j <;>
      simp [E, diamondMat, diamond, Matrix.mul_apply, Fin.castLE]
  have hdet : (!![1, 1, 1; l, -l, 0; 0, 0, (l : ℝ)]).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp
    intro h
    apply hl
    nlinarith [sq_nonneg l]
  have := Matrix.rank_mul_le_left (diamondMat l) E
  rw [hE, Matrix.rank_of_det_ne_zero hdet] at this
  simpa using this

theorem square_carries (a b : ℝ) : ∀ c, (squareModel a b 0).W * (squareModel a b 0).T c =
    pairGate a b c * (squareModel a b 0).W := by
  intro c; fin_cases c
  · simpa [squareModel, pairGate] using sq_carries_U a
  · simpa [squareModel, pairGate] using sq_carries_V b

/-- **The `56` numbers close the axis square.** For `l ≠ 0`, any four-state linear model with
invertible preparations that matches the axis square with the diamond preparations on the words
`∅, A, B, AA, AB, BA, BB` matches it on every finite word. -/
theorem square_closure (a b l : ℝ) (hl : l ≠ 0) (M' : Model) (hP' : IsUnit M'.P.det)
    (hagree : ∀ w : List (Fin 2), w.length ≤ 2 → (squareModel a b l).record w = M'.record w) :
    ∀ w, (squareModel a b l).record w = M'.record w := by
  refine closure (squareModel a b l) M' ?_ hP' ?_ hagree
  · rw [show (squareModel a b l).P = diaP l from rfl, diaP_det, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hl)
  · rw [show (squareModel a b l).W * (squareModel a b l).P = sqW * diaP l from rfl, square_prep]
    exact diamondMat_rank l hl

/-- **The whole record from `56` numbers.** Such a model's record on every word is the gate word
applied to the diamond. -/
theorem square_record_all (a b l : ℝ) (hl : l ≠ 0) (M' : Model) (hP' : IsUnit M'.P.det)
    (hagree : ∀ w : List (Fin 2), w.length ≤ 2 → (squareModel a b l).record w = M'.record w)
    (w : List (Fin 2)) : M'.record w = gword (pairGate a b) w * diamondMat l := by
  rw [← square_closure a b l hl M' hP' hagree w,
    record_eq_gates (squareModel a b l) (pairGate a b) (square_carries a b) w]
  rw [show (squareModel a b l).W * (squareModel a b l).P = sqW * diaP l from rfl, square_prep]

/-! ## 4. The quotient Gram matrix of a three-state model -/

open ObeliskV6.Forms.CommonFace
open ObeliskV6.Analysis.Memory.CommonFaceGram

/-- A plane gate (linear on `(x, z)`, fixing the normalisation), lifted to the response space. -/
def lift (L : Q2) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, L.1, L.2.1; 0, L.2.2.1, L.2.2.2]

/-- A three-state column-stochastic table read on functions of the states (its transpose), as a
`Coord.M3`; rows past the third are the identity row, so `FixesOne` holds on every row. -/
def onFun (U : Matrix (Fin 3) (Fin 3) ℝ) : Coord.M3 ℝ := fun i j =>
  if hi : i < 3 then (if hj : j < 3 then U ⟨j, hj⟩ ⟨i, hi⟩ else 0) else (if j = 0 then 1 else 0)

theorem quot_onFun (U : Matrix (Fin 3) (Fin 3) ℝ) :
    Coord.quot (onFun U) = (U 0 0 - U 0 2, U 1 0 - U 1 2, U 0 1 - U 0 2, U 1 1 - U 1 2) := by
  simp [Coord.quot, onFun]

theorem stochastic_onFun (U : Matrix (Fin 3) (Fin 3) ℝ) (h0 : ∀ i j, 0 ≤ U i j)
    (h1 : ∀ j, ∑ i, U i j = 1) : Stochastic (onFun U) := by
  refine ⟨fun i j hi hj => ?_, fun i => ?_⟩
  · simp only [onFun, hi, hj, dite_true]; exact h0 _ _
  · by_cases hi : i < 3
    · have := h1 ⟨i, hi⟩
      simp only [Fin.sum_univ_three] at this
      simp only [onFun, hi, dite_true, show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
        show (2 : ℕ) < 3 by decide]
      exact this
    · simp [onFun, hi]

/-- The quotient pairing of two tables in terms of traces. -/
theorem qform_onFun (U V : Matrix (Fin 3) (Fin 3) ℝ) (hU : ∀ j, ∑ i, U i j = 1)
    (hV : ∀ j, ∑ i, V i j = 1) :
    qform (Coord.quot (onFun U)) (Coord.quot (onFun V)) =
      ((Matrix.trace (U * V) - 1) - (Matrix.trace U - 1) * (Matrix.trace V - 1) / 2) / 2 := by
  have hU2 : ∀ j, U 2 j = 1 - U 0 j - U 1 j := fun j => by
    have := hU j; simp only [Fin.sum_univ_three] at this; linarith
  have hV2 : ∀ j, V 2 j = 1 - V 0 j - V 1 j := fun j => by
    have := hV j; simp only [Fin.sum_univ_three] at this; linarith
  rw [quot_onFun, quot_onFun]
  simp only [qform, trMul, tr2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hU2 0, hU2 1, hU2 2, hV2 0, hV2 1, hV2 2]
  ring

theorem trace_lift (L : Q2) : Matrix.trace (lift L) = 1 + tr2 L := by
  simp [lift, Matrix.trace, Fin.sum_univ_three, tr2]
  ring

theorem trace_lift_mul (L M : Q2) : Matrix.trace (lift L * lift M) = 1 + trMul L M := by
  simp [lift, Matrix.trace, Fin.sum_univ_three, trMul]
  ring

theorem conj_of_intertwine (W U G : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.det ≠ 0)
    (h : W * U = G * W) : U = W⁻¹ * G * W := by
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  calc U = W⁻¹ * (W * U) := (Matrix.nonsing_inv_mul_cancel_left W U hWu).symm
    _ = W⁻¹ * G * W := by rw [h, Matrix.mul_assoc]

/-- **The quotient Gram matrix of any three-state model is the Gram matrix of the plane gates.**
For `W` invertible, column-stochastic `U, V`, `W U = Ĝ_L W`, `W V = Ĝ_M W`:
`⟪quot Uᵀ, quot Vᵀ⟫ = ⟪L, M⟫`. -/
theorem gram_of_model (W U V : Matrix (Fin 3) (Fin 3) ℝ) (L M : Q2) (hW : W.det ≠ 0)
    (hUL : W * U = lift L * W) (hVM : W * V = lift M * W) (hU : ∀ j, ∑ i, U i j = 1)
    (hV : ∀ j, ∑ i, V i j = 1) :
    qform (Coord.quot (onFun U)) (Coord.quot (onFun V)) = qform L M := by
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have eU := conj_of_intertwine W U _ hW hUL
  have eV := conj_of_intertwine W V _ hW hVM
  have tU : Matrix.trace U = Matrix.trace (lift L) := by
    rw [eU, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWu,
      Matrix.one_mul]
  have tV : Matrix.trace V = Matrix.trace (lift M) := by
    rw [eV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWu,
      Matrix.one_mul]
  have tUV : Matrix.trace (U * V) = Matrix.trace (lift L * lift M) := by
    have : U * V = W⁻¹ * (lift L * lift M) * W := by
      rw [eU, eV]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W (W⁻¹) _, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWu,
      Matrix.one_mul]
  rw [qform_onFun U V hU hV, tU, tV, tUV, trace_lift, trace_lift, trace_lift_mul]
  simp only [qform]
  ring

/-! ## 5. The contact pair of `MemoryContact` -/

open Complex ComplexConjugate

/-- The real matrix of `v ↦ a ω v̄` on `v = x + i z`. -/
def reflQ (a : ℝ) (ω : ℂ) : Q2 := (a * ω.re, a * ω.im, a * ω.im, -(a * ω.re))

theorem reflQ_apply (a : ℝ) (ω v : ℂ) :
    (a : ℂ) * ω * conj v = ⟨(reflQ a ω).1 * v.re + (reflQ a ω).2.1 * v.im,
      (reflQ a ω).2.2.1 * v.re + (reflQ a ω).2.2.2 * v.im⟩ := by
  apply Complex.ext
  · simp [reflQ]
  · simp [reflQ]; ring

/-- `gateU a` is the lift of `v ↦ a v̄`. -/
theorem gateU_eq (a : ℝ) : gateU a = lift (reflQ a 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gateU, lift, reflQ]

/-- `gateV b` is the lift of `v ↦ b i v̄`. -/
theorem gateV_eq (b : ℝ) : gateV b = lift (reflQ b I) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gateV, lift, reflQ]

/-- **The Gram matrix of the contact pair**: `a² [[1, Re ω], [Re ω, 1]]`. -/
theorem pair_gram (a : ℝ) (ω : ℂ) (hω : normSq ω = 1) :
    qform (reflQ a 1) (reflQ a 1) = a ^ 2 ∧ qform (reflQ a ω) (reflQ a ω) = a ^ 2 ∧
      qform (reflQ a 1) (reflQ a ω) = a ^ 2 * ω.re := by
  rw [normSq_apply] at hω
  refine ⟨?_, ?_, ?_⟩ <;> simp [qform, trMul, tr2, reflQ] <;> ring_nf
  · linear_combination a ^ 2 * hω

/-- **The memory invariant is the sum of the Gram matrix**: `𝓘 = 2a²(1 + Re ω) = q(A + B)`. -/
theorem invariant_eq_gram (a : ℝ) (ω : ℂ) (hω : normSq ω = 1) :
    2 * a ^ 2 * (1 + ω.re) = qform (reflQ a 1) (reflQ a 1) + 2 * qform (reflQ a 1) (reflQ a ω) +
        qform (reflQ a ω) (reflQ a ω) ∧
      2 * a ^ 2 * (1 + ω.re) = qform (reflQ a 1 + reflQ a ω) (reflQ a 1 + reflQ a ω) := by
  obtain ⟨h1, h2, h3⟩ := pair_gram a ω hω
  refine ⟨by rw [h1, h2, h3]; ring, ?_⟩
  rw [normSq_apply] at hω
  simp [qform, trMul, tr2, reflQ]
  linear_combination (-(a ^ 2)) * hω

/-- **Any three-state model of the contact pair carries the memory invariant in its tables.**
`𝓘 = ⟪U, U⟫ + 2⟪U, V⟫ + ⟪V, V⟫` on the quotients of the tables read on functions. -/
theorem model_invariant_eq_gram (a : ℝ) (ω : ℂ) (hω : normSq ω = 1)
    (W U V : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.det ≠ 0)
    (hU : W * U = lift (reflQ a 1) * W) (hV : W * V = lift (reflQ a ω) * W)
    (hU1 : ∀ j, ∑ i, U i j = 1) (hV1 : ∀ j, ∑ i, V i j = 1) :
    2 * a ^ 2 * (1 + ω.re) =
      qform (Coord.quot (onFun U)) (Coord.quot (onFun U)) +
        2 * qform (Coord.quot (onFun U)) (Coord.quot (onFun V)) +
        qform (Coord.quot (onFun V)) (Coord.quot (onFun V)) := by
  rw [gram_of_model W U U _ _ hW hU hU hU1 hU1, gram_of_model W U V _ _ hW hU hV hU1 hV1,
    gram_of_model W V V _ _ hW hV hV hV1 hV1]
  exact (invariant_eq_gram a ω hω).1

/-- **At index-placement contact the Gram sum is `2 + 2 Re ρ`.** -/
theorem contact_gram {k : ℕ} [NeZero k] {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {ω : ℂ}
    (h : ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω) (ha : 0 < a)
    (hω : normSq ω = 1) (hωi : ω.im ≠ 0) (ccw : ∀ i, 0 < (conj (v i) * v (i + 1)).im) :
    ∃ ρ : ℂ, (∀ i, v (i + 1) = ρ * v i) ∧ ρ ^ k = 1 ∧ normSq ρ = 1 ∧
      qform (reflQ a 1 + reflQ a ω) (reflQ a 1 + reflQ a ω) = 2 + 2 * ρ.re := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ :=
    ObeliskV6.Analysis.Information.MemoryContact.index_contact_regular h ha hω hωi ccw
  exact ⟨ρ, h1, h2, h3, by rw [← (invariant_eq_gram a ω hω).2, h4]⟩

/-- **The common face of a three-state model of the contact pair.** If `a²(1 − |Re ω|) ≥ g`,
with `r² = 4g − 1`, `r ≥ 0`, `g > (1 − r)²/2`, the tables (read on functions) have a common
face of combined off-face mass at most `1 − r`. -/
theorem model_common_face (ρ g r a : ℝ) (ω : ℂ) (hρ : 0 < ρ) (hρ3 : ρ * ρ = 3) (hr : 0 ≤ r)
    (hr2 : r * r = 4 * g - 1) (hthr : (1 - r) * (1 - r) / 2 < g) (hω : normSq ω = 1)
    (hg : a ^ 2 * |ω.re| ≤ a ^ 2 - g)
    (W U V : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.det ≠ 0)
    (hU : W * U = lift (reflQ a 1) * W) (hV : W * V = lift (reflQ a ω) * W)
    (hU0 : ∀ i j, 0 ≤ U i j) (hV0 : ∀ i j, 0 ≤ V i j)
    (hU1 : ∀ j, ∑ i, U i j = 1) (hV1 : ∀ j, ∑ i, V i j = 1) :
    leakA (onFun U) + leakA (onFun V) ≤ 1 - r ∨ leakB (onFun U) + leakB (onFun V) ≤ 1 - r ∨
      leakC (onFun U) + leakC (onFun V) ≤ 1 - r := by
  obtain ⟨g1, g2, g3⟩ := pair_gram a ω hω
  have hUU := gram_of_model W U U _ _ hW hU hU hU1 hU1
  have hVV := gram_of_model W V V _ _ hW hV hV hV1 hV1
  have hUV := gram_of_model W U V _ _ hW hU hV hU1 hV1
  have habs : |a ^ 2 * ω.re| ≤ a ^ 2 - g := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]; exact hg
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hnn : 0 ≤ a ^ 2 - g := le_trans (abs_nonneg _) habs
  apply common_face_of_gram ρ g r hρ hρ3 hr hr2 hthr (onFun U) (onFun V)
    (stochastic_onFun U hU0 hU1) (stochastic_onFun V hV0 hV1)
  · rw [hUU, g1]; exact hnn
  · rw [hVV, g2]; exact hnn
  · rw [hUU, hVV, hUV, g1, g2, g3]
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (neg_le_iff_add_nonneg.mp hlo)]

/-- **The symmetric pair on the index ladder.** At `a = b` the pair of `PairNeedsFour` is the
contact pair at `ω = i`, with `𝓘 = 2a²`. For `0 < a ≤ 1`, `0 < l ≤ 1/2`: three hidden states
realise it exactly when `𝓘 ≤ 4 cos²(π/3)`, and four always do, where `𝓘 ≤ 4 cos²(π/4)`. -/
theorem symmetric_ladder (a l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
    pairGate a a = ![lift (reflQ a 1), lift (reflQ a I)] ∧
      2 * a ^ 2 * (1 + I.re) = 2 * a ^ 2 ∧
      (RealizesN 3 (pairGate a a) (diamond l) ↔ 2 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 3) ^ 2) ∧
      (RealizesN 4 (pairGate a a) (diamond l) ∧ 2 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 4) ^ 2) := by
  obtain ⟨h4, h3, -⟩ := least_hidden_states a a l ha ha1 ha ha1 hl hl1
  refine ⟨by rw [pairGate, gateU_eq, gateV_eq], by simp, ?_, h4, ?_⟩
  · rw [h3, Real.cos_pi_div_three, show 1 / a ^ 2 + 1 / a ^ 2 = 2 / a ^ 2 by ring,
      le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  · rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith

end

end ObeliskV6.Analysis.Memory.FourStateOperationalBound

