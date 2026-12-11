import Mathlib

/-!
# Four states: words of length at most two, and the invariant response polygon

Mathlib, over `ℝ`. The memory lane's four-state models (`CommonMemoryFour`) carry two gates `A, B`
on a hidden simplex of four states and are read through the response means `1, x, z`. This module
proves two facts about such models.

**1. Length-≤2 closure.** A four-state linear model is a response matrix `W` (`3 × 4`, rows
`1, x, z`), two gate tables `T A, T B` (`4 × 4`), and four preparations, the columns of `P`. Its
record on a word `w = a₁ ⋯ aₖ` is the `3 × 4` table `W T_{a₁} ⋯ T_{aₖ} P` of response means of the
four preparations after the word. The seven words `∅, A, B, AA, AB, BA, BB` of length at most two
give `7 · 4 · 2 = 56` probabilities (the row `1` is fixed by normalisation).
`closure`: if the preparations affinely span the state simplex (`P` invertible) and their response
points `(1, xᵢ, zᵢ)` affinely span the response plane (`rank (W P) = 3`), two such models that
agree on the words of length at most two agree on every finite word, whatever their tables.
The proof: in the frame of the preparations the response rows span a `3`-dimensional subspace
`R₀` of the `4`-dimensional row space. Either the rows after one letter stay in `R₀`, and then
each letter acts on `R₀` by a matrix `C_a` that the length-≤1 record fixes, the same for both
models; or they leave `R₀`, the rows of length ≤1 span everything, and the length-≤2 record
fixes both tables outright.

**2. The invariant polygon.** For gates `G a` acting on the response space (`3 × 3`, fixing the
normalisation row) and preparations `pᵢ`, `realizes_iff_polygon`: an exact four-state stochastic
realisation (response matrix `W` with first row `1`, column-stochastic tables `T a` with
`W T_a = G_a W`, each `pᵢ` a mixture of the states) exists exactly when there is a response
polygon `conv(v₁, …, v₄)` (points with first coordinate `1`) that every gate maps into itself and
that contains every preparation. `vertices_subset`: the polygon's extreme points are among the
`vᵢ`, so it has at most four vertices.
-/

namespace ObeliskV6.Analysis.Memory.FourStatePolygon

open Matrix

noncomputable section

/-! ## 1. Words of length at most two -/

/-- A four-state linear model: response rows `W` (`1, x, z`), two gate tables, four preparations
(the columns of `P`). -/
structure Model where
  W : Matrix (Fin 3) (Fin 4) ℝ
  T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ
  P : Matrix (Fin 4) (Fin 4) ℝ

/-- The table of a word: `T_{a₁} ⋯ T_{aₖ}`. -/
def word (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (w : List (Fin 2)) : Matrix (Fin 4) (Fin 4) ℝ :=
  (w.map T).prod

/-- The record of a word: the response means `W T_w P` of the four preparations after `w`. -/
def Model.record (M : Model) (w : List (Fin 2)) : Matrix (Fin 3) (Fin 4) ℝ :=
  M.W * word M.T w * M.P

@[simp] theorem word_nil (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) : word T [] = 1 := rfl

@[simp] theorem word_cons (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 2) (w : List (Fin 2)) :
    word T (a :: w) = T a * word T w := by
  simp [word]

/-- The seven words of length at most two. -/
def shortWords : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

theorem mem_shortWords {w : List (Fin 2)} : w ∈ shortWords ↔ w.length ≤ 2 := by
  constructor
  · intro h; simp [shortWords] at h; rcases h with h | h | h | h | h | h | h <;> subst h <;> simp
  · intro h
    match w, h with
    | [], _ => simp [shortWords]
    | [a], _ => fin_cases a <;> simp [shortWords]
    | [a, b], _ => fin_cases a <;> fin_cases b <;> simp [shortWords]

/-- Seven words, four preparations, two response means: `56` probabilities. -/
theorem record_count : shortWords.length * 4 * 2 = 56 := rfl

/-- A row vector orthogonal to `v`, as a subspace. -/
def perp (v : Fin 4 → ℝ) : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {u | u ⬝ᵥ v = 0}
  add_mem' {a b} ha hb := by simp_all [add_dotProduct]
  zero_mem' := by simp
  smul_mem' c u hu := by simp_all [smul_dotProduct]

/-- The core of the closure, in the frame of the preparations. -/
theorem closure_core (W W' : Matrix (Fin 3) (Fin 4) ℝ) (T T' : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
    (hrank : W.rank = 3)
    (hagree : ∀ w : List (Fin 2), w.length ≤ 2 → W * word T w = W' * word T' w) :
    ∀ w, W * word T w = W' * word T' w := by
  have h0 : W = W' := by simpa using hagree [] (by simp)
  have h1 : ∀ a, W * T a = W' * T' a := fun a => by simpa using hagree [a] (by simp)
  have h2 : ∀ a b, W * (T a * T b) = W' * (T' a * T' b) := fun a b => by
    simpa using hagree [a, b] (by simp)
  subst h0
  set R0 : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ (Set.range W) with hR0
  have hR0rank : Module.finrank ℝ R0 = 3 := by
    have := Matrix.rank_eq_finrank_span_row W
    rw [hrank] at this
    exact this.symm
  by_cases hc : ∀ a i, (W * T a) i ∈ R0
  · -- each letter acts on the response rows by one matrix
    have hC : ∀ a, ∃ C : Matrix (Fin 3) (Fin 3) ℝ, W * T a = C * W := by
      intro a
      choose c hc' using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hc a i)
      refine ⟨Matrix.of c, ?_⟩
      ext i k
      rw [← hc' i]
      simp [Matrix.mul_apply, Finset.sum_apply]
    choose C hCe using hC
    have hC' : ∀ a, W * T' a = C a * W := fun a => by rw [← h1, hCe]
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [word_cons, word_cons, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCe, hC',
        Matrix.mul_assoc, Matrix.mul_assoc, ih]
  · -- the rows of length at most one span everything, and fix both tables
    push Not at hc
    obtain ⟨a0, i0, hout⟩ := hc
    set R1 : Submodule ℝ (Fin 4 → ℝ) :=
      Submodule.span ℝ (Set.range W ∪ Set.range (W * T 0) ∪ Set.range (W * T 1)) with hR1
    have hle : R0 ≤ R1 := Submodule.span_mono (by intro x hx; left; left; exact hx)
    have hin : (W * T a0) i0 ∈ R1 := by
      apply Submodule.subset_span
      fin_cases a0
      · left; right; exact ⟨i0, rfl⟩
      · right; exact ⟨i0, rfl⟩
    have hlt : R0 < R1 := lt_of_le_of_ne hle (fun h => hout (h ▸ hin))
    have hR1top : R1 = ⊤ := by
      have h3 := Submodule.finrank_lt_finrank_of_lt hlt
      rw [hR0rank] at h3
      have h4 : Module.finrank ℝ R1 ≤ 4 := by
        have := Submodule.finrank_le R1; simpa using this
      apply Submodule.eq_top_of_finrank_eq
      simp; omega
    -- a vector killed by every row of length at most one is zero
    have hkill : ∀ v : Fin 4 → ℝ, W *ᵥ v = 0 → (W * T 0) *ᵥ v = 0 → (W * T 1) *ᵥ v = 0 →
        v = 0 := by
      intro v hv0 hv1 hv2
      have hsub : R1 ≤ perp v := by
        rw [hR1, Submodule.span_le]
        rintro u ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact congrFun hv0 i
        · exact congrFun hv1 i
        · exact congrFun hv2 i
      rw [hR1top] at hsub
      funext k
      have := hsub (Submodule.mem_top (x := Pi.single k 1))
      simpa [perp, single_dotProduct] using this
    have hT : ∀ b, T b = T' b := by
      intro b
      have hz : ∀ c : Fin 2, (W * T c) * (T b - T' b) = 0 := by
        intro c
        rw [Matrix.mul_sub, Matrix.mul_assoc W (T c) (T b), h2 c b, ← Matrix.mul_assoc, ← h1 c,
          sub_self]
      have hz0 : W * (T b - T' b) = 0 := by rw [Matrix.mul_sub, h1, sub_self]
      ext i k
      have hv := hkill (fun r => (T b - T' b) r k)
        (by funext r; have := congrFun (congrFun hz0 r) k; simpa [Matrix.mul_apply,
          Matrix.mulVec, dotProduct] using this)
        (by funext r; have := congrFun (congrFun (hz 0) r) k; simpa [Matrix.mul_apply,
          Matrix.mulVec, dotProduct] using this)
        (by funext r; have := congrFun (congrFun (hz 1) r) k; simpa [Matrix.mul_apply,
          Matrix.mulVec, dotProduct] using this)
      have := congrFun hv i
      simpa [sub_eq_zero] using this
    have : T = T' := funext hT
    subst this
    intro w; rfl

/-- Conjugating by the preparations: `T_w P = P (P⁻¹ T P)_w`. -/
theorem word_conj (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : IsUnit P.det) (w : List (Fin 2)) :
    word T w * P = P * word (fun a => P⁻¹ * T a * P) w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [word_cons, word_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]

/-- **Length-≤2 closure.** Two four-state linear models whose preparations affinely span the
state simplex and whose prepared response points affinely span the response plane, and which agree
on the `56` probabilities of the words `∅, A, B, AA, AB, BA, BB`, agree on every finite word. -/
theorem closure (M M' : Model) (hP : IsUnit M.P.det) (hP' : IsUnit M'.P.det)
    (hrank : (M.W * M.P).rank = 3)
    (hagree : ∀ w : List (Fin 2), w.length ≤ 2 → M.record w = M'.record w) :
    ∀ w, M.record w = M'.record w := by
  have e : ∀ (N : Model), IsUnit N.P.det → ∀ w,
      N.record w = (N.W * N.P) * word (fun a => N.P⁻¹ * N.T a * N.P) w := by
    intro N hN w
    rw [Model.record, Matrix.mul_assoc, word_conj _ _ hN, ← Matrix.mul_assoc]
  intro w
  rw [e M hP, e M' hP']
  refine closure_core _ _ _ _ hrank (fun u hu => ?_) w
  rw [← e M hP, ← e M' hP']
  exact hagree u hu

/-! ## 2. The invariant polygon -/

/-- Membership in the convex hull of a finite family, by weights on the whole family. -/
theorem mem_hull_iff {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (v : ι → E) (x : E) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
    refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact hw0 i h
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, hw1]
    · rw [Finset.affineCombination_eq_linear_combination s v w hw1]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨w, hw0, hw1, rfl⟩
    have := Finset.centerMass_mem_convexHull (Finset.univ : Finset ι) (w := w) (z := v)
      (fun i _ => hw0 i) (by rw [hw1]; exact one_pos) (fun i _ => Set.mem_range_self i)
    rwa [Finset.centerMass, hw1, inv_one, one_smul] at this

/-- An exact four-state stochastic realisation of the gates `G a` holding the preparations `pᵢ`:
response points `W` (first row `1`), column-stochastic tables `T a` with `W T_a = G_a W`, and
each `pᵢ` a mixture of the four states. -/
def Realizes4 (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*} (p : ι → Fin 3 → ℝ) : Prop :=
  ∃ (W : Matrix (Fin 3) (Fin 4) ℝ) (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ j, W 0 j = 1) ∧ (∀ a i j, 0 ≤ T a i j) ∧ (∀ a j, ∑ i, T a i j = 1) ∧
      (∀ a, W * T a = G a * W) ∧
      ∀ i, ∃ μ : Fin 4 → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧ W *ᵥ μ = p i

/-- An invariant response polygon with (at most) four vertices: `conv(v₁, …, v₄)` with first
coordinates `1`, mapped into itself by every gate and containing every preparation. -/
def InvariantPolygon4 (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*} (p : ι → Fin 3 → ℝ) :
    Prop :=
  ∃ v : Fin 4 → Fin 3 → ℝ, (∀ j, v j 0 = 1) ∧
    (∀ a, ∀ x ∈ convexHull ℝ (Set.range v), G a *ᵥ x ∈ convexHull ℝ (Set.range v)) ∧
    ∀ i, p i ∈ convexHull ℝ (Set.range v)

/-- **Four-state exact stochastic realisation is an invariant polygon with at most four
vertices.** -/
theorem realizes_iff_polygon (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*}
    (p : ι → Fin 3 → ℝ) : Realizes4 G p ↔ InvariantPolygon4 G p := by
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
    have hvert : ∀ a j, ∃ t : Fin 4 → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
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

/-- The polygon's vertices (extreme points) are among the four points: at most four vertices. -/
theorem vertices_subset (v : Fin 4 → Fin 3 → ℝ) :
    (convexHull ℝ (Set.range v)).extremePoints ℝ ⊆ Set.range v :=
  extremePoints_convexHull_subset

theorem vertices_le_four (v : Fin 4 → Fin 3 → ℝ) :
    ((convexHull ℝ (Set.range v)).extremePoints ℝ).ncard ≤ 4 := by
  calc ((convexHull ℝ (Set.range v)).extremePoints ℝ).ncard ≤ (Set.range v).ncard :=
        Set.ncard_le_ncard (vertices_subset v) (Set.finite_range v)
    _ ≤ 4 := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)

end

end ObeliskV6.Analysis.Memory.FourStatePolygon
