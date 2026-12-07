import Mathlib
import ObeliskV6.Analysis.V1.TheWall

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ArrowRate.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing.

# The arrow in rate form: shared information along the continuous-time law

Agent-written (Claude Code subagent alpha-trion, for the worker session on branch
`claude/cone-state-space-af3d66`), 2026-11-12 local date (the run folder is dated 2026-11-13 UTC),
**tracker #203**, Gate 1 part A. Notes: `records/runs/20261113-cone-state-space/GATE1-A-NOTES.md`.
Outside the build root (not imported by `Obelisk.lean`); compiled standalone against the main
checkout's existing build; `lake build` has not been run. No existing module is changed.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding.
Rate-form data processing (relative entropy between two patterns that move under one Markov
generator has nonpositive derivative) is classical mathematics; this module applies it to the
records' objects. Nothing here chooses a law of motion: the statements are about any curve that
obeys the records' rate equation `u̇ = netFlow k u` at the times named. That such a curve exists
and stays positive is a hypothesis of each statement, not something proved here.

**Which measure.** Shared information of the unfolding is the adding surface's measure: the
unfolding's row totals are the added arrivals with an even split (`TheWall.addArr_fold`). Stating
the arrow for it chooses nothing about whether arrivals add, which is an open item of Will's.
Nothing here is about the told-apart measure (C-074's divergence to out-and-back), which can rise
under the same law (run folder, falsifier f3). Nothing here gives a meaning to any held item (the
third reading, its product with activation, the residual space, the density line, the
approached-never-reached hypothesis, A, the 45° angle as a ruling); nothing is read as, or
measures, activation; no definition is motivated by Canonicle or any other application.

*Note 2026-11-13 (agent-written; head session `b7231f99`, tracker #211; docstring only, no statement
or proof changed):* Will has since answered that the surface adds up what arrives by the two arms
(W-097, TC-040), so the adding surface's measure above is the measure of the theory's surface. The
module still chooses nothing.

**Restated definitions.** `relEnt` and `sharedInfo` are restated verbatim, under the same names in
this namespace, from `Obelisk/HiddenInformation.lean` of the same worktree (tracker #203), which
has no built `.olean` in the main checkout and so cannot be imported here. The notes record a
scratch check that the two `sharedInfo`s agree by `rfl` when both bodies are elaborated together.

**What [the owner's words; kept in the source repository] means here.** `HasDerivAt (fun t => sharedInfo (γ t)) (dShared (γ t₀) V) t₀`
for every curve `γ : ℝ → (I × J → ℝ)` whose coordinates have derivatives `V` at `t₀` (equivalently
`HasDerivAt γ V t₀` in the product space, Mathlib's `hasDerivAt_pi`) and which is positive at
`t₀`. The straight line `t ↦ U + t • V` is one such curve (the directional derivative); a solution
of `u̇ = netFlow k u` is another (the time derivative along the continuous-time law). No matrix
exponential is used and no solution is constructed.

Sections.
1. (a) Rate-form data processing on a finite set (`rate_dpi`), as an exact sum of nonpositive
   link terms (`rate_dpi_identity`), zero exactly when `p / q` agrees at the two ends of every link
   with positive rate (`rate_dpi_eq_zero_iff`). Route: `log x ≤ x − 1`.
2. (b) The square: the derivative of shared information along any differentiable curve through a
   positive pattern is the explicit sum `dShared` (`hasDerivAt_sharedInfo`, `dShared_explicit`);
   the terms from the totals' change cancel (`totals_cancel`); the straight-line form
   (`hasDerivAt_sharedInfo_line`). For two walkers moving independently (`rectRate kI kJ`, rates
   nonnegative off the diagonal) the derivative is at most zero (`dShared_rect_le`), walker by
   walker (`walker_le`, `dShared_rect_split`); along any solution that stays positive on an
   interval, shared information never increases (`arrow_rect`, `arrow_rect_line`,
   `arrow_rect_antitoneOn`).
3. (c) The cone: under C-072 item 5's conditions (`TheWall.halfRate p q`, `p`, `q` nonnegative),
   the unfolding of the cone's rate is the square's two-walker rate (`TheWall.fold_netFlow`), so
   the rate of change of the unfolding's shared information along the cone's law is at most zero
   (`arrow_cone_le`, `arrow_cone`, `arrow_cone_line`, `arrow_cone_antitoneOn`).
4. (d) Zero at products: the derivative is zero in every direction at a product
   (`dShared_prod`, `dShared_eq_zero_of_prod`) and, among positive patterns, only there
   (`dShared_all_zero_iff`); at a folded product along the cone's law (`arrow_cone_zero`,
   `arrow_cone_zero_hasDerivAt`).
-/

namespace ObeliskV1.ArrowRate

open Finset ObeliskV1.DriftDiffusion ObeliskV1.RectangleSplit

noncomputable section

/-! ## 1. (a) Rate-form data processing -/

section RateDPI

variable {ι : Type*} [Fintype ι]

/-- **(a), the exact sum.** For any rates `k` (the records' `netFlow k u i = Σ_j (k j i · u j −
k i j · u i)`, the rate of change at `i`) and positive `p`, `q`, with `r = p / q`:
`Σ (G p) log r − Σ p (G q) / q = Σ_i Σ_j k j i · q j · (r j · log (r i / r j) − r i + r j)`. -/
theorem rate_dpi_identity (k : ι → ι → ℝ) {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∑ i, netFlow k p i * Real.log (p i / q i) - ∑ i, p i * netFlow k q i / q i
      = ∑ i, ∑ j, k j i * q j *
          (p j / q j * Real.log ((p i / q i) / (p j / q j)) - p i / q i + p j / q j) := by
  have hlog : ∀ i j, Real.log ((p i / q i) / (p j / q j))
      = Real.log (p i / q i) - Real.log (p j / q j) :=
    fun i j => Real.log_div (div_pos (hp i) (hq i)).ne' (div_pos (hp j) (hq j)).ne'
  have s1 : ∑ i, ∑ j, k j i * p j * Real.log (p j / q j)
      = ∑ i, ∑ j, k i j * p i * Real.log (p i / q i) := Finset.sum_comm
  have s2 : ∑ i, ∑ j, k j i * p j = ∑ i, ∑ j, k i j * p i := Finset.sum_comm
  have e1 : ∑ i, netFlow k p i * Real.log (p i / q i)
      = ∑ i, ∑ j, k j i * p j * Real.log (p i / q i)
        - ∑ i, ∑ j, k j i * p j * Real.log (p j / q j) := by
    rw [s1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [netFlow, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, p i * netFlow k q i / q i
      = ∑ i, ∑ j, k j i * q j * (p i / q i) - ∑ i, ∑ j, k j i * p j := by
    rw [s2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hqi := (hq i).ne'
    rw [netFlow, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e1, e2]
  have e3 : ∀ i j, k j i * q j * (p j / q j * Real.log ((p i / q i) / (p j / q j))
      - p i / q i + p j / q j)
      = k j i * p j * Real.log (p i / q i) - k j i * p j * Real.log (p j / q j)
        - k j i * q j * (p i / q i) + k j i * p j := by
    intro i j
    rw [hlog i j]
    generalize Real.log (p i / q i) = A
    generalize Real.log (p j / q j) = B
    have hqj := (hq j).ne'
    field_simp
  simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- A tool only. The link term is never positive: `b · log (a / b) − a + b ≤ 0` for positive
`a`, `b` (from `log x ≤ x − 1`). -/
theorem bracket_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : b * Real.log (a / b) - a + b ≤ 0 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h2 := mul_le_mul_of_nonneg_left h1 hb.le
  have h3 : b * (a / b - 1) = a - b := by field_simp
  linarith

/-- A tool only. The link term is negative when `a ≠ b`. -/
theorem bracket_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    b * Real.log (a / b) - a + b < 0 := by
  have hne : a / b ≠ 1 := by
    intro h; apply hab; field_simp at h; linarith
  have h1 := Real.log_lt_sub_one_of_pos (div_pos ha hb) hne
  have h2 := mul_lt_mul_of_pos_left h1 hb
  have h3 : b * (a / b - 1) = a - b := by field_simp
  linarith

/-- **(a) Rate-form data processing.** For rates nonnegative off the diagonal (any diagonal) and
positive `p`, `q`: `Σ_i (G p) i · log (p i / q i) − Σ_i p i · (G q) i / q i ≤ 0`. This is the rate
of change of `Σ p log (p / q)` when `p` and `q` both move under the rate `G` (the `Σ ṗ` term is
zero because `G` keeps the total). -/
theorem rate_dpi (k : ι → ι → ℝ) (hk : ∀ i j, i ≠ j → 0 ≤ k i j) {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∑ i, netFlow k p i * Real.log (p i / q i) - ∑ i, p i * netFlow k q i / q i ≤ 0 := by
  rw [rate_dpi_identity k hp hq]
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  by_cases hij : j = i
  · subst hij
    rw [div_self (div_pos (hp j) (hq j)).ne', Real.log_one]
    ring_nf
    exact le_refl _
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk j i hij) (hq j).le)
      (bracket_nonpos (div_pos (hp i) (hq i)) (div_pos (hp j) (hq j)))

/-- **(a), the equality case.** Under the same hypotheses the rate is zero exactly when `p / q`
takes the same value at the two ends of every link `j → i` with positive rate. (So `p / q` is
constant on each piece connected by such links; the graph statement is not formalised.) -/
theorem rate_dpi_eq_zero_iff (k : ι → ι → ℝ) (hk : ∀ i j, i ≠ j → 0 ≤ k i j) {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∑ i, netFlow k p i * Real.log (p i / q i) - ∑ i, p i * netFlow k q i / q i = 0
      ↔ ∀ i j, j ≠ i → 0 < k j i → p i / q i = p j / q j := by
  rw [rate_dpi_identity k hp hq]
  have hterm : ∀ i j, k j i * q j *
      (p j / q j * Real.log ((p i / q i) / (p j / q j)) - p i / q i + p j / q j) ≤ 0 := by
    intro i j
    by_cases hij : j = i
    · subst hij
      rw [div_self (div_pos (hp j) (hq j)).ne', Real.log_one]
      ring_nf
      exact le_refl _
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk j i hij) (hq j).le)
        (bracket_nonpos (div_pos (hp i) (hq i)) (div_pos (hp j) (hq j)))
  rw [Finset.sum_eq_zero_iff_of_nonpos fun i _ => Finset.sum_nonpos fun j _ => hterm i j]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h i j hji hk0
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hterm i j).1 (h i) j (Finset.mem_univ _)
    by_contra hne
    have := mul_neg_of_pos_of_neg (mul_pos hk0 (hq j))
      (bracket_neg (div_pos (hp i) (hq i)) (div_pos (hp j) (hq j)) hne)
    linarith
  · intro h i
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : j = i
    · subst hij
      rw [div_self (div_pos (hp j) (hq j)).ne', Real.log_one]
      ring
    · rcases (hk j i hij).lt_or_eq with hpos | hzero
      · rw [h i j hij hpos, div_self (div_pos (hp j) (hq j)).ne', Real.log_one]
        ring
      · rw [← hzero]; ring

end RateDPI

/-! ## 2. (b) The square: the derivative of shared information -/

section Square

variable {I J : Type*} [Fintype I] [Fintype J]

/-- ADDED candidate encoding, adopts nothing. **Restated verbatim** from
`Obelisk.HiddenInformation.relEnt` (same worktree, not importable here): the relative entropy of
`p` from `q` on a finite set, `Σ_i p i · log (p i / q i)` (Lean's `Real.log 0 = 0`). -/
def relEnt {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- ADDED candidate encoding, adopts nothing. **Restated verbatim** from
`Obelisk.HiddenInformation.sharedInfo`: shared information of a pattern on a full rectangle, the
relative entropy from its product part `RectangleSplit.productPart` (row total times column total
over the total). It is the total times the classical mutual information of the normalised
pattern. -/
def sharedInfo (P : I × J → ℝ) : ℝ := relEnt P (productPart P)

/-- ADDED candidate encoding, adopts nothing. **The rate of change of shared information** at a
pattern `U` in the direction `V`: `Σ_z V z · log (U z / productPart U z)`. -/
def dShared (U V : I × J → ℝ) : ℝ := ∑ z, V z * Real.log (U z / productPart U z)

/-- `dShared` written out: `Σ V · log (U / (row totals ⊗ column totals / total))`. -/
theorem dShared_explicit (U V : I × J → ℝ) :
    dShared U V = ∑ z, V z * Real.log (U z / (rowTot U z.1 * colTot U z.2 / grand U)) := by
  unfold dShared
  simp only [productPart_apply]

omit [Fintype I] in
/-- A tool only. Row totals of a positive pattern are positive. -/
theorem rowTot_pos [Nonempty J] {U : I × J → ℝ} (hU : ∀ z, 0 < U z) (i : I) : 0 < rowTot U i :=
  Finset.sum_pos (fun j _ => hU (i, j)) Finset.univ_nonempty

omit [Fintype J] in
/-- A tool only. Column totals of a positive pattern are positive. -/
theorem colTot_pos [Nonempty I] {U : I × J → ℝ} (hU : ∀ z, 0 < U z) (j : J) : 0 < colTot U j :=
  Finset.sum_pos (fun i _ => hU (i, j)) Finset.univ_nonempty

/-- A tool only. The total of a positive pattern is positive. -/
theorem grand_pos [Nonempty I] [Nonempty J] {U : I × J → ℝ} (hU : ∀ z, 0 < U z) : 0 < grand U :=
  Finset.sum_pos (fun z _ => hU z) Finset.univ_nonempty

omit [Fintype I] in
/-- A tool only. The row totals of a differentiable curve move with the row totals of its
velocity. -/
theorem hasDerivAt_rowTot {γ : ℝ → I × J → ℝ} {V : I × J → ℝ} {t₀ : ℝ}
    (hγ : ∀ z, HasDerivAt (fun t => γ t z) (V z) t₀) (i : I) :
    HasDerivAt (fun t => rowTot (γ t) i) (rowTot V i) t₀ :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := fun j t => γ t (i, j)) fun j _ => hγ (i, j)

omit [Fintype J] in
/-- A tool only. The same for column totals. -/
theorem hasDerivAt_colTot {γ : ℝ → I × J → ℝ} {V : I × J → ℝ} {t₀ : ℝ}
    (hγ : ∀ z, HasDerivAt (fun t => γ t z) (V z) t₀) (j : J) :
    HasDerivAt (fun t => colTot (γ t) j) (colTot V j) t₀ :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => γ t (i, j)) fun i _ => hγ (i, j)

/-- A tool only. The same for the total. -/
theorem hasDerivAt_grand {γ : ℝ → I × J → ℝ} {V : I × J → ℝ} {t₀ : ℝ}
    (hγ : ∀ z, HasDerivAt (fun t => γ t z) (V z) t₀) :
    HasDerivAt (fun t => grand (γ t)) (grand V) t₀ :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := fun z t => γ t z) fun z _ => hγ z

/-- One term of shared information, differentiated along a curve: the term
`U · log (U / (R C / T))` moves at `V log (U/π) + V − U (Ṙ/R + Ċ/C − Ṫ/T)`. -/
theorem hasDerivAt_term {γ : ℝ → I × J → ℝ} {V : I × J → ℝ} {t₀ : ℝ}
    (hγ : ∀ z, HasDerivAt (fun t => γ t z) (V z) t₀) (hpos : ∀ z, 0 < γ t₀ z) (z : I × J) :
    HasDerivAt (fun t => γ t z * Real.log (γ t z / productPart (γ t) z))
      (V z * Real.log (γ t₀ z / productPart (γ t₀) z) + V z
        - γ t₀ z * (rowTot V z.1 / rowTot (γ t₀) z.1 + colTot V z.2 / colTot (γ t₀) z.2
          - grand V / grand (γ t₀))) t₀ := by
  have : Nonempty I := ⟨z.1⟩
  have : Nonempty J := ⟨z.2⟩
  have hR := hasDerivAt_rowTot hγ z.1
  have hC := hasDerivAt_colTot hγ z.2
  have hT := hasDerivAt_grand hγ
  have hR0 := (rowTot_pos hpos z.1).ne'
  have hC0 := (colTot_pos hpos z.2).ne'
  have hT0 := (grand_pos hpos).ne'
  have ha0 := (hpos z).ne'
  have hπ := (hR.fun_mul hC).fun_div hT hT0
  have hπ0 : rowTot (γ t₀) z.1 * colTot (γ t₀) z.2 / grand (γ t₀) ≠ 0 :=
    div_ne_zero (mul_ne_zero hR0 hC0) hT0
  have hq := (hγ z).fun_div hπ hπ0
  have hq0 : γ t₀ z / (rowTot (γ t₀) z.1 * colTot (γ t₀) z.2 / grand (γ t₀)) ≠ 0 :=
    div_ne_zero ha0 hπ0
  have hl := hq.log hq0
  have h := (hγ z).fun_mul hl
  have e : (fun t => γ t z * Real.log (γ t z / productPart (γ t) z)) =
      fun t => γ t z * Real.log (γ t z / (rowTot (γ t) z.1 * colTot (γ t) z.2 / grand (γ t))) := by
    funext t; rw [productPart_apply]
  rw [e, productPart_apply]
  convert h using 1
  field_simp
  ring

/-- **(b), the totals' terms cancel.** For a positive pattern `U` and any direction `V`:
`Σ_z (V z − U z · (Ṙ/R + Ċ/C − Ṫ/T)) = 0`, because each of `Σ V`, `Σ U Ṙ/R`, `Σ U Ċ/C` and
`Σ U Ṫ/T` is the total of `V`. No property of `V` is used. -/
theorem totals_cancel [Nonempty I] [Nonempty J] {U : I × J → ℝ} (hU : ∀ z, 0 < U z)
    (V : I × J → ℝ) :
    ∑ z, (V z - U z * (rowTot V z.1 / rowTot U z.1 + colTot V z.2 / colTot U z.2
      - grand V / grand U)) = 0 := by
  have hR0 : ∀ i, rowTot U i ≠ 0 := fun i => (rowTot_pos hU i).ne'
  have hC0 : ∀ j, colTot U j ≠ 0 := fun j => (colTot_pos hU j).ne'
  have hT0 : grand U ≠ 0 := (grand_pos hU).ne'
  have a1 : ∑ z, U z * (rowTot V z.1 / rowTot U z.1) = grand V := by
    rw [Fintype.sum_prod_type, ← sum_rowTot V]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ j, U (i, j) * (rowTot V i / rowTot U i) = rowTot V i
    rw [← Finset.sum_mul]
    change rowTot U i * (rowTot V i / rowTot U i) = rowTot V i
    have := hR0 i
    field_simp
  have a2 : ∑ z, U z * (colTot V z.2 / colTot U z.2) = grand V := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← sum_colTot V]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ i, U (i, j) * (colTot V j / colTot U j) = colTot V j
    rw [← Finset.sum_mul]
    change colTot U j * (colTot V j / colTot U j) = colTot V j
    have := hC0 j
    field_simp
  have a3 : ∑ z, U z * (grand V / grand U) = grand V := by
    rw [← Finset.sum_mul]
    change grand U * (grand V / grand U) = grand V
    field_simp
  have a4 : ∑ z, V z = grand V := rfl
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, a1, a2, a3, a4]
  ring

/-- **(b), the derivative.** Along any curve `γ` whose coordinates have derivatives `V` at `t₀`
and which is positive at `t₀`, shared information has derivative `dShared (γ t₀) V` at `t₀`:
`Σ V · log (U / (row totals ⊗ column totals / total))`, with `U = γ t₀`. -/
theorem hasDerivAt_sharedInfo {γ : ℝ → I × J → ℝ} {V : I × J → ℝ} {t₀ : ℝ}
    (hγ : ∀ z, HasDerivAt (fun t => γ t z) (V z) t₀) (hpos : ∀ z, 0 < γ t₀ z) :
    HasDerivAt (fun t => sharedInfo (γ t)) (dShared (γ t₀) V) t₀ := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun z t => γ t z * Real.log (γ t z / productPart (γ t) z))
    fun z _ => hasDerivAt_term hγ hpos z
  have hfun : (fun t => sharedInfo (γ t))
      = fun t => ∑ z ∈ Finset.univ, γ t z * Real.log (γ t z / productPart (γ t) z) := rfl
  rw [hfun]
  convert h using 1
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [dShared]
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp [dShared]
  have key := totals_cancel hpos V
  have split : ∑ z ∈ Finset.univ, (V z * Real.log (γ t₀ z / productPart (γ t₀) z) + V z
        - γ t₀ z * (rowTot V z.1 / rowTot (γ t₀) z.1 + colTot V z.2 / colTot (γ t₀) z.2
          - grand V / grand (γ t₀)))
      = dShared (γ t₀) V + ∑ z, (V z - γ t₀ z * (rowTot V z.1 / rowTot (γ t₀) z.1
          + colTot V z.2 / colTot (γ t₀) z.2 - grand V / grand (γ t₀))) := by
    rw [dShared, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [split, key, add_zero]

/-- **(b), the directional derivative.** Along the straight line `t ↦ U + t · V` through a
positive `U`, shared information has derivative `dShared U V` at `t = 0`. -/
theorem hasDerivAt_sharedInfo_line {U V : I × J → ℝ} (hU : ∀ z, 0 < U z) :
    HasDerivAt (fun t => sharedInfo (fun z => U z + t * V z)) (dShared U V) 0 := by
  have hγ : ∀ z, HasDerivAt (fun t => U z + t * V z) (V z) 0 := fun z => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V z)).const_add (U z)
  have h := hasDerivAt_sharedInfo (γ := fun t z => U z + t * V z) hγ (fun z => by simpa using hU z)
  simpa using h

/-- **(b), one walker.** For a walker on `K` with rates nonnegative off the diagonal, positive
patterns `W l` (one per value `l` of the other walker's index), their sum `R a = Σ_l W l a` and
positive weights `c l`: `Σ_l Σ_a (G (W l)) a · log (W l a / (R a · c l)) ≤ 0`. By (a) with
`q = R · c l` for each `l`; the terms in `G R` then add to `Σ_a (G R) a = 0`. -/
theorem walker_le {K L : Type*} [Fintype K] [Fintype L] (k : K → K → ℝ)
    (hk : ∀ a b, a ≠ b → 0 ≤ k a b) (W : L → K → ℝ) (hW : ∀ l a, 0 < W l a) (c : L → ℝ)
    (hc : ∀ l, 0 < c l) :
    ∑ l, ∑ a, netFlow k (W l) a * Real.log (W l a / ((∑ l', W l' a) * c l)) ≤ 0 := by
  rcases isEmpty_or_nonempty L with hL | hL
  · simp
  set R : K → ℝ := fun a => ∑ l', W l' a with hRdef
  have hR : ∀ a, 0 < R a := fun a => Finset.sum_pos (fun l _ => hW l a) Finset.univ_nonempty
  have h1 : ∀ l, ∑ a, netFlow k (W l) a * Real.log (W l a / (R a * c l))
      ≤ ∑ a, W l a * netFlow k R a / R a := by
    intro l
    have hd := rate_dpi k hk (p := W l) (q := fun a => R a * c l) (hW l)
      (fun a => mul_pos (hR a) (hc l))
    have e : ∀ a, W l a * netFlow k (fun a => R a * c l) a / (R a * c l)
        = W l a * netFlow k R a / R a := by
      intro a
      rw [netFlow_smul' k (c l) R a]
      have := (hc l).ne'
      have := (hR a).ne'
      field_simp
    simp only [e] at hd
    linarith
  calc ∑ l, ∑ a, netFlow k (W l) a * Real.log (W l a / (R a * c l))
      ≤ ∑ l, ∑ a, W l a * netFlow k R a / R a := Finset.sum_le_sum fun l _ => h1 l
    _ = ∑ a, netFlow k R a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_div, ← Finset.sum_mul]
        change R a * netFlow k R a / R a = netFlow k R a
        have := (hR a).ne'
        field_simp
    _ = 0 := sum_netFlow k R

/-- **(b), the split.** Along the two-walker rate `netFlow (rectRate kI kJ) U` (row walker plus
column walker, `RectangleSplit.netFlow_rect`), `dShared` is the row walker's part plus the column
walker's part, each in the form of `walker_le`. -/
theorem dShared_rect_split [DecidableEq I] [DecidableEq J] (kI : I → I → ℝ) (kJ : J → J → ℝ)
    (U : I × J → ℝ) :
    dShared U (netFlow (rectRate kI kJ) U) =
      ∑ j, ∑ i, netFlow kI (fun i' => U (i', j)) i
          * Real.log (U (i, j) / ((∑ j', U (i, j')) * (colTot U j / grand U)))
      + ∑ i, ∑ j, netFlow kJ (fun j' => U (i, j')) j
          * Real.log (U (i, j) / ((∑ i', U (i', j)) * (rowTot U i / grand U))) := by
  unfold dShared
  rw [Fintype.sum_prod_type]
  simp only [netFlow_rect, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [productPart_apply, mul_div_assoc]
    rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [productPart_apply,
      show rowTot U (i, j).1 * colTot U (i, j).2 / grand U
        = colTot U j * (rowTot U i / grand U) by simp only; ring]
    rfl

/-- **(b), the arrow at a pattern.** For two walkers moving independently with rates nonnegative
off the diagonal, the rate of change of shared information at a positive pattern is at most
zero. -/
theorem dShared_rect_le [DecidableEq I] [DecidableEq J] (kI : I → I → ℝ) (kJ : J → J → ℝ)
    (hkI : ∀ i i', i ≠ i' → 0 ≤ kI i i') (hkJ : ∀ j j', j ≠ j' → 0 ≤ kJ j j')
    {U : I × J → ℝ} (hU : ∀ z, 0 < U z) :
    dShared U (netFlow (rectRate kI kJ) U) ≤ 0 := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [dShared]
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp [dShared]
  rw [dShared_rect_split]
  have hT := grand_pos hU
  have h1 := walker_le kI hkI (fun j i => U (i, j)) (fun j i => hU (i, j))
    (fun j => colTot U j / grand U) (fun j => div_pos (colTot_pos hU j) hT)
  have h2 := walker_le kJ hkJ (fun i j => U (i, j)) (fun i j => hU (i, j))
    (fun i => rowTot U i / grand U) (fun i => div_pos (rowTot_pos hU i) hT)
  exact add_nonpos h1 h2

/-- **(b), the arrow along the law.** Along any curve that obeys the two-walker rate at `t₀` and
is positive there, shared information has derivative `dShared …` at `t₀`, and it is at most zero.
-/
theorem arrow_rect [DecidableEq I] [DecidableEq J] (kI : I → I → ℝ) (kJ : J → J → ℝ)
    (hkI : ∀ i i', i ≠ i' → 0 ≤ kI i i') (hkJ : ∀ j j', j ≠ j' → 0 ≤ kJ j j')
    {γ : ℝ → I × J → ℝ} {t₀ : ℝ}
    (hγ : ∀ z, HasDerivAt (fun t => γ t z) (netFlow (rectRate kI kJ) (γ t₀) z) t₀)
    (hpos : ∀ z, 0 < γ t₀ z) :
    HasDerivAt (fun t => sharedInfo (γ t)) (dShared (γ t₀) (netFlow (rectRate kI kJ) (γ t₀))) t₀
      ∧ dShared (γ t₀) (netFlow (rectRate kI kJ) (γ t₀)) ≤ 0 :=
  ⟨hasDerivAt_sharedInfo hγ hpos, dShared_rect_le kI kJ hkI hkJ hpos⟩

/-- **(b), the arrow as a directional derivative.** Along the line `t ↦ U + t · U̇` with `U̇` the
two-walker rate at `U`. -/
theorem arrow_rect_line [DecidableEq I] [DecidableEq J] (kI : I → I → ℝ) (kJ : J → J → ℝ)
    (hkI : ∀ i i', i ≠ i' → 0 ≤ kI i i') (hkJ : ∀ j j', j ≠ j' → 0 ≤ kJ j j')
    {U : I × J → ℝ} (hU : ∀ z, 0 < U z) :
    HasDerivAt (fun t => sharedInfo (fun z => U z + t * netFlow (rectRate kI kJ) U z))
        (dShared U (netFlow (rectRate kI kJ) U)) 0
      ∧ dShared U (netFlow (rectRate kI kJ) U) ≤ 0 :=
  ⟨hasDerivAt_sharedInfo_line hU, dShared_rect_le kI kJ hkI hkJ hU⟩

/-- **(b), the arrow over an interval.** If a curve obeys the two-walker rate at every time of a
convex set `D` of times (an interval) and stays positive there, shared information does not
increase on `D`. -/
theorem arrow_rect_antitoneOn [DecidableEq I] [DecidableEq J] (kI : I → I → ℝ) (kJ : J → J → ℝ)
    (hkI : ∀ i i', i ≠ i' → 0 ≤ kI i i') (hkJ : ∀ j j', j ≠ j' → 0 ≤ kJ j j')
    {γ : ℝ → I × J → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hγ : ∀ t ∈ D, ∀ z, HasDerivAt (fun s => γ s z) (netFlow (rectRate kI kJ) (γ t) z) t)
    (hpos : ∀ t ∈ D, ∀ z, 0 < γ t z) :
    AntitoneOn (fun t => sharedInfo (γ t)) D := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hD
    (f' := fun t => dShared (γ t) (netFlow (rectRate kI kJ) (γ t))) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_sharedInfo (hγ t ht) (hpos t ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_sharedInfo (hγ t (interior_subset ht))
      (hpos t (interior_subset ht))).hasDerivWithinAt
  · intro t ht
    exact dShared_rect_le kI kJ hkI hkJ (hpos t (interior_subset ht))

/-- **(d) Zero at products.** At a product with nonzero total the rate of change of shared
information is zero in every direction (no sign condition on the direction). -/
theorem dShared_prod {a : I → ℝ} {b : J → ℝ} (hT : grand (prod a b) ≠ 0) (V : I × J → ℝ) :
    dShared (prod a b) V = 0 := by
  unfold dShared
  rw [productPart_prod hT]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : prod a b z = 0
  · rw [h, zero_div, Real.log_zero, mul_zero]
  · rw [div_self h, Real.log_one, mul_zero]

/-- **(d)**, for a positive pattern that is a product. -/
theorem dShared_eq_zero_of_prod {U : I × J → ℝ} (hU : ∀ z, 0 < U z)
    (h : ∃ (a : I → ℝ) (b : J → ℝ), U = prod a b) (V : I × J → ℝ) : dShared U V = 0 := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [dShared]
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp [dShared]
  obtain ⟨a, b, rfl⟩ := h
  exact dShared_prod (grand_pos hU).ne' V

/-- **(d), only at products.** For a positive pattern, the rate of change of shared information
is zero in every direction exactly when the pattern is a product. -/
theorem dShared_all_zero_iff [DecidableEq I] [DecidableEq J] {U : I × J → ℝ}
    (hU : ∀ z, 0 < U z) :
    (∀ V, dShared U V = 0) ↔ ∃ (a : I → ℝ) (b : J → ℝ), U = prod a b := by
  refine ⟨fun h => ?_, fun h V => dShared_eq_zero_of_prod hU h V⟩
  have hz : ∀ z, U z = productPart U z := by
    intro z
    have : Nonempty I := ⟨z.1⟩
    have : Nonempty J := ⟨z.2⟩
    have hπ : 0 < productPart U z := by
      rw [productPart_apply]
      exact div_pos (mul_pos (rowTot_pos hU _) (colTot_pos hU _)) (grand_pos hU)
    have h1 := h (Pi.single z 1)
    unfold dShared at h1
    rw [Finset.sum_eq_single z (fun w _ hw => by rw [Pi.single_eq_of_ne hw, zero_mul])
      (fun hz => absurd (Finset.mem_univ z) hz), Pi.single_eq_same, one_mul] at h1
    have h2 : U z / productPart U z = 1 :=
      Real.eq_one_of_pos_of_log_eq_zero (div_pos (hU z) hπ) h1
    field_simp at h2
    exact h2
  refine ⟨fun i => rowTot U i / grand U, colTot U, ?_⟩
  funext z
  rw [hz z, productPart_apply]
  simp only [prod]
  ring

end Square

/-! ## 3. (c) and (d) on the cone, under C-072 item 5's conditions -/

section Cone

open ObeliskV1.TheWall (nbRate sqRate halfRate fold_netFlow)

variable {n : ℕ}

/-- A tool only. With `p`, `q` nonnegative, every neighbour rate of `TheWall.nbRate p q` is
nonnegative (the diagonal included). -/
theorem nbRate_nonneg {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m) (i i' : Fin n) :
    0 ≤ nbRate p q i i' := by
  unfold nbRate
  apply add_nonneg
  · split_ifs
    · exact hp _
    · exact le_refl 0
  · split_ifs
    · exact hq _
    · exact le_refl 0

/-- The square's law of TheWall is the two-walker rate with the one-line rate along both arms
(by definition). -/
theorem sqRate_eq_rectRate (p q : ℕ → ℝ) :
    sqRate (n := n) p q = rectRate (nbRate p q) (nbRate p q) := rfl

/-- A tool only. The unfolding of a positive cone pattern is positive. -/
theorem fold_pos {v : ConeSwitch.Place n → ℝ} (hv : ∀ x, 0 < v x) (z : Fin n × Fin n) :
    0 < TheWall.fold v z := by
  unfold TheWall.fold
  split_ifs
  · exact hv _
  · exact half_pos (hv _)

/-- A tool only. Unfolding commutes with differentiating along a curve of cone patterns. -/
theorem hasDerivAt_fold {w : ℝ → ConeSwitch.Place n → ℝ} {N : ConeSwitch.Place n → ℝ} {t₀ : ℝ}
    (hw : ∀ x, HasDerivAt (fun t => w t x) (N x) t₀) (z : Fin n × Fin n) :
    HasDerivAt (fun t => TheWall.fold (w t) z) (TheWall.fold N z) t₀ := by
  unfold TheWall.fold
  split_ifs
  · exact hw _
  · exact (hw _).div_const 2

/-- **(c), the arrow at a cone pattern.** Under C-072 item 5's conditions (surface places as half
cells, one profile `p`, `q` on both kinds of link; `TheWall.halfRate p q`) with `p`, `q`
nonnegative: at a positive cone pattern, the rate of change of the unfolding's shared information
along the cone's rate is at most zero. Proof: the unfolding of the cone's rate is the square's
two-walker rate (`TheWall.fold_netFlow`), then `dShared_rect_le`. -/
theorem arrow_cone_le {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m)
    {v : ConeSwitch.Place n → ℝ} (hv : ∀ x, 0 < v x) :
    dShared (TheWall.fold v) (TheWall.fold (netFlow (halfRate p q) v)) ≤ 0 := by
  rw [← fold_netFlow p q v, sqRate_eq_rectRate]
  exact dShared_rect_le (nbRate p q) (nbRate p q) (fun i i' _ => nbRate_nonneg hp hq i i')
    (fun i i' _ => nbRate_nonneg hp hq i i') (fold_pos hv)

/-- **(c), the arrow along the cone's law.** Along any curve of cone patterns that obeys the
cone's rate `netFlow (halfRate p q)` at `t₀` and is positive there, the unfolding's shared
information has derivative `dShared …` at `t₀`, and it is at most zero. -/
theorem arrow_cone {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m)
    {w : ℝ → ConeSwitch.Place n → ℝ} {t₀ : ℝ}
    (hw : ∀ x, HasDerivAt (fun t => w t x) (netFlow (halfRate p q) (w t₀) x) t₀)
    (hpos : ∀ x, 0 < w t₀ x) :
    HasDerivAt (fun t => sharedInfo (TheWall.fold (w t)))
        (dShared (TheWall.fold (w t₀)) (TheWall.fold (netFlow (halfRate p q) (w t₀)))) t₀
      ∧ dShared (TheWall.fold (w t₀)) (TheWall.fold (netFlow (halfRate p q) (w t₀))) ≤ 0 :=
  ⟨hasDerivAt_sharedInfo (γ := fun t => TheWall.fold (w t)) (hasDerivAt_fold hw) (fold_pos hpos),
    arrow_cone_le hp hq hpos⟩

/-- **(c), as a directional derivative.** Along the line `t ↦ v + t · v̇` with `v̇` the cone's rate
at `v`. -/
theorem arrow_cone_line {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m)
    {v : ConeSwitch.Place n → ℝ} (hv : ∀ x, 0 < v x) :
    HasDerivAt (fun t => sharedInfo (TheWall.fold (fun x => v x + t * netFlow (halfRate p q) v x)))
        (dShared (TheWall.fold v) (TheWall.fold (netFlow (halfRate p q) v))) 0
      ∧ dShared (TheWall.fold v) (TheWall.fold (netFlow (halfRate p q) v)) ≤ 0 := by
  refine ⟨?_, arrow_cone_le hp hq hv⟩
  have hw : ∀ x, HasDerivAt (fun t => v x + t * netFlow (halfRate p q) v x)
      (netFlow (halfRate p q) v x) 0 := fun x => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (netFlow (halfRate p q) v x)).const_add (v x)
  have h := hasDerivAt_sharedInfo
    (γ := fun t => TheWall.fold (fun x => v x + t * netFlow (halfRate p q) v x))
    (hasDerivAt_fold hw) (fold_pos (fun x => by simpa using hv x))
  simpa using h

/-- **(c), over an interval.** If a curve of cone patterns obeys the cone's rate at every time of
a convex set `D` and stays positive there, the unfolding's shared information does not increase
on `D`. -/
theorem arrow_cone_antitoneOn {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m)
    {w : ℝ → ConeSwitch.Place n → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hw : ∀ t ∈ D, ∀ x, HasDerivAt (fun s => w s x) (netFlow (halfRate p q) (w t) x) t)
    (hpos : ∀ t ∈ D, ∀ x, 0 < w t x) :
    AntitoneOn (fun t => sharedInfo (TheWall.fold (w t))) D := by
  refine arrow_rect_antitoneOn (nbRate p q) (nbRate p q) (fun i i' _ => nbRate_nonneg hp hq i i')
    (fun i i' _ => nbRate_nonneg hp hq i i') (γ := fun t => TheWall.fold (w t)) hD ?_
    (fun t ht => fold_pos (hpos t ht))
  intro t ht z
  have h := hasDerivAt_fold (hw t ht) z
  rw [← fold_netFlow p q (w t), sqRate_eq_rectRate] at h
  exact h

/-- **(d) on the cone.** At a positive cone pattern whose unfolding is a product `u ⊗ u` (a folded
product), the rate of change of the unfolding's shared information along the cone's rate is zero,
for any real `p`, `q`. -/
theorem arrow_cone_zero (p q : ℕ → ℝ) {v : ConeSwitch.Place n → ℝ} (hv : ∀ x, 0 < v x)
    {u : Fin n → ℝ} (hu : TheWall.fold v = prod u u) :
    dShared (TheWall.fold v) (TheWall.fold (netFlow (halfRate p q) v)) = 0 :=
  dShared_eq_zero_of_prod (fold_pos hv) ⟨u, u, hu⟩ _

/-- **(d) on the cone, as a derivative.** Along any curve that obeys the cone's rate at `t₀`, is
positive there and is a folded product there, the unfolding's shared information has derivative
zero at `t₀`. -/
theorem arrow_cone_zero_hasDerivAt (p q : ℕ → ℝ) {w : ℝ → ConeSwitch.Place n → ℝ} {t₀ : ℝ}
    (hw : ∀ x, HasDerivAt (fun t => w t x) (netFlow (halfRate p q) (w t₀) x) t₀)
    (hpos : ∀ x, 0 < w t₀ x) {u : Fin n → ℝ} (hu : TheWall.fold (w t₀) = prod u u) :
    HasDerivAt (fun t => sharedInfo (TheWall.fold (w t))) 0 t₀ := by
  have h := hasDerivAt_sharedInfo (γ := fun t => TheWall.fold (w t)) (hasDerivAt_fold hw)
    (fold_pos hpos)
  rwa [arrow_cone_zero p q hpos hu] at h

end Cone

end

end ObeliskV1.ArrowRate

#print axioms ObeliskV1.ArrowRate.rate_dpi_identity
#print axioms ObeliskV1.ArrowRate.rate_dpi
#print axioms ObeliskV1.ArrowRate.rate_dpi_eq_zero_iff
#print axioms ObeliskV1.ArrowRate.dShared_explicit
#print axioms ObeliskV1.ArrowRate.totals_cancel
#print axioms ObeliskV1.ArrowRate.hasDerivAt_sharedInfo
#print axioms ObeliskV1.ArrowRate.hasDerivAt_sharedInfo_line
#print axioms ObeliskV1.ArrowRate.walker_le
#print axioms ObeliskV1.ArrowRate.dShared_rect_split
#print axioms ObeliskV1.ArrowRate.dShared_rect_le
#print axioms ObeliskV1.ArrowRate.arrow_rect
#print axioms ObeliskV1.ArrowRate.arrow_rect_line
#print axioms ObeliskV1.ArrowRate.arrow_rect_antitoneOn
#print axioms ObeliskV1.ArrowRate.dShared_prod
#print axioms ObeliskV1.ArrowRate.dShared_eq_zero_of_prod
#print axioms ObeliskV1.ArrowRate.dShared_all_zero_iff
#print axioms ObeliskV1.ArrowRate.arrow_cone_le
#print axioms ObeliskV1.ArrowRate.arrow_cone
#print axioms ObeliskV1.ArrowRate.arrow_cone_line
#print axioms ObeliskV1.ArrowRate.arrow_cone_antitoneOn
#print axioms ObeliskV1.ArrowRate.arrow_cone_zero
#print axioms ObeliskV1.ArrowRate.arrow_cone_zero_hasDerivAt
