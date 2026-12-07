import ObeliskV6.Analysis.V1.WeekFacts

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/NeverRaisesInstances.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Instances of §7's [the owner's words; kept in the source repository] equivalence for the tent, the sector and the sweep (tracker #42)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** TC-032
(`theory/changes/TC-032-archive-tent-and-envelope-measure.md`, applied 2026-11-10) archived the tent
and the drawing rules that had been landed on as the basis for drawing the envelope: they are no
longer part of the theory and are kept as a historical artifact. Will: [the owner's words; kept in the source repository] (W-086); and, on the scope, [the owner's words; kept in the source repository] (W-087). Every instance here is for an archived
drawing (the tent `shadowOf`, the sector `Sec`, the sweep `sweep`), with the down and pull witnesses
and the formula calculus of the drawn volume (`tentForm_deriv`, `sweepForm_deriv`). The general
lemmas (`dsq`, `push`, `volume_pos_near`, `neighbourSeparates_of_open`) name no drawing. L3, V, the
State Law and the residual volume are not touched by TC-032 (W-087). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the sector instances (`mem_Sec_push`, `Sec_hW`,
`cone_union_Sec_subset_Cdir`, `volume_cone_union_Sec_ne_top`, `Sec_neighbourSeparates`,
`Sec_neverRaises_iff`, `Sec_straightDown_iff_vertical`, `Sec_down_raises`,
`Sec_not_neverRaises_down`, `Sec_not_containsTargets_down`, `Sec_pull_raises`,
`Sec_not_neverRaises_pull`, `Sec_not_containsTargets_pull`) and two pairing lemmas (`pair_shift`,
`continuous_pair_fromA`). *Do not rest on it:* the tent and sweep instances and every general lemma
(`dsq`, `push`, `volume_pos_near`, `neighbourSeparates_of_open`, `shadowOf_*`, `sweep_*`, the down
and pull witnesses, `Eform`, `tentForm_deriv`, `sweepForm_deriv`; 99 declarations).

The sector drawing `CellRules.Sec` is built on `Interior.Cdir`, which is defined by the pairing's
sign, so every result about `Sec` rests on the angle test even where its statement does not name the
pairing.

Measures along lines from A used here (`distA`) are kept as quantities only: no meaning and no
constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

`WeekFacts.lean` §7 states #31 T3 (`records/runs/20261026-lean-proofs/PACKET.md`) abstractly:
`neverRaises_iff_containsTargets` holds for any union rule hereditary relative to the cone *given*
the separation hypothesis `NeighbourSeparates`. This module **discharges that hypothesis** for the
three candidate drawings `WeekFacts.lean` defines (tent = `shadowOf`, sector = `Sec`, Minkowski
sweep = `sweep`), for every kind of move whose targets stay in the slab, and instantiates the
consequences for straight-down and straight-pull moves. §7's general statements are used, not
changed.

**Status.** Research consequences and candidate-rule facts with proof status only. Nothing here is
a Will ruling, adopts a definition, or selects a drawing rule (the rule is not selected; the tent is
a testing default only). ADDED names (encoding choices, adopted by no build): `dsq`, `push`,
`pullTargets`, the witnesses `downCell`, `downCell'`, `downNb`, `pullCell`, `pullCell'`, `pullNb`,
and the formulas `Eform`, `sweepForm`.

Contents:

1. Tools: a convex region holding a cell and a small ball of the cone has positive volume in every
   open set around the cell (`volume_pos_near`, T3's fact 3).
2. `neighbourSeparates_of_open`: the reduction of `NeighbourSeparates` to an open neighbourhood of
   the target left uncovered. The neighbour is `push ε p`, the cell moved out horizontally by the
   factor `1 + ε` at its own height (not T3's `A + λ(p − A)`; the push stays in the slab for floor
   cells too, so no separate floor case is needed). The cell lies in the push's tent
   (`mem_shadowOf_push`, T3's fact 1); a cell in the cone uses another cone point.
3. Tent: `shadowOf_neighbourSeparates`, `shadowOf_neverRaises_iff` (T3 for the tent, every move).
4. Sector: `Sec_neighbourSeparates`, `Sec_neverRaises_iff`. The sector needs two cases: a target
   farther from A than the cell, and a target whose direction lies outside the cell's fan (a
   half-space accepting the cone and the cell, tilted slightly toward the floor, still accepts the
   pushed cell and rejects a neighbourhood of the target).
5. Sweep: `sweep_neighbourSeparates`, `sweep_neverRaises_iff`.
6. Straight down (#17 F4, T3 (a)): `shadowOf_straightDown_iff_vertical`,
   `Sec_straightDown_iff_vertical`, `sweep_straightDown_iff_vertical` (§7's
   `straightDown_iff_vertical` with the hypothesis discharged). The tent and the sector **fail**
   both forms: `shadowOf_not_neverRaises_down`, `Sec_not_neverRaises_down` (explicit witnesses
   `shadowOf_down_raises`, `Sec_down_raises`: the cell `(2, 0, 1/2)` lowered to `(2, 0, 0)` beside
   the neighbour `(2.1, 0, 1/2)` raises the drawn volume), and `shadowOf_not_containsTargets_down`,
   `Sec_not_containsTargets_down`. The sweep satisfies both (`sweep_neverRaises_down` in
   `WeekFacts.lean`, `sweep_containsTargets_down`).
7. Straight pull toward the cone (#10, T3 (b)): `pullTargets`; the tent and the sweep satisfy both
   forms (`shadowOf_neverRaises_pull`, `sweep_neverRaises_pull`); the sector fails both
   (`Sec_not_neverRaises_pull` with witness `Sec_pull_raises`: the cell `(3/4, 0, 1/2)`, nearer A
   than the rim, pulled halfway to the rim point `(1, 0, 0)` beside the neighbour `(0.825, 0, 1/2)`;
   `Sec_not_containsTargets_pull`).
8. Formula calculus (#17 F2, #31 T2): `hasDerivAt_mul_Eform`, `tentForm_deriv`, `sweepForm_deriv`.
   These are about the closed-form **formulas**; Lean does not connect them to drawn volumes.

**Encoding notes.** `NeverRaises` compares drawn volumes of `unionRule W`, as in §7; for cells in
the slab `unionRule Sec` is the sector rule's drawn region (`drawn_sector_eq`), and
`unionRule shadowOf` is the tent rule's (`drawn_shadow_eq_unionRule`). Admissible cells are the
slab (`(· ∈ slab)`), and every move's targets are assumed to lie in the slab (`hM`), as T3 assumes.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1 Metric
open scoped Pointwise

noncomputable section

/-! ## 1. Tools: a piece of positive volume next to a cell -/

lemma ball_combo_subset {S : Set Point} (hS : Convex ℝ S) {q c : Point} {ρ s : ℝ}
    (hq : q ∈ S) (hc : ball c ρ ⊆ S) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ball ((1 - s) • q + s • c) (s * ρ) ⊆ S := by
  intro y hy
  have hk : c + s⁻¹ • (y - ((1 - s) • q + s • c)) ∈ ball c ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
    rw [mem_ball, dist_eq_norm] at hy
    rw [inv_mul_lt_iff₀ hs0]; exact hy
  have := hS hq (hc hk) (sub_nonneg.2 hs1) hs0.le (by ring)
  convert this using 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]; abel

lemma exists_ball_near {S V : Set Point} (hS : Convex ℝ S) {q c : Point} {ρ : ℝ} (hρ : 0 < ρ)
    (hq : q ∈ S) (hc : ball c ρ ⊆ S) (hV : IsOpen V) (hqV : q ∈ V) :
    ∃ m δ, 0 < δ ∧ ball m δ ⊆ S ∩ V := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV q hqV
  have hD : 0 < ‖c - q‖ + ρ := by positivity
  set s := min 1 (r / (2 * (‖c - q‖ + ρ))) with hsdef
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsr : s * (‖c - q‖ + ρ) ≤ r / 2 := by
    calc s * (‖c - q‖ + ρ) ≤ (r / (2 * (‖c - q‖ + ρ))) * (‖c - q‖ + ρ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
      _ = r / 2 := by field_simp
  refine ⟨(1 - s) • q + s • c, s * ρ, mul_pos hs0 hρ, fun y hy =>
    ⟨ball_combo_subset hS hq hc hs0 hs1 hy, hrV ?_⟩⟩
  rw [mem_ball, dist_eq_norm] at hy ⊢
  have e : (1 - s) • q + s • c - q = s • (c - q) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have h1 : ‖y - q‖ ≤ ‖y - ((1 - s) • q + s • c)‖ + ‖(1 - s) • q + s • c - q‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [e, norm_smul, Real.norm_of_nonneg hs0.le] at h1
  nlinarith

/-- Squared distance from A, `‖x‖² + (1 − h)²` (the square of `distA`). -/
def dsq (x : Point) : ℝ := ‖x.1‖ ^ 2 + (1 - x.2) ^ 2

lemma continuous_dsq : Continuous dsq := by
  unfold dsq
  exact (continuous_fst.norm.pow 2).add ((continuous_const.sub continuous_snd).pow 2)

lemma dsq_pos_of_not_mem_cone {q : Point} (hq : q ∉ cone) : 0 < dsq q := by
  unfold dsq
  by_contra h
  rw [not_lt] at h
  have h1 : ‖q.1‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (1 - q.2)]) (sq_nonneg _)
  have h2 : (1 - q.2) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖q.1‖]) (sq_nonneg _)
  have hn : ‖q.1‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
  have hh : 1 - q.2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  exact hq ⟨by linarith, by linarith, by rw [hn]; linarith⟩

/-- A small ball inside the cone, near A, no farther from A than a given positive distance. -/
lemma exists_cone_ball {D : ℝ} (hD : 0 < D) :
    ∃ c ρ, 0 < ρ ∧ ball c ρ ⊆ cone ∧ ∀ x ∈ ball c ρ, dsq x ≤ D := by
  set η := min (1 / 2 : ℝ) (D / 2) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ D / 2 := min_le_right _ _
  have hηsq : η ^ 2 ≤ D / 4 := by nlinarith
  have key : ∀ x ∈ ball ((0 : Plane), 1 - η) (η / 4),
      ‖x.1‖ < η / 4 ∧ 1 - 5 * η / 4 < x.2 ∧ x.2 < 1 - 3 * η / 4 := by
    intro x hx
    rw [mem_ball, Prod.dist_eq] at hx
    have h1 : dist x.1 0 < η / 4 := lt_of_le_of_lt (le_max_left _ _) hx
    have h2 : dist x.2 (1 - η) < η / 4 := lt_of_le_of_lt (le_max_right _ _) hx
    rw [dist_zero_right] at h1
    rw [Real.dist_eq, abs_lt] at h2
    exact ⟨h1, by linarith, by linarith⟩
  refine ⟨((0 : Plane), 1 - η), η / 4, by positivity, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key x hx
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3⟩ := key x hx
    unfold dsq
    have a1 : ‖x.1‖ ^ 2 ≤ (η / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    have a2 : (1 - x.2) ^ 2 ≤ (5 * η / 4) ^ 2 := by nlinarith
    nlinarith

/-- **A cell's region has volume next to the cell.** For a convex region `S` holding a cell `q`
outside the cone and every cone point no farther from A than `q`, every open set around `q` meets
`S` in positive volume. -/
lemma volume_pos_near {S V : Set Point} (hS : Convex ℝ S) {q : Point} (hqc : q ∉ cone)
    (hq : q ∈ S) (hcone : ∀ x ∈ cone, dsq x ≤ dsq q → x ∈ S) (hV : IsOpen V) (hqV : q ∈ V) :
    0 < volume (S ∩ V) := by
  obtain ⟨c, ρ, hρ, hcK, hcd⟩ := exists_cone_ball (dsq_pos_of_not_mem_cone hqc)
  obtain ⟨m, δ, hδ, hm⟩ := exists_ball_near hS hρ hq
    (fun x hx => hcone x (hcK hx) (hcd x hx)) hV hqV
  exact lt_of_lt_of_le (measure_ball_pos volume m hδ) (measure_mono hm)

/-! ## 2. From a separating neighbour to `NeighbourSeparates` -/

/-- Reduction used for all three drawings: if, for every cell in the slab and every slab target
outside its region and the cone, some other slab cell covers the cell's region, draws a measurable
finite-volume region and keeps an open neighbourhood of the target uncovered, then
`NeighbourSeparates` holds for every move whose targets lie in the slab. -/
theorem neighbourSeparates_of_open {W M : Point → Set Point}
    (hM : ∀ p, p ∈ slab → M p ⊆ slab) (hconv : ∀ q, Convex ℝ (W q))
    (hself : ∀ q ∈ slab, q ∈ W q) (hcone : ∀ q, ∀ x ∈ cone, dsq x ≤ dsq q → x ∈ W q)
    (hnb : ∀ p ∈ slab, ∀ q ∈ slab, q ∉ cone ∪ W p → ∃ o ∈ slab, o ≠ p ∧ W p ⊆ cone ∪ W o ∧
      MeasurableSet (cone ∪ W o) ∧ volume (cone ∪ W o) ≠ ⊤ ∧
      ∃ V : Set Point, IsOpen V ∧ q ∈ V ∧ Disjoint V (cone ∪ W o)) :
    NeighbourSeparates W (· ∈ slab) M := by
  intro p hp q hqM hqc
  have hqs : q ∈ slab := hM p hp hqM
  obtain ⟨o, ho, hop, hcov, hmeas, hfin, V, hV, hqV, hdis⟩ := hnb p hp q hqs hqc
  refine ⟨o, ho, hop, hcov, hmeas, hfin, ?_⟩
  have hqK : q ∉ cone := fun h => hqc (Or.inl h)
  refine lt_of_lt_of_le (volume_pos_near (hconv q) hqK (hself q hqs) (hcone q) hV hqV)
    (measure_mono fun x hx => ⟨hx.1, fun hx' => Set.disjoint_left.1 hdis hx.2 hx'⟩)

lemma cone_subset_slab : cone ⊆ slab := fun _ hx => ⟨hx.1, hx.2.1⟩

lemma cone_subset_tube_one : cone ⊆ tube 1 :=
  fun _ hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2, hx.1]⟩

lemma volume_cone_ne_top : volume cone ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_tube_ne_top 1 zero_le_one) (measure_mono cone_subset_tube_one)

/-- The neighbour step for a cell in the cone: another cone point serves. -/
lemma neighbour_of_mem_cone {W : Point → Set Point} (hWc : ∀ x ∈ cone, W x ⊆ cone)
    {p q : Point} (hpK : p ∈ cone) (hqK : q ∉ cone) :
    ∃ o ∈ slab, o ≠ p ∧ W p ⊆ cone ∪ W o ∧ MeasurableSet (cone ∪ W o) ∧
      volume (cone ∪ W o) ≠ ⊤ ∧ ∃ V : Set Point, IsOpen V ∧ q ∈ V ∧ Disjoint V (cone ∪ W o) := by
  have hb : (((0 : Plane), (0 : ℝ)) : Point) ∈ cone := by
    refine ⟨le_refl _, zero_le_one, ?_⟩
    show ‖(0 : Plane)‖ ≤ 1 - 0
    simp
  obtain ⟨o, hoK, hop⟩ : ∃ o ∈ cone, o ≠ p := by
    by_cases h : p = apexPt
    · refine ⟨((0 : Plane), (0 : ℝ)), hb, ?_⟩
      rw [h]; intro he
      have := congrArg Prod.snd he
      simp [apexPt] at this
    · exact ⟨apexPt, apex_mem_cone, Ne.symm h⟩
  have e : cone ∪ W o = cone := Set.union_eq_left.2 (hWc o hoK)
  refine ⟨o, cone_subset_slab hoK, hop, (hWc p hpK).trans Set.subset_union_left, ?_, ?_,
    coneᶜ, cone_isClosed.isOpen_compl, hqK, ?_⟩
  · rw [e]; exact cone_isClosed.measurableSet
  · rw [e]; exact volume_cone_ne_top
  · rw [e]; exact disjoint_compl_left

/-- ADDED (the neighbour of T3's fact 1, chosen to stay in the slab): the cell pushed outward
horizontally by the factor `1 + ε`, at the same height. -/
def push (ε : ℝ) (p : Point) : Point := ((1 + ε) • p.1, p.2)

lemma push_mem_slab {ε : ℝ} {p : Point} (hp : p ∈ slab) : push ε p ∈ slab := hp

lemma fst_ne_zero_of_not_mem_cone {p : Point} (hp : p ∈ slab) (hpK : p ∉ cone) : p.1 ≠ 0 := by
  intro h
  exact hpK ⟨hp.1, hp.2, by rw [h, norm_zero]; linarith [hp.2]⟩

lemma push_ne {ε : ℝ} (hε : 0 < ε) {p : Point} (h : p.1 ≠ 0) : push ε p ≠ p := by
  intro he
  have h1 : (1 + ε) • p.1 = p.1 := congrArg Prod.fst he
  have : ε • p.1 = 0 := by
    have h2 := sub_eq_zero.2 h1
    rwa [add_smul, one_smul, add_sub_cancel_left] at h2
  rcases smul_eq_zero.1 this with h' | h'
  · exact hε.ne' h'
  · exact h h'

lemma norm_push_sub {ε : ℝ} (hε : 0 ≤ ε) (p : Point) : ‖push ε p - p‖ = ε * ‖p.1‖ := by
  have e : push ε p - p = (ε • p.1, 0) := by
    ext1
    · show (1 + ε) • p.1 - p.1 = ε • p.1
      rw [add_smul, one_smul, add_sub_cancel_left]
    · show p.2 - p.2 = 0
      ring
  rw [e, Prod.norm_def, norm_smul, Real.norm_of_nonneg hε, norm_zero]
  exact max_eq_left (by positivity)

/-- The cell lies in the tent of its push: it is a convex combination of the push and the axis
point at its own height. -/
lemma mem_shadowOf_push {ε : ℝ} (hε : 0 ≤ ε) {p : Point} (hp : p ∈ slab) :
    p ∈ shadowOf (push ε p) := by
  have hax : (((0 : Plane), p.2) : Point) ∈ cone := ⟨hp.1, hp.2, by simp; linarith [hp.2]⟩
  have h1 : 0 < 1 + ε := by linarith
  have hc := convex_convexHull ℝ ({push ε p} ∪ cone)
    (subset_convexHull ℝ _ (Or.inl rfl)) (subset_convexHull ℝ _ (Or.inr hax))
    (inv_nonneg.2 h1.le) (div_nonneg hε h1.le) (by field_simp)
  have e : p = (1 + ε)⁻¹ • push ε p + (ε / (1 + ε)) • (((0 : Plane), p.2) : Point) := by
    ext1
    · show p.1 = (1 + ε)⁻¹ • (1 + ε) • p.1 + (ε / (1 + ε)) • (0 : Plane)
      rw [smul_smul, inv_mul_cancel₀ h1.ne', one_smul, smul_zero, add_zero]
    · show p.2 = (1 + ε)⁻¹ * p.2 + (ε / (1 + ε)) * p.2
      field_simp
  rw [← e] at hc; exact hc

/-- A convex region containing the cone and a point lies within its convex closure. -/
lemma shadowOf_subset_of_convex {S : Set Point} (hS : Convex ℝ S) {p : Point} (hp : p ∈ S)
    (hK : cone ⊆ S) : shadowOf p ⊆ S :=
  convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 hp) hK) hS

/-- The `δ`-neighbourhood (by an explicit nearby point) of a convex set is convex. -/
lemma convex_near {S : Set Point} (hS : Convex ℝ S) (δ : ℝ) :
    Convex ℝ {y : Point | ∃ y' ∈ S, ‖y - y'‖ ≤ δ} := by
  rintro x ⟨x', hx', hx⟩ y ⟨y', hy', hy⟩ a b ha hb hab
  refine ⟨a • x' + b • y', hS hx' hy' ha hb hab, ?_⟩
  have e : a • x + b • y - (a • x' + b • y') = a • (x - x') + b • (y - y') := by
    rw [smul_sub, smul_sub]; abel
  rw [e]
  calc ‖a • (x - x') + b • (y - y')‖ ≤ ‖a • (x - x')‖ + ‖b • (y - y')‖ := norm_add_le _ _
    _ = a * ‖x - x'‖ + b * ‖y - y'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * δ + b * δ := by gcongr
    _ = δ := by rw [← add_mul, hab, one_mul]

/-- If every point of a region `T` lies within `δ` of a closed set `F` missing `q` by more than
`2δ`, an open ball about `q` misses `T`. -/
lemma ball_disjoint_of_near {F T : Set Point} {q : Point} {r δ : ℝ}
    (hr : ball q r ∩ F = ∅) (hT : ∀ y ∈ T, ∃ y' ∈ F, ‖y - y'‖ ≤ δ) (hδ : δ < r / 2) :
    Disjoint (ball q (r / 2)) T := by
  rw [Set.disjoint_left]
  intro y hy hyT
  obtain ⟨y', hy', hyy⟩ := hT y hyT
  have : y' ∈ ball q r ∩ F := by
    refine ⟨?_, hy'⟩
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have := norm_sub_le_norm_sub_add_norm_sub y' y q
    rw [norm_sub_rev y' y] at this
    linarith
  rw [hr] at this
  exact this

lemma exists_ball_disjoint {F : Set Point} (hF : IsClosed F) {q : Point} (hq : q ∉ F) :
    ∃ r > 0, ball q r ∩ F = ∅ := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hF.isOpen_compl q hq
  exact ⟨r, hr, Set.eq_empty_iff_forall_notMem.2 fun x hx => hsub hx.1 hx.2⟩

/-! ## 3. The tent: T3's separation step, and the equivalence for every move -/

lemma isCompact_shadowOf (p : Point) : IsCompact (shadowOf p) := by
  unfold shadowOf
  rw [Set.singleton_union, convexHull_insert ⟨apexPt, apex_mem_cone⟩, convex_cone.convexHull_eq]
  exact isCompact_join_point p cone_isCompact

lemma cone_subset_shadowOf (p : Point) : cone ⊆ shadowOf p :=
  fun _ hx => subset_convexHull ℝ _ (Or.inr hx)

lemma mem_shadowOf_self (p : Point) : p ∈ shadowOf p := subset_convexHull ℝ _ (Or.inl rfl)

lemma cone_union_shadowOf (p : Point) : cone ∪ shadowOf p = shadowOf p :=
  Set.union_eq_right.2 (cone_subset_shadowOf p)

lemma tube_mono {R R' : ℝ} (h : R ≤ R') : tube R ⊆ tube R' :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans h⟩

lemma shadowOf_subset_tube {p : Point} (hp : p ∈ slab) : shadowOf p ⊆ tube (max ‖p.1‖ 1) :=
  shadowOf_subset_of_convex (convex_tube _) ⟨hp.1, hp.2, le_max_left _ _⟩
    (cone_subset_tube_one.trans (tube_mono (le_max_right _ _)))

lemma volume_shadowOf_ne_top {p : Point} (hp : p ∈ slab) : volume (shadowOf p) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_tube_ne_top _ (le_trans zero_le_one (le_max_right _ _)))
    (measure_mono (shadowOf_subset_tube hp))

/-- Every point of the tent of the pushed cell lies within `ε‖p.1‖` of the cell's own tent. -/
lemma shadowOf_push_near {ε : ℝ} (hε : 0 ≤ ε) (p : Point) :
    ∀ y ∈ shadowOf (push ε p), ∃ y' ∈ shadowOf p, ‖y - y'‖ ≤ ε * ‖p.1‖ :=
  shadowOf_subset_of_convex (convex_near (convex_convexHull ℝ _) _)
    ⟨p, mem_shadowOf_self p, (norm_push_sub hε p).le⟩
    (fun x hx => ⟨x, cone_subset_shadowOf p hx, by rw [sub_self, norm_zero]; positivity⟩)

lemma shadowOf_hW : ∀ p q, q ∈ shadowOf p → shadowOf q ⊆ cone ∪ shadowOf p :=
  fun p q hq => (shadowOf_hereditary.2 p q hq).trans Set.subset_union_right

lemma eps_bound {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    0 < r / (4 * (a + 1)) ∧ r / (4 * (a + 1)) * a < r / 2 := by
  have h1 : 0 < a + 1 := by linarith
  refine ⟨by positivity, ?_⟩
  have e : r / (4 * (a + 1)) * (a + 1) = r / 4 := by field_simp
  have : r / (4 * (a + 1)) * a ≤ r / (4 * (a + 1)) * (a + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Research consequence (#31 T3's separation step, fact 1–3, **proved for the tent**): for every
kind of move whose targets stay in the slab, a neighbour pushed just beyond the cell covers the
cell's tent and leaves a piece of positive volume of the target's tent uncovered. -/
theorem shadowOf_neighbourSeparates {M : Point → Set Point} (hM : ∀ p, p ∈ slab → M p ⊆ slab) :
    NeighbourSeparates shadowOf (· ∈ slab) M := by
  refine neighbourSeparates_of_open hM (fun q => convex_convexHull ℝ _)
    (fun q _ => mem_shadowOf_self q) (fun q x hx _ => cone_subset_shadowOf q hx) ?_
  intro p hp q _ hqc
  have hqK : q ∉ cone := fun h => hqc (Or.inl h)
  by_cases hpK : p ∈ cone
  · exact neighbour_of_mem_cone shadowOf_cone hpK hqK
  have hp1 := fst_ne_zero_of_not_mem_cone hp hpK
  have hqp : q ∉ shadowOf p := fun h => hqc (Or.inr h)
  obtain ⟨r, hr, hrF⟩ := exists_ball_disjoint (isCompact_shadowOf p).isClosed hqp
  obtain ⟨hε, hεr⟩ := eps_bound hr (norm_nonneg p.1)
  set ε := r / (4 * (‖p.1‖ + 1))
  refine ⟨push ε p, push_mem_slab hp, push_ne hε hp1, shadowOf_hW _ _ (mem_shadowOf_push hε.le hp),
    ?_, ?_, ball q (r / 2), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  · rw [cone_union_shadowOf]; exact (isCompact_shadowOf _).isClosed.measurableSet
  · rw [cone_union_shadowOf]; exact volume_shadowOf_ne_top (push_mem_slab hp)
  · rw [cone_union_shadowOf]
    exact ball_disjoint_of_near hrF (shadowOf_push_near hε.le p) hεr

/-- Research consequence (#31 T3, **the tent**): for every kind of move whose targets stay in the
slab, "the move never raises the drawn volume, in any configuration" is the same statement as
"each cell's tent, with the cone, holds the move's targets". -/
theorem shadowOf_neverRaises_iff {M : Point → Set Point} (hM : ∀ p, p ∈ slab → M p ⊆ slab) :
    NeverRaises shadowOf (· ∈ slab) M ↔ ContainsTargets shadowOf (· ∈ slab) M :=
  neverRaises_iff_containsTargets shadowOf_hW shadowOf_cone (shadowOf_neighbourSeparates hM)

/-! ## 4. The sector: T3's separation step, and the equivalence for every move -/

lemma dsq_push (ε : ℝ) (p : Point) (hε : -1 ≤ ε) :
    dsq (push ε p) = (1 + ε) ^ 2 * ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 := by
  show ‖(1 + ε) • p.1‖ ^ 2 + (1 - p.2) ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]

lemma mem_Sec_push {ε : ℝ} (hε : 0 ≤ ε) {p : Point} (hp : p ∈ slab) : p ∈ Sec (push ε p) := by
  refine ⟨hp, shadowOf_subset_Cdir _ (mem_shadowOf_push hε hp), distA_le_distA_iff.2 ?_⟩
  change dsq p ≤ dsq (push ε p)
  rw [dsq_push ε p (by linarith)]
  unfold dsq
  have : 1 ≤ (1 + ε) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖p.1‖]

lemma Sec_hW : ∀ p q, q ∈ Sec p → Sec q ⊆ cone ∪ Sec p :=
  fun _ _ hq => (Sec_hereditary hq).trans Set.subset_union_right

lemma cone_union_Sec_subset_Cdir (o : Point) : cone ∪ Sec o ⊆ Cdir {o} :=
  Set.union_subset (cone_subset_Cdir {o}) fun _ hx => hx.2.1

lemma volume_cone_union_Sec_ne_top (o : Point) : volume (cone ∪ Sec o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (volume_tube_ne_top (max (distA o) 1)
    (le_trans zero_le_one (le_max_right _ _))) (measure_mono (Set.union_subset ?_ ?_))
  · exact cone_subset_tube_one.trans (tube_mono (le_max_right _ _))
  · exact (Sec_subset_tube o).trans (tube_mono (le_max_left _ _))

lemma pair_shift (r : Point) (δ : ℝ) (x : Point) :
    pair (fromA ((r.1, r.2 - δ) : Point)) (fromA x) = pair (fromA r) (fromA x) + δ * (1 - x.2) := by
  show inner ℝ r.1 x.1 + (1 - (r.2 - δ)) * (1 - x.2) = inner ℝ r.1 x.1 + (1 - r.2) * (1 - x.2) + _
  ring

lemma continuous_pair_fromA (r : Point) : Continuous fun x : Point => pair (fromA r) (fromA x) := by
  show Continuous fun x : Point => inner ℝ r.1 x.1 + (1 - r.2) * (1 - x.2)
  exact (continuous_const.inner continuous_fst).add
    (continuous_const.mul (continuous_const.sub continuous_snd))

/-- Research consequence (#31 T3's separation step, **proved for the sector**): for every kind of
move whose targets stay in the slab, a neighbour pushed just beyond the cell covers the cell's
sector and leaves a piece of positive volume of the target's sector uncovered. Two cases: the
target is farther from A than the cell (the push is small enough to stay nearer A than the
target), or the target's direction lies outside the cell's fan (a half-space that accepts the
cone and the cell, tilted slightly, still accepts the pushed cell and rejects a neighbourhood of
the target). Floor cells are covered by the same horizontal push. -/
theorem Sec_neighbourSeparates {M : Point → Set Point} (hM : ∀ p, p ∈ slab → M p ⊆ slab) :
    NeighbourSeparates Sec (· ∈ slab) M := by
  refine neighbourSeparates_of_open hM convex_Sec (fun q hq => mem_Sec_self hq)
    (fun q x hx hd => ⟨cone_subset_slab hx, cone_subset_Cdir {q} hx, distA_le_distA_iff.2 hd⟩) ?_
  intro p hp q hq hqc
  have hqK : q ∉ cone := fun h => hqc (Or.inl h)
  by_cases hpK : p ∈ cone
  · exact neighbour_of_mem_cone (fun x hx => Sec_subset_cone hx) hpK hqK
  have hp1 := fst_ne_zero_of_not_mem_cone hp hpK
  have hqS : q ∉ Sec p := fun h => hqc (Or.inr h)
  have common : ∀ ε, 0 < ε → ∀ V : Set Point, IsOpen V → q ∈ V →
      Disjoint V (cone ∪ Sec (push ε p)) →
      ∃ o ∈ slab, o ≠ p ∧ Sec p ⊆ cone ∪ Sec o ∧ MeasurableSet (cone ∪ Sec o) ∧
        volume (cone ∪ Sec o) ≠ ⊤ ∧
        ∃ V : Set Point, IsOpen V ∧ q ∈ V ∧ Disjoint V (cone ∪ Sec o) :=
    fun ε hε V hV hqV hdis => ⟨push ε p, push_mem_slab hp, push_ne hε hp1,
      Sec_hW _ _ (mem_Sec_push hε.le hp), (cone_isClosed.union (isClosed_Sec _)).measurableSet,
      volume_cone_union_Sec_ne_top _, V, hV, hqV, hdis⟩
  by_cases hd : dsq q ≤ dsq p
  · -- the target's direction is outside the cell's fan
    have hqC : q ∉ Cdir {p} := fun h => hqS ⟨hq, h, distA_le_distA_iff.2 hd⟩
    have hqC' : ¬ ∀ r : Point, (∀ x ∈ cone ∪ {p}, 0 ≤ pair (fromA r) (fromA x)) →
        0 ≤ pair (fromA r) (fromA q) := hqC
    obtain ⟨r, hr⟩ := not_forall.1 hqC'
    obtain ⟨hracc, hrq⟩ := Classical.not_imp.1 hr
    rw [not_le] at hrq
    set κ := -pair (fromA r) (fromA q) with hκ
    have hκ0 : 0 < κ := by linarith
    set δ := κ / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    set ε := min 1 (δ / (|1 - r.2| + 1)) with hεdef
    have hab : 0 < |1 - r.2| + 1 := by positivity
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hεδ : ε * (|1 - r.2| + 1) ≤ δ := by
      calc ε * (|1 - r.2| + 1) ≤ δ / (|1 - r.2| + 1) * (|1 - r.2| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hab.le
        _ = δ := by field_simp
    set r' : Point := (r.1, r.2 - δ)
    have hacc : ∀ x ∈ cone ∪ {push ε p}, 0 ≤ pair (fromA r') (fromA x) := by
      rintro x (hx | hx)
      · rw [pair_shift]
        have := hracc x (Or.inl hx)
        have : 0 ≤ 1 - x.2 := by linarith [hx.2.1]
        positivity
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have hP := hracc p (Or.inr rfl)
        have e1 : pair (fromA r') (fromA (push ε p)) =
            (1 + ε) * pair (fromA r) (fromA p) + (1 - p.2) * (δ - ε * (1 - r.2)) := by
          show inner ℝ r.1 ((1 + ε) • p.1) + (1 - (r.2 - δ)) * (1 - p.2) =
            (1 + ε) * (inner ℝ r.1 p.1 + (1 - r.2) * (1 - p.2)) + _
          rw [inner_smul_right]
          ring
        rw [e1]
        have h1 : ε * (1 - r.2) ≤ δ := by
          have := le_abs_self (1 - r.2)
          nlinarith
        have h2 : 0 ≤ 1 - p.2 := by linarith [hp.2]
        have : 0 ≤ (1 - p.2) * (δ - ε * (1 - r.2)) := mul_nonneg h2 (by linarith)
        have : 0 ≤ (1 + ε) * pair (fromA r) (fromA p) := mul_nonneg (by linarith) hP
        linarith
    refine common ε hε0 {x | pair (fromA r') (fromA x) < 0}
      (isOpen_lt (continuous_pair_fromA r') continuous_const) ?_ ?_
    · show pair (fromA r') (fromA q) < 0
      rw [pair_shift]
      have : δ * (1 - q.2) ≤ δ := by
        have := hq.1
        nlinarith
      linarith
    · rw [Set.disjoint_left]
      intro x hxV hx
      exact not_le.2 hxV (cone_union_Sec_subset_Cdir _ hx r' hacc)
  · -- the target is farther from A than the cell
    rw [not_le] at hd
    set g := dsq q - dsq p with hg
    have hg0 : 0 < g := by linarith
    set ε := min 1 (g / (4 * (‖p.1‖ ^ 2 + 1))) with hεdef
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεg : ε * (‖p.1‖ ^ 2 + 1) ≤ g / 4 := by
      calc ε * (‖p.1‖ ^ 2 + 1) ≤ g / (4 * (‖p.1‖ ^ 2 + 1)) * (‖p.1‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = g / 4 := by field_simp
    have hdo : dsq (push ε p) < dsq q := by
      rw [dsq_push ε p (by linarith)]
      have : dsq p = ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 := rfl
      have hsq : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
      have : (1 + ε) ^ 2 * ‖p.1‖ ^ 2 ≤ (1 + 3 * ε) * ‖p.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      nlinarith [sq_nonneg ‖p.1‖]
    refine common ε hε0 ({x | dsq (push ε p) < dsq x} ∩ coneᶜ)
      ((isOpen_lt continuous_const continuous_dsq).inter cone_isClosed.isOpen_compl) ⟨hdo, hqK⟩ ?_
    rw [Set.disjoint_left]
    rintro x ⟨hxd, hxK⟩ (hx | hx)
    · exact hxK hx
    · exact not_le.2 hxd (distA_le_distA_iff.1 hx.2.2)

/-- Research consequence (#31 T3, **the sector**): for every kind of move whose targets stay in
the slab, "the move never raises the drawn volume, in any configuration" is the same statement as
"each cell's sector, with the cone, holds the move's targets". -/
theorem Sec_neverRaises_iff {M : Point → Set Point} (hM : ∀ p, p ∈ slab → M p ⊆ slab) :
    NeverRaises Sec (· ∈ slab) M ↔ ContainsTargets Sec (· ∈ slab) M :=
  neverRaises_iff_containsTargets Sec_hW (fun _ hq => Sec_subset_cone hq) (Sec_neighbourSeparates hM)

/-! ## 5. The sweep: T3's separation step, and the equivalence for every move -/

lemma cone_subset_sweep (p : Point) : cone ⊆ sweep p := by
  intro x hx
  refine ⟨cone_subset_slab hx, 0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
  rw [zero_smul, sub_zero, zero_mul, sub_zero]
  exact hx.2.2

lemma cone_union_sweep (p : Point) : cone ∪ sweep p = sweep p :=
  Set.union_eq_right.2 (cone_subset_sweep p)

lemma isClosed_slab : IsClosed slab :=
  (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const)

lemma isClosed_sweep (p : Point) : IsClosed (sweep p) := by
  rw [sweep_eq]
  refine IsClosed.inter ?_ isClosed_slab
  have hv : IsClosed vcone := isClosed_le (continuous_norm.comp continuous_fst) continuous_snd.neg
  have hs : IsCompact (segment ℝ apexPt p) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  exact hv.add_left_of_isCompact hs

lemma sweep_subset_tube {o : Point} (ho : o ∈ slab) : sweep o ⊆ tube (‖o.1‖ + 1) := by
  rintro y ⟨hy, t, ⟨ht0, ht1⟩, hyt⟩
  refine ⟨hy.1, hy.2, ?_⟩
  have h1 : ‖y.1‖ ≤ ‖y.1 - t • o.1‖ + t * ‖o.1‖ := by
    calc ‖y.1‖ = ‖(y.1 - t • o.1) + t • o.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.1 - t • o.1‖ + ‖t • o.1‖ := norm_add_le _ _
      _ = ‖y.1 - t • o.1‖ + t * ‖o.1‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
  have h2 : t * ‖o.1‖ ≤ ‖o.1‖ := mul_le_of_le_one_left (norm_nonneg _) ht1
  have h3 : 0 ≤ t * (1 - o.2) := mul_nonneg ht0 (by linarith [ho.2])
  linarith [hy.1]

lemma mem_sweep_push {ε : ℝ} (hε : 0 ≤ ε) {p : Point} (hp : p ∈ slab) : p ∈ sweep (push ε p) :=
  shadowOf_subset_of_convex (convex_sweep _) (mem_sweep_self (push_mem_slab hp))
    (cone_subset_sweep _) (mem_shadowOf_push hε hp)

/-- Every point of the pushed cell's sweep lies within `ε‖p.1‖` of the cell's own sweep (shift
it back horizontally along the segment). -/
lemma sweep_push_near {ε : ℝ} (hε : 0 ≤ ε) (p : Point) :
    ∀ y ∈ sweep (push ε p), ∃ y' ∈ sweep p, ‖y - y'‖ ≤ ε * ‖p.1‖ := by
  rintro y ⟨hy, t, ⟨ht0, ht1⟩, hyt⟩
  refine ⟨(y.1 - (t * ε) • p.1, y.2), ⟨hy, t, ⟨ht0, ht1⟩, ?_⟩, ?_⟩
  · have e : (y.1 - (t * ε) • p.1) - t • p.1 = y.1 - t • (1 + ε) • p.1 := by
      rw [smul_smul, mul_add, mul_one, add_smul]; abel
    show ‖(y.1 - (t * ε) • p.1) - t • p.1‖ ≤ 1 - t * (1 - p.2) - y.2
    rw [e]; exact hyt
  · have e : y - ((y.1 - (t * ε) • p.1, y.2) : Point) = ((t * ε) • p.1, 0) := by
      ext1
      · show y.1 - (y.1 - (t * ε) • p.1) = (t * ε) • p.1
        abel
      · show y.2 - y.2 = 0
        ring
    rw [e, Prod.norm_def, norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 hε), norm_zero,
      max_eq_left (by positivity)]
    have : t * ε ≤ ε := mul_le_of_le_one_left hε ht1
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

lemma sweep_hW : ∀ p q, q ∈ sweep p → sweep q ⊆ cone ∪ sweep p :=
  fun _ _ hq => (sweep_hereditary hq).trans Set.subset_union_right

/-- Research consequence (#31 T3's separation step, **proved for the sweep**): for every kind of
move whose targets stay in the slab, a neighbour pushed just beyond the cell covers the cell's
sweep and leaves a piece of positive volume of the target's sweep uncovered. -/
theorem sweep_neighbourSeparates {M : Point → Set Point} (hM : ∀ p, p ∈ slab → M p ⊆ slab) :
    NeighbourSeparates sweep (· ∈ slab) M := by
  refine neighbourSeparates_of_open hM convex_sweep (fun q hq => mem_sweep_self hq)
    (fun q x hx _ => cone_subset_sweep q hx) ?_
  intro p hp q _ hqc
  have hqK : q ∉ cone := fun h => hqc (Or.inl h)
  by_cases hpK : p ∈ cone
  · exact neighbour_of_mem_cone (fun _ hx => sweep_cone hx) hpK hqK
  have hp1 := fst_ne_zero_of_not_mem_cone hp hpK
  have hqp : q ∉ sweep p := fun h => hqc (Or.inr h)
  obtain ⟨r, hr, hrF⟩ := exists_ball_disjoint (isClosed_sweep p) hqp
  obtain ⟨hε, hεr⟩ := eps_bound hr (norm_nonneg p.1)
  set ε := r / (4 * (‖p.1‖ + 1))
  refine ⟨push ε p, push_mem_slab hp, push_ne hε hp1, sweep_hW _ _ (mem_sweep_push hε.le hp),
    ?_, ?_, ball q (r / 2), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  · rw [cone_union_sweep]; exact (isClosed_sweep _).measurableSet
  · rw [cone_union_sweep]
    exact ne_top_of_le_ne_top (volume_tube_ne_top _ (by positivity))
      (measure_mono (sweep_subset_tube (push_mem_slab hp)))
  · rw [cone_union_sweep]
    exact ball_disjoint_of_near hrF (sweep_push_near hε.le p) hεr

/-- Research consequence (#31 T3, **the sweep**): for every kind of move whose targets stay in
the slab, "the move never raises the drawn volume, in any configuration" is the same statement as
"each cell's sweep, with the cone, holds the move's targets". -/
theorem sweep_neverRaises_iff {M : Point → Set Point} (hM : ∀ p, p ∈ slab → M p ⊆ slab) :
    NeverRaises sweep (· ∈ slab) M ↔ ContainsTargets sweep (· ∈ slab) M :=
  neverRaises_iff_containsTargets sweep_hW (fun _ hq => sweep_cone hq) (sweep_neighbourSeparates hM)

/-! ## 6. Straight down (#17 F4, #31 T3 consequence (a)) -/

lemma downTargets_subset_slab : ∀ p, p ∈ slab → downTargets p ⊆ slab := by
  rintro p hp x ⟨-, h, h0, hh, rfl⟩
  exact ⟨h0, hh.trans hp.2⟩

/-- Research consequence (#31 T3 (a), the converse of #17 F4, **tent**): §7's
`straightDown_iff_vertical` with its separation hypothesis discharged. -/
theorem shadowOf_straightDown_iff_vertical :
    NeverRaises shadowOf (· ∈ slab) downTargets ↔
      ∀ p, p ∈ slab → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ shadowOf p :=
  straightDown_iff_vertical shadowOf_hW shadowOf_cone
    (shadowOf_neighbourSeparates downTargets_subset_slab)

/-- Research consequence (#31 T3 (a), **sector**): §7's `straightDown_iff_vertical`, discharged. -/
theorem Sec_straightDown_iff_vertical :
    NeverRaises Sec (· ∈ slab) downTargets ↔
      ∀ p, p ∈ slab → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ Sec p :=
  straightDown_iff_vertical Sec_hW (fun _ hq => Sec_subset_cone hq)
    (Sec_neighbourSeparates downTargets_subset_slab)

/-- Research consequence (#31 T3 (a), **sweep**): §7's `straightDown_iff_vertical`, discharged
(here both sides hold: `sweep_neverRaises_down`, `mem_sweep_below`). -/
theorem sweep_straightDown_iff_vertical :
    NeverRaises sweep (· ∈ slab) downTargets ↔
      ∀ p, p ∈ slab → ∀ h : ℝ, 0 ≤ h → h ≤ p.2 → ((p.1, h) : Point) ∈ cone ∪ sweep p :=
  straightDown_iff_vertical sweep_hW (fun _ hq => sweep_cone hq)
    (sweep_neighbourSeparates downTargets_subset_slab)

/-- Candidate-rule fact: the sweep's set form for straight-down moves holds. -/
theorem sweep_containsTargets_down : ContainsTargets sweep (· ∈ slab) downTargets := by
  rintro p hp x ⟨-, h, h0, hh, rfl⟩
  exact Or.inr (mem_sweep_below hp h0 hh)

/-! ### The explicit witness: the cell `(2, 0, 1/2)` lowered to the floor, beside `(2.1, 0, 1/2)` -/

lemma e0Half_convex (α β : ℝ) :
    Convex ℝ {y : Point | α * inner ℝ e0 y.1 - α ≤ β * y.2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have e1 : (a • x + b • y).1 = a • x.1 + b • y.1 := rfl
  have e2 : (a • x + b • y).2 = a * x.2 + b * y.2 := rfl
  rw [e1, e2, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hα : α = a * α + b * α := by rw [← add_mul, hab, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  nlinarith

lemma cone_subset_halfspace {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    cone ⊆ {y : Point | α * inner ℝ e0 y.1 - α ≤ β * y.2} := by
  intro y hy
  have h1 : inner ℝ e0 y.1 ≤ ‖y.1‖ := by
    have := real_inner_le_norm e0 y.1
    rwa [norm_e0, one_mul] at this
  have h2 : α * inner ℝ e0 y.1 ≤ α * (1 - y.2) := mul_le_mul_of_nonneg_left (h1.trans hy.2.2) hα
  have h3 : 0 ≤ β * y.2 := mul_nonneg hβ hy.1
  have h4 : 0 ≤ α * y.2 := mul_nonneg hα hy.1
  simp only [Set.mem_ofPred_eq]
  linarith

lemma inner_e0_smul (c : ℝ) : inner ℝ e0 (c • e0) = c := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0]; ring

lemma norm_smul_e0 {c : ℝ} (hc : 0 ≤ c) : ‖c • e0‖ = c := by
  rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg hc]

/-- ADDED (witness): the cell at distance 2 from the axis, height 1/2. -/
def downCell : Point := ((2 : ℝ) • e0, 1 / 2)

/-- ADDED (witness): the same cell lowered straight down to the floor. -/
def downCell' : Point := ((2 : ℝ) • e0, 0)

/-- ADDED (witness): the neighbour, `downCell` pushed out by a twentieth, at `(2.1, 0, 1/2)`. -/
def downNb : Point := push (1 / 20) downCell

lemma downNb_eq : downNb = ((21 / 10 : ℝ) • e0, 1 / 2) := by
  show (((1 : ℝ) + 1 / 20) • (2 : ℝ) • e0, (1 / 2 : ℝ)) = _
  rw [smul_smul]; norm_num

lemma downCell_mem_slab : downCell ∈ slab := ⟨by norm_num [downCell], by norm_num [downCell]⟩
lemma downCell'_mem_slab : downCell' ∈ slab := ⟨by norm_num [downCell'], by norm_num [downCell']⟩
lemma downNb_mem_slab : downNb ∈ slab := push_mem_slab downCell_mem_slab

lemma downCell'_not_mem_cone : downCell' ∉ cone := by
  intro h
  have := h.2.2
  simp only [downCell'] at this
  rw [norm_smul_e0 (by norm_num)] at this
  norm_num at this

lemma downCell'_mem_downTargets : downCell' ∈ downTargets downCell :=
  ⟨downCell'_not_mem_cone, 0, le_refl 0, by norm_num [downCell], rfl⟩

lemma downCell_ne_downNb : downCell ≠ downNb := by
  intro h
  have := congrArg (fun x : Point => ‖x.1‖) h
  simp only [downNb_eq, downCell] at this
  rw [norm_smul_e0 (by norm_num), norm_smul_e0 (by norm_num)] at this
  norm_num at this

lemma downCell'_ne_downNb : downCell' ≠ downNb := by
  intro h
  have := congrArg Prod.snd h
  simp only [downNb_eq, downCell'] at this
  norm_num at this

lemma dsq_downCell : dsq downCell = 17 / 4 := by
  simp only [dsq, downCell]; rw [norm_smul_e0 (by norm_num)]; norm_num
lemma dsq_downCell' : dsq downCell' = 5 := by
  simp only [dsq, downCell']; rw [norm_smul_e0 (by norm_num)]; norm_num
lemma dsq_downNb : dsq downNb = 233 / 50 := by
  rw [downNb_eq]; simp only [dsq]; rw [norm_smul_e0 (by norm_num)]; norm_num

/-- Lowering one cell, with one neighbour fixed, raises the drawn volume, whenever the neighbour
covers the cell's region and leaves a piece of positive volume of the target's region uncovered
(the volume comparison inside `containsTargets_of_neverRaises`, for one configuration). -/
theorem volume_lt_of_separated {W : Point → Set Point} {p q o : Point}
    (hcov : W p ⊆ cone ∪ W o) (hmeas : MeasurableSet (cone ∪ W o))
    (hfin : volume (cone ∪ W o) ≠ ⊤) (hpos : 0 < volume (W q \ (cone ∪ W o))) :
    volume (unionRule W (insert p {o})) < volume (unionRule W (insert q {o})) := by
  have e1 : unionRule W (insert p {o}) = cone ∪ W o := by
    ext x
    simp only [mem_unionRule, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union]
    constructor
    · rintro (hx | hx | hx)
      · exact Or.inl hx
      · exact hcov hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
  have e2 : unionRule W (insert q {o}) = (cone ∪ W o) ∪ (W q \ (cone ∪ W o)) := by
    rw [Set.union_sdiff_self]
    ext x
    simp only [mem_unionRule, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union]
    tauto
  rw [e1, e2, measure_union' Set.disjoint_sdiff_right hmeas]
  exact ENNReal.lt_add_right hfin hpos.ne'

/-- Candidate-rule fact (#17 F4 counterexample, **tent**, explicit): with a neighbour at
`(2.1, 0, 1/2)`, lowering the cell `(2, 0, 1/2)` straight down to `(2, 0, 0)` raises the tent
rule's drawn volume. -/
theorem shadowOf_down_raises :
    volume (unionRule shadowOf (insert downCell {downNb})) <
      volume (unionRule shadowOf (insert downCell' {downNb})) := by
  set H := {y : Point | 5 * inner ℝ e0 y.1 - 5 ≤ 11 * y.2}
  have hH : shadowOf downNb ⊆ H := by
    refine shadowOf_subset_of_convex (e0Half_convex 5 11) ?_
      (cone_subset_halfspace (by norm_num) (by norm_num))
    show 5 * inner ℝ e0 downNb.1 - 5 ≤ 11 * downNb.2
    rw [downNb_eq]; simp only; rw [inner_e0_smul]; norm_num
  refine volume_lt_of_separated (shadowOf_hW _ _ (mem_shadowOf_push (by norm_num) downCell_mem_slab))
    (by rw [cone_union_shadowOf]; exact (isCompact_shadowOf _).isClosed.measurableSet)
    (by rw [cone_union_shadowOf]; exact volume_shadowOf_ne_top downNb_mem_slab) ?_
  have hV : IsOpen Hᶜ :=
    (isClosed_le ((continuous_const.mul (continuous_const.inner continuous_fst)).sub
      continuous_const) (continuous_const.mul continuous_snd)).isOpen_compl
  have hq : downCell' ∈ Hᶜ := by
    show ¬ (5 * inner ℝ e0 downCell'.1 - 5 ≤ 11 * downCell'.2)
    simp only [downCell']; rw [inner_e0_smul]; norm_num
  refine lt_of_lt_of_le (volume_pos_near (convex_convexHull ℝ _) downCell'_not_mem_cone
    (mem_shadowOf_self _) (fun x hx _ => cone_subset_shadowOf _ hx) hV hq) (measure_mono ?_)
  rintro x ⟨hx, hxH⟩
  refine ⟨hx, fun h => hxH ?_⟩
  rw [cone_union_shadowOf] at h
  exact hH h

/-- Candidate-rule fact (#17 F4 counterexample, **sector**, explicit): with a neighbour at
`(2.1, 0, 1/2)`, lowering the cell `(2, 0, 1/2)` straight down to `(2, 0, 0)` raises the sector
rule's drawn volume. -/
theorem Sec_down_raises :
    volume (unionRule Sec (insert downCell {downNb})) < volume (unionRule Sec (insert downCell' {downNb})) := by
  refine volume_lt_of_separated (Sec_hW _ _ (mem_Sec_push (by norm_num) downCell_mem_slab))
    (cone_isClosed.union (isClosed_Sec _)).measurableSet (volume_cone_union_Sec_ne_top _) ?_
  have hV : IsOpen ({x | dsq downNb < dsq x} ∩ coneᶜ) :=
    (isOpen_lt continuous_const continuous_dsq).inter cone_isClosed.isOpen_compl
  have hq : downCell' ∈ {x | dsq downNb < dsq x} ∩ coneᶜ :=
    ⟨by show dsq downNb < dsq downCell'; rw [dsq_downNb, dsq_downCell']; norm_num, downCell'_not_mem_cone⟩
  refine lt_of_lt_of_le (volume_pos_near (convex_Sec _) downCell'_not_mem_cone
    (mem_Sec_self downCell'_mem_slab)
    (fun x hx hd => ⟨cone_subset_slab hx, cone_subset_Cdir _ hx, distA_le_distA_iff.2 hd⟩) hV hq)
    (measure_mono ?_)
  rintro x ⟨hx, hxd, hxK⟩
  refine ⟨hx, ?_⟩
  rintro (h | h)
  · exact hxK h
  · exact not_le.2 hxd (distA_le_distA_iff.1 h.2.2)

/-- Candidate-rule fact (refutation, **tent**): lowering a cell straight down can raise the tent
rule's drawn volume: the volume form fails (witness `shadowOf_down_raises`). -/
theorem shadowOf_not_neverRaises_down : ¬ NeverRaises shadowOf (· ∈ slab) downTargets :=
  fun h => (h downCell downCell_mem_slab downCell' downCell'_mem_downTargets {downNb} (Set.finite_singleton _)
    (by simpa using downNb_mem_slab) (by simpa using downCell_ne_downNb)
    (by simpa using downCell'_ne_downNb)).not_gt shadowOf_down_raises

/-- Candidate-rule fact (refutation, **sector**): the volume form fails for straight-down moves
(witness `Sec_down_raises`). -/
theorem Sec_not_neverRaises_down : ¬ NeverRaises Sec (· ∈ slab) downTargets :=
  fun h => (h downCell downCell_mem_slab downCell' downCell'_mem_downTargets {downNb} (Set.finite_singleton _)
    (by simpa using downNb_mem_slab) (by simpa using downCell_ne_downNb)
    (by simpa using downCell'_ne_downNb)).not_gt Sec_down_raises

/-- Candidate-rule fact (**tent**, set form): the floor point below `(2, 0, 1/2)` is neither in
the cone nor in the cell's tent (a plane through the rim and the cell separates it). -/
theorem shadowOf_not_containsTargets_down : ¬ ContainsTargets shadowOf (· ∈ slab) downTargets := by
  intro h
  have hH : shadowOf downCell ⊆ {y : Point | 1 * inner ℝ e0 y.1 - 1 ≤ 2 * y.2} := by
    refine shadowOf_subset_of_convex (e0Half_convex 1 2) ?_
      (cone_subset_halfspace (by norm_num) (by norm_num))
    show 1 * inner ℝ e0 downCell.1 - 1 ≤ 2 * downCell.2
    simp only [downCell]; rw [inner_e0_smul]; norm_num
  rcases h downCell downCell_mem_slab downCell'_mem_downTargets with hc | hc
  · exact downCell'_not_mem_cone hc
  · have := hH hc
    simp only [Set.mem_ofPred_eq, downCell'] at this
    rw [inner_e0_smul] at this
    norm_num at this

/-- Candidate-rule fact (**sector**, set form): the floor point below `(2, 0, 1/2)` is farther
from A than the cell, so it is not in the cell's sector, nor in the cone. -/
theorem Sec_not_containsTargets_down : ¬ ContainsTargets Sec (· ∈ slab) downTargets := by
  intro h
  rcases h downCell downCell_mem_slab downCell'_mem_downTargets with hc | hc
  · exact downCell'_not_mem_cone hc
  · have := distA_le_distA_iff.1 hc.2.2
    change dsq downCell' ≤ dsq downCell at this
    rw [dsq_downCell, dsq_downCell'] at this
    norm_num at this

/-! ## 7. Straight pull toward the cone (#10, #31 T3 consequence (b)) -/

/-- ADDED (encoding of #31 T3's straight pull, #10): the targets of pulling a cell straight toward
the cone, the points of the segments from the cell to points of the cone, outside the cone. -/
def pullTargets (p : Point) : Set Point :=
  {x | x ∉ cone ∧ ∃ k ∈ cone, x ∈ segment ℝ p k}

lemma pullTargets_subset_slab : ∀ p, p ∈ slab → pullTargets p ⊆ slab := by
  rintro p hp x ⟨-, k, hk, hx⟩
  exact convex_slab.segment_subset hp (cone_subset_slab hk) hx

/-- Candidate-rule fact (#10, **tent**): the tent holds every straight-pull target. -/
theorem shadowOf_containsTargets_pull : ContainsTargets shadowOf (· ∈ slab) pullTargets := by
  rintro p - x ⟨-, k, hk, hx⟩
  exact Or.inr ((convex_convexHull ℝ _).segment_subset (mem_shadowOf_self p)
    (cone_subset_shadowOf p hk) hx)

/-- Candidate-rule fact (#10, **sweep**): the sweep holds every straight-pull target. -/
theorem sweep_containsTargets_pull : ContainsTargets sweep (· ∈ slab) pullTargets := by
  rintro p hp x ⟨-, k, hk, hx⟩
  exact Or.inr ((convex_sweep p).segment_subset (mem_sweep_self hp) (cone_subset_sweep p hk) hx)

/-- Research consequence (#31 T3 (b), **tent**): pulling a cell straight toward the cone never
raises the tent rule's drawn volume, in any configuration (and, by `shadowOf_neverRaises_iff`,
this is equivalent to the set form). -/
theorem shadowOf_neverRaises_pull : NeverRaises shadowOf (· ∈ slab) pullTargets :=
  (shadowOf_neverRaises_iff pullTargets_subset_slab).2 shadowOf_containsTargets_pull

/-- Research consequence (#31 T3 (b), **sweep**): pulling a cell straight toward the cone never
raises the sweep rule's drawn volume, in any configuration. -/
theorem sweep_neverRaises_pull : NeverRaises sweep (· ∈ slab) pullTargets :=
  (sweep_neverRaises_iff pullTargets_subset_slab).2 sweep_containsTargets_pull

/-- ADDED (witness): a cell nearer A than the rim, `(3/4, 0, 1/2)`. -/
def pullCell : Point := ((3 / 4 : ℝ) • e0, 1 / 2)

/-- ADDED (witness): halfway along the straight pull from `pullCell` to the rim point `(1, 0, 0)`. -/
def pullCell' : Point := ((7 / 8 : ℝ) • e0, 1 / 4)

/-- ADDED (witness): the neighbour, `pullCell` pushed out by a tenth, at `(0.825, 0, 1/2)`. -/
def pullNb : Point := push (1 / 10) pullCell

lemma pullCell_mem_slab : pullCell ∈ slab := ⟨by norm_num [pullCell], by norm_num [pullCell]⟩
lemma pullCell'_mem_slab : pullCell' ∈ slab := ⟨by norm_num [pullCell'], by norm_num [pullCell']⟩
lemma pullNb_mem_slab : pullNb ∈ slab := push_mem_slab pullCell_mem_slab

lemma pullCell'_not_mem_cone : pullCell' ∉ cone := by
  intro h
  have := h.2.2
  simp only [pullCell'] at this
  rw [norm_smul_e0 (by norm_num)] at this
  norm_num at this

lemma pullCell'_mem_pullTargets : pullCell' ∈ pullTargets pullCell := by
  refine ⟨pullCell'_not_mem_cone, (e0, 0), rim_mem_cone, 1 / 2, 1 / 2, by norm_num, by norm_num,
    by norm_num, ?_⟩
  ext1
  · show (1 / 2 : ℝ) • (3 / 4 : ℝ) • e0 + (1 / 2 : ℝ) • e0 = (7 / 8 : ℝ) • e0
    rw [smul_smul, ← add_smul]; norm_num
  · show (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * 0 = 1 / 4
    norm_num

lemma pullCell_ne_pullNb : pullCell ≠ pullNb := fun h =>
  push_ne (by norm_num) (fst_ne_zero_of_not_mem_cone pullCell_mem_slab (by
    intro hc
    have := hc.2.2
    simp only [pullCell] at this
    rw [norm_smul_e0 (by norm_num)] at this
    norm_num at this)) h.symm

lemma pullCell'_ne_pullNb : pullCell' ≠ pullNb := by
  intro h
  have := congrArg Prod.snd h
  simp only [pullNb, push, pullCell', pullCell] at this
  norm_num at this

lemma dsq_pullCell' : dsq pullCell' = 85 / 64 := by
  simp only [dsq, pullCell']; rw [norm_smul_e0 (by norm_num)]; norm_num
lemma dsq_pullCell : dsq pullCell = 13 / 16 := by
  simp only [dsq, pullCell]; rw [norm_smul_e0 (by norm_num)]; norm_num
lemma dsq_pullNb : dsq pullNb = 1489 / 1600 := by
  rw [pullNb, dsq_push _ _ (by norm_num)]; simp only [pullCell]; rw [norm_smul_e0 (by norm_num)]
  norm_num

/-- Candidate-rule fact (#10 finding 1 in the volume form, **sector**, explicit): with a neighbour
at `(0.825, 0, 1/2)`, pulling the cell `(3/4, 0, 1/2)` halfway toward the rim point `(1, 0, 0)`
raises the sector rule's drawn volume. -/
theorem Sec_pull_raises :
    volume (unionRule Sec (insert pullCell {pullNb})) < volume (unionRule Sec (insert pullCell' {pullNb})) := by
  refine volume_lt_of_separated (Sec_hW _ _ (mem_Sec_push (by norm_num) pullCell_mem_slab))
    (cone_isClosed.union (isClosed_Sec _)).measurableSet (volume_cone_union_Sec_ne_top _) ?_
  have hV : IsOpen ({x | dsq pullNb < dsq x} ∩ coneᶜ) :=
    (isOpen_lt continuous_const continuous_dsq).inter cone_isClosed.isOpen_compl
  have hq : pullCell' ∈ {x | dsq pullNb < dsq x} ∩ coneᶜ :=
    ⟨by show dsq pullNb < dsq pullCell'; rw [dsq_pullNb, dsq_pullCell']; norm_num, pullCell'_not_mem_cone⟩
  refine lt_of_lt_of_le (volume_pos_near (convex_Sec _) pullCell'_not_mem_cone
    (mem_Sec_self pullCell'_mem_slab)
    (fun x hx hd => ⟨cone_subset_slab hx, cone_subset_Cdir _ hx, distA_le_distA_iff.2 hd⟩) hV hq)
    (measure_mono ?_)
  rintro x ⟨hx, hxd, hxK⟩
  refine ⟨hx, ?_⟩
  rintro (h | h)
  · exact hxK h
  · exact not_le.2 hxd (distA_le_distA_iff.1 h.2.2)

/-- Candidate-rule fact (refutation, **sector**): pulling a cell straight toward the cone can raise
the sector rule's drawn volume (witness `Sec_pull_raises`). -/
theorem Sec_not_neverRaises_pull : ¬ NeverRaises Sec (· ∈ slab) pullTargets :=
  fun h => (h pullCell pullCell_mem_slab pullCell' pullCell'_mem_pullTargets {pullNb} (Set.finite_singleton _)
    (by simpa using pullNb_mem_slab) (by simpa using pullCell_ne_pullNb)
    (by simpa using pullCell'_ne_pullNb)).not_gt Sec_pull_raises

/-- Candidate-rule fact (**sector**, set form): the halfway point of the pull from `(3/4, 0, 1/2)`
to the rim is farther from A than the cell, so the sector misses it. -/
theorem Sec_not_containsTargets_pull : ¬ ContainsTargets Sec (· ∈ slab) pullTargets := by
  intro h
  rcases h pullCell pullCell_mem_slab pullCell'_mem_pullTargets with hc | hc
  · exact pullCell'_not_mem_cone hc
  · have := distA_le_distA_iff.1 hc.2.2
    change dsq pullCell' ≤ dsq pullCell at this
    rw [dsq_pullCell, dsq_pullCell'] at this
    norm_num at this

/-! ## 8. The one-cell depth derivatives of the closed forms (#17 F2, #31 T2)

These are facts about **formulas**, not about volumes: the closed forms "tent gap of one elevated
cell `= t·E(r/t)/3`" (#17 F2) and "sweep gap `= t·E(r/t)·(3 − 3t + t²)/3`" (evidence §4.4) are
proved in prose only; Lean does not connect `Eform` to any drawn volume (the elevated-cell closed
form is not in Lean, `CellRules.lean` §5). What is checked here is the calculus the packets do on
those formulas: at fixed distance `r` from the axis, as the depth `t` below A grows (the cell is
lowered), the tent formula's derivative is `−arccos(t/r)/3` and the sweep formula's is
`−(1/3)[arccos(t/r)(3 − 3t + t²) + t·E(r/t)(3 − 2t)]`, negative for `0 < t ≤ 1`, `t < r`. -/

/-- ADDED (formula, #17 F2 and the envelope evidence §4.4): `E(R) = √(R² − 1) − arccos(1/R)`. -/
def Eform (R : ℝ) : ℝ := √(R ^ 2 - 1) - arccos (1 / R)

lemma sqrt_one_sub_div_sq {r t : ℝ} (hr : 0 < r) : √(1 - (t / r) ^ 2) = √(r ^ 2 - t ^ 2) / r := by
  have : 1 - (t / r) ^ 2 = (r ^ 2 - t ^ 2) / r ^ 2 := by field_simp
  rw [this, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]

lemma mul_Eform {r s : ℝ} (hs : 0 < s) :
    s * Eform (r / s) = √(r ^ 2 - s ^ 2) - s * arccos (s / r) := by
  unfold Eform
  rw [one_div_div, mul_sub]
  congr 1
  have : (r / s) ^ 2 - 1 = (r ^ 2 - s ^ 2) / s ^ 2 := by field_simp
  rw [this, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]
  field_simp

lemma hasDerivAt_tentForm {r t : ℝ} (ht : 0 < t) (htr : t < r) :
    HasDerivAt (fun s => √(r ^ 2 - s ^ 2) - s * arccos (s / r)) (-arccos (t / r)) t := by
  have hr : 0 < r := ht.trans htr
  have hpos : 0 < r ^ 2 - t ^ 2 := by nlinarith
  have h1 : HasDerivAt (fun s => r ^ 2 - s ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub (r ^ 2))
  have h2 := h1.sqrt hpos.ne'
  have hq : t / r < 1 := (div_lt_one hr).2 htr
  have hq' : -1 < t / r := by
    have : 0 < t / r := by positivity
    linarith
  have h3 : HasDerivAt (fun s => s / r) (1 / r) t := by
    simpa using (hasDerivAt_id t).div_const r
  have h4 := (hasDerivAt_arccos hq'.ne' hq.ne).comp t h3
  have h5 := (hasDerivAt_id t).mul h4
  convert h2.sub h5 using 1
  · funext s; simp [Function.comp]
  · rw [sqrt_one_sub_div_sq hr]
    have hs : 0 < √(r ^ 2 - t ^ 2) := Real.sqrt_pos.2 hpos
    simp only [id, Function.comp_apply]
    field_simp
    ring

/-- The packets' key step (#17 F2; #31 T2 `d/dt[tE(R)] = −arccos(1/R)`): at fixed `r`,
`d/dt [t · E(r/t)] = −arccos(t/r)`. -/
theorem hasDerivAt_mul_Eform {r t : ℝ} (ht : 0 < t) (htr : t < r) :
    HasDerivAt (fun s => s * Eform (r / s)) (-arccos (t / r)) t :=
  (hasDerivAt_tentForm ht htr).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun _ hs => mul_Eform hs)

/-- Formula fact (#17 F2, recorded as "stated only" in `WeekFacts.lean` §6): the tent's one-cell
gap **formula** `t·E(r/t)/3` has depth derivative `−arccos(t/r)/3 < 0`. -/
theorem tentForm_deriv {r t : ℝ} (ht : 0 < t) (htr : t < r) :
    HasDerivAt (fun s => s * Eform (r / s) / 3) (-arccos (t / r) / 3) t ∧
      -arccos (t / r) / 3 < 0 := by
  refine ⟨(hasDerivAt_mul_Eform ht htr).div_const 3, ?_⟩
  have : 0 < arccos (t / r) := Real.arccos_pos.2 ((div_lt_one (ht.trans htr)).2 htr)
  linarith

lemma mul_Eform_nonneg {r t : ℝ} (ht : 0 < t) (htr : t < r) : 0 ≤ t * Eform (r / t) := by
  have hr : 0 < r := ht.trans htr
  rw [mul_Eform ht]
  set θ := arccos (t / r)
  have hq : 0 < t / r := by positivity
  have hθ0 : 0 < θ := Real.arccos_pos.2 ((div_lt_one hr).2 htr)
  have hθ1 : θ < π / 2 := Real.arccos_lt_pi_div_two.2 hq
  have htan : t * tan θ = √(r ^ 2 - t ^ 2) := by
    rw [Real.tan_arccos, sqrt_one_sub_div_sq hr]
    field_simp
  have := Real.lt_tan hθ0 hθ1
  have : t * θ ≤ t * tan θ := mul_le_mul_of_nonneg_left this.le ht.le
  linarith

/-- ADDED (formula, the envelope evidence §4.4): the sweep's one-cell gap **formula**
`t·E(r/t)·(3 − 3t + t²)/3`. -/
def sweepForm (r t : ℝ) : ℝ := t * Eform (r / t) * (3 - 3 * t + t ^ 2) / 3

/-- Formula fact (#31 T2, starscream's #20 F9 argument): the sweep's one-cell gap formula has
depth derivative `−(1/3)[arccos(t/r)(3 − 3t + t²) + t·E(r/t)(3 − 2t)]`, negative for every cell
below A's level, floor included (`0 < t ≤ 1`, floor `t = 1`; #47), outside the cone (`t < r`). -/
theorem sweepForm_deriv {r t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (htr : t < r) :
    HasDerivAt (sweepForm r)
      (-(1 / 3) * (arccos (t / r) * (3 - 3 * t + t ^ 2) + t * Eform (r / t) * (3 - 2 * t))) t ∧
      -(1 / 3) * (arccos (t / r) * (3 - 3 * t + t ^ 2) + t * Eform (r / t) * (3 - 2 * t)) < 0 := by
  constructor
  · have hp : HasDerivAt (fun s : ℝ => 3 - 3 * s + s ^ 2) (-3 + 2 * t) t := by
      have := ((hasDerivAt_id t).const_mul 3).const_sub 3 |>.add (hasDerivAt_pow 2 t)
      convert this using 1
      · funext s; simp
      · norm_num
    have := ((hasDerivAt_mul_Eform ht htr).mul hp).div_const 3
    convert this using 1
    · funext s; simp [sweepForm]
    · ring
  · have hA : 0 < arccos (t / r) := Real.arccos_pos.2 ((div_lt_one (ht.trans htr)).2 htr)
    have hB : 0 < 3 - 3 * t + t ^ 2 := by nlinarith
    have hC := mul_Eform_nonneg ht htr
    have : 0 < arccos (t / r) * (3 - 3 * t + t ^ 2) := mul_pos hA hB
    have : 0 ≤ t * Eform (r / t) * (3 - 2 * t) := mul_nonneg hC (by linarith)
    linarith

end

end ObeliskV1.Interior
