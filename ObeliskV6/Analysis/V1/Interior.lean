import ObeliskV6.Analysis.V1.Residual

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Interior.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The interior accounted from outside (RULED, not ratified)

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`; history:
`theory/history/CURRENT-POSITION-superseded.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the definitions `pair`, `dual`, `fromA`, `Opp`, `Excludes`, `dualIn`,
`exprInterior`, `irv`, `iotaE`, `IRV`, `iota`, `carvedCore`, `CdirFun` and `Cdir`, and every result
stated with them (114 declarations by a static scan of statements): the duality and self-duality of
the round cones (`dual_roundCone`, `dual_roundCone_one`, `selfDual_iff`, `dual_trunc`,
`restingInterior_iff`, `mirror_iff`); the core W1 to W11 (`interior_residual_zero_iff`,
`irv_eq_zero_iff`, `carved_single_le_half`, `exprInterior_rayDom`, `exprInterior_outermost`,
`exprInterior_Cdir`, `interior_two_routes`, `interior_growth_routes`, `interior_certificate`,
`irv_certificate`); and the interior sides of W12 to W17 (`residuals_oppose_needs_mixed`,
`zero_sets_agree_*`, `totalGap_*`, `H1_iff_interior_*`, `H1_interior_of_H1`,
`H1_not_imp_exprReading`, `cyl_irv_full`, `cyl_iota_one`, `modelA_irv_stop`, `modelA_irv_start`,
`model_strict_*`, `model_totalGap_hull`, `model_surface`, `model_H1_hull`). *Do not rest on it:*
`Plane`, `roundCone` and `mem_cone_iff_roundCone` (the cone as a set); placements and events
(`toPoint`, `RayDom`, `no_migration`, `pt`, `placesOf`, `Ceased`, `ShrinkEvent`, `GrowthEvent`,
`OuterLE`, `Outermost`); `towardA`; `mirror`; the drawing machinery and the gap results (`drawn`,
`gapOf`, `Encloses`, `DomResp`, `shadowCl`, `Reach`, `two_routes`, `growth_routes`,
`two_routes_window`, `shadowOf`, `tube`, `gap_eq_zero_iff_*`, `hullSpace`, `shadowSpace`,
`cyl_gap`); and the gap parts of the models (`MA`, `MB`, `modelA_gap_*`). The drawings were archived
from the text separately (TC-032).

The [the owner's words; kept in the source repository] list below is the status as ruled on 2026-10-12; for everything listed here as
resting on the angle test it no longer holds.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Will, research session, 2026-10-12: [the owner's words; kept in the source repository] (QB1, option 1). Recorded in GAPS.md as G32 and G33. Source: the deep
pass, `~/exports/obelisk-research-20261011/deep-pass/BREAKTHROUGH.md`, section 1.

Status by part (G33, option 1; as ruled on 2026-10-12, and for the angle test no longer theory
since 2026-11-10, W-091, see the note above):
* **Core, RULED (W1-W11).** The pairing measured from A (`pair (fromA q) (fromA p)`), "opposes"
  (`Opp`: more than a right angle at A), the dual interior (`exprInterior`), the interior residual
  (`irv`, `IRV`) and its share ι (`iotaE`, `iota`), `Cdir`, zero exactly at the surface, the
  one-expression bound ι ≤ ½, ray dominance, only the outermost expression of each content matters,
  the two-routes law with no drawing rule, and the certificate.
* **Outside links, RULED as CONDITIONAL theorems only (W12-W17).** Each holds under a
  dominance-respecting drawing rule such as the hull or shadow rule. `convexHull`, `shadowCl` and
  `reach` below are CANDIDATE drawing rules, not selected (§12; G08/S50). W17 proves the
  equivalence fails for other admissible drawings (cylinder counterexample).
* **Limits (part of the ruling).** ι is never a reading: it never enters L3, V or the State Law.
  ι is never called compatibility. The circle-segment formula f (W7) is not in this file and not
  theory. The meaning of the 45° angles stays OPEN: `restingInterior_iff` and `mirror_iff` show
  self-duality only under the ruled pairing, which moves the question rather than answering it.
  Content identity across records is each application's declaration.
* **Formerly ADDED, now RULED by G33:** the common unit for height and distance from the axis; the
  right-angle threshold for "opposes"; A10 across moments (then encoded as a field of `Placement`;
  withdrawn on 2026-10-22 by W-017, W-024 and W-025, and since TC-030 an explicit hypothesis).
* **Still ADDED here (encoding choices, not ruled):** the bookkeeping names `ExpressedIn`,
  `Ceased`, `Appeared`, `Persists`, `Inward`, `Outward`, `ShrinkEvent`, `GrowthEvent`, `Outermost`,
  `OuterLE`; finitely many expressions per state where a theorem says so; for W12-W16, the same
  drawing rule at both records and finite drawn volume.

Port: the support section below is copied verbatim from the research file E7d (it is carried only
as supporting lemmas; the research results E4 and E7 are not ruled). Everything after it is
copied verbatim from `Obelisk/Deep/Breakthrough.lean` (namespace renamed). No approved module is
edited. Nothing here selects a drawing rule, a normalization or a driving law.

**TC-030 (2026-10-29; Will, W-071: [the owner's words; kept in the source repository]; tracker #107).** This file is no longer kept
byte-for-byte: the original is kept at
`history/2026-10-29-canonicle-originals/Obelisk/Interior.lean` (sha256 `3d351505…a94`). Will withdrew the fixed ray (W-017 [the owner's words; kept in the source repository]; W-024
[the owner's words; kept in the source repository], for direction), so `Placement` no longer carries it. The only change here: the
seventeen results whose proofs used it (`no_migration` and what rests on it: W9's
outermost-expression results, the interior's two routes W10, the outside gap's two routes W12,
W13, and HY-W part (a)) now take `hR : P.OlderEncodingFixedRay` as an explicit hypothesis. They
are results for the older fixed-height picture, true under that hypothesis; for cells they do not
hold as claims (the witnesses are in `Obelisk/Cells.lean` and `Obelisk/Arrangement.lean`).
Every other result here is about places and holds as before for any placement; its cell forms are
restated in `Obelisk/Cells.lean`. Two lemmas are added: the one-expression models satisfy the
older assumption (`MA_olderEncodingFixedRay`, `MB_olderEncodingFixedRay`). The names "content"
and [the owner's words; kept in the source repository] survive as unrenamed Lean identifiers (W-018's scope); cells are the units.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

noncomputable section

/-! ## Supporting lemmas: the reference cone and its dual under the ruled pairing
(copied verbatim from research E7d; support only; the pairing is no longer theory, W-091,
2026-11-10) -/


/-- Directions in the horizontal plane times the vertical: the flipped space, with `s = 1 − h`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The round cone of slope `k` with its tip at the origin: `‖x‖ ≤ k · s`. Slope 1 is 45°. -/
def roundCone (k : ℝ) : Set (Plane × ℝ) := {q | ‖q.1‖ ≤ k * q.2}

/-- The Euclidean pairing on the flipped space (height and distance in one unit, as G10's 45°
sides already presume). -/
def pair (y q : Plane × ℝ) : ℝ := inner ℝ y.1 q.1 + y.2 * q.2

/-- The dual of a set: the directions making no obtuse angle with any of its points. -/
def dual (K : Set (Plane × ℝ)) : Set (Plane × ℝ) := {y | ∀ q ∈ K, 0 ≤ pair y q}

/-- The Obelisk cone, read from its apex A downward (`s = 1 − h`), is the slope-1 round cone cut
off at the base. -/
theorem mem_cone_iff_roundCone (p : Point) :
    p ∈ cone ↔ (p.1, 1 - p.2) ∈ roundCone 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp only [cone, roundCone, Set.mem_ofPred_eq, one_mul]
  tauto

/-- **E7d.** The dual of the slope-`k` round cone is the slope-`1/k` round cone. -/
theorem dual_roundCone (k : ℝ) (hk : 0 < k) : dual (roundCone k) = roundCone (1 / k) := by
  ext y
  simp only [dual, roundCone, Set.mem_ofPred_eq, pair]
  constructor
  · intro H
    have hy2 : 0 ≤ y.2 := by
      have := H (0, 1) (by simp; linarith)
      simpa using this
    by_cases hy : y.1 = 0
    · rw [hy, norm_zero]; positivity
    · have hn : 0 < ‖y.1‖ := norm_pos_iff.mpr hy
      have := H (-(k / ‖y.1‖) • y.1, 1) (by
        simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hk,
          abs_of_pos hn, mul_one]
        rw [div_mul_cancel₀ _ hn.ne'])
      simp only [inner_smul_right, real_inner_self_eq_norm_sq, mul_one] at this
      rw [one_div_mul_eq_div, le_div_iff₀ hk]
      have e : k / ‖y.1‖ * ‖y.1‖ ^ 2 = k * ‖y.1‖ := by field_simp
      nlinarith [e]
  · intro hy q hq
    have hq2 : 0 ≤ q.2 := by
      have := (norm_nonneg q.1).trans hq; nlinarith
    have hy2 : 0 ≤ y.2 := by
      have := (norm_nonneg y.1).trans hy
      rw [one_div_mul_eq_div] at this
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hk))
    have cs : -(‖y.1‖ * ‖q.1‖) ≤ inner ℝ y.1 q.1 := by
      have := abs_real_inner_le_norm y.1 q.1
      linarith [neg_abs_le (inner ℝ y.1 q.1)]
    have hb : ‖y.1‖ * ‖q.1‖ ≤ (1 / k * y.2) * (k * q.2) :=
      mul_le_mul hy hq (norm_nonneg _) (by positivity)
    have e : 1 / k * y.2 * (k * q.2) = y.2 * q.2 := by field_simp
    linarith

/-- **E7d.** The 45° cone is its own dual. -/
theorem dual_roundCone_one : dual (roundCone 1) = roundCone 1 := by
  rw [dual_roundCone 1 one_pos, div_one]

/-- **E7d.** No other slope is self-dual. -/
theorem selfDual_iff (k : ℝ) (hk : 0 < k) : dual (roundCone k) = roundCone k ↔ k = 1 := by
  constructor
  · intro h
    rw [dual_roundCone k hk] at h
    -- a unit vector in the plane
    set e : Plane := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    -- (k • e, 1) lies in the slope-k cone, (e/k, 1) in the slope-1/k cone
    have m1 : (k • e, (1 : ℝ)) ∈ roundCone k := by
      simp [roundCone, norm_smul, he, abs_of_pos hk]
    have m2 : ((1 / k) • e, (1 : ℝ)) ∈ roundCone (1 / k) := by
      simp [roundCone, norm_smul, he, abs_of_pos hk]
    rw [← h] at m1
    rw [h] at m2
    simp only [roundCone, Set.mem_ofPred_eq, norm_smul, he, Real.norm_eq_abs, abs_of_pos hk,
      mul_one, abs_div, abs_one] at m1 m2
    have h1 : k ≤ 1 / k := m1
    have h2 : 1 / k ≤ k := m2
    have : k = 1 / k := le_antisymm h1 h2
    have hk2 : k * k = 1 := by field_simp at this; nlinarith
    nlinarith
  · rintro rfl; exact dual_roundCone_one


/-! ## 0. Shared facts (F1 section 0, verbatim) -/

/-- A unit vector in the horizontal plane (the global pole's direction, as a label only). -/
def e0 : Plane := EuclideanSpace.single 0 1

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

lemma nonneg_of_mem_roundCone {k : ℝ} (hk : 0 < k) {q : Plane × ℝ} (hq : q ∈ roundCone k) :
    0 ≤ q.2 := by
  change ‖q.1‖ ≤ k * q.2 at hq
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg hk hneg
  linarith [norm_nonneg q.1]

lemma dual_anti {K L : Set (Plane × ℝ)} (h : K ⊆ L) : dual L ⊆ dual K :=
  fun _ hy q hq => hy q (h hq)

lemma pair_smul_right (y q : Plane × ℝ) (c : ℝ) : pair y (c • q) = c * pair y q := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]; ring

lemma pair_smul_left (y q : Plane × ℝ) (c : ℝ) : pair (c • y) q = c * pair y q := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring

theorem pair_comm (y q : Plane × ℝ) : pair y q = pair q y := by
  unfold pair; rw [real_inner_comm]; ring

/-! ## 1. W1, W2: the ADDED pairing at A and opposition (F1 section 1, verbatim) -/

/-- W1 (ADDED). A place read from A: horizontal position, and depth `1 − h` below A.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def fromA (p : Point) : Plane × ℝ := (p.1, 1 - p.2)

/-- W2 (ADDED word and threshold). `p` and `q` oppose: with A as the corner, their directions are
more than a right angle apart.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def Opp (p q : Point) : Prop := pair (fromA q) (fromA p) < 0

theorem opp_symm (p q : Point) : Opp p q ↔ Opp q p := by
  unfold Opp; rw [pair_comm]

/-- The slab `0 ≤ h ≤ 1` (A7). -/
def slab : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- The cone cut off at the base, read downward from A (slope `k`; `k = 1` is Obelisk's). -/
def trunc (k : ℝ) : Set (Plane × ℝ) := {q | q ∈ roundCone k ∧ q.2 ≤ 1}

/-- Cutting the cone off at the base does not change its dual. -/
theorem dual_trunc (k : ℝ) (hk : 0 < k) : dual (trunc k) = roundCone (1 / k) := by
  apply le_antisymm
  · intro y hy
    rw [← dual_roundCone k hk]
    intro q hq
    have hq2 := nonneg_of_mem_roundCone hk hq
    have hcpos : 0 < 1 / (1 + q.2) := by positivity
    have hmem : (1 / (1 + q.2)) • q ∈ trunc k := by
      refine ⟨?_, ?_⟩
      · change ‖((1 / (1 + q.2)) • q).1‖ ≤ k * ((1 / (1 + q.2)) • q).2
        change ‖q.1‖ ≤ k * q.2 at hq
        simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
          abs_of_pos hcpos, smul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_left hq hcpos.le]
      · change ((1 / (1 + q.2)) • q).2 ≤ 1
        simp only [Prod.smul_snd, smul_eq_mul]
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
    have h := hy _ hmem
    rw [pair_smul_right] at h
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hcpos hneg]
  · intro y hy
    rw [← dual_roundCone k hk] at hy
    exact dual_anti (fun q hq => by exact hq.1) hy

/-- **45° remark, form 1 (conditional on the ADDED pairing; S49's open remark stays open).** At
rest, the places of A's slab that no point of the reference opposes are exactly the reference iff
`k = 1` (45°). -/
theorem restingInterior_iff (k : ℝ) (hk : 0 < k) :
    {q | q ∈ dual (trunc k) ∧ q.2 ≤ 1} = trunc k ↔ k = 1 := by
  rw [dual_trunc k hk]
  constructor
  · intro h
    have m1 : (k • e0, (1 : ℝ)) ∈ trunc k :=
      ⟨by simp [roundCone, norm_smul, norm_e0, abs_of_pos hk], le_refl _⟩
    have m2 : ((1 / k) • e0, (1 : ℝ)) ∈ {q | q ∈ roundCone (1 / k) ∧ q.2 ≤ 1} :=
      ⟨by simp [roundCone, norm_smul, norm_e0, abs_of_pos hk], le_refl _⟩
    have m1' : (k • e0, (1 : ℝ)) ∈ {q | q ∈ roundCone (1 / k) ∧ q.2 ≤ 1} := by
      rw [h]; exact m1
    rw [h] at m2
    have a1 := m1'.1
    have a2 := m2.1
    change ‖k • e0‖ ≤ 1 / k * 1 at a1
    change ‖(1 / k) • e0‖ ≤ k * 1 at a2
    rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos hk, mul_one, mul_one] at a1
    rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hk), mul_one,
      mul_one] at a2
    have b1 : k * k ≤ 1 := (le_div_iff₀ hk).mp a1
    have b2 : 1 ≤ k * k := (div_le_iff₀ hk).mp a2
    have c1 : k ≤ 1 := by nlinarith
    have c2 : 1 ≤ k := by nlinarith
    linarith
  · rintro rfl
    rw [div_one]; rfl

/-- `p` opposes some point of `K`. -/
def Excludes (K : Set (Plane × ℝ)) (p : Plane × ℝ) : Prop := ∃ y ∈ K, pair y p < 0

theorem excludes_iff_not_mem_dual (K : Set (Plane × ℝ)) (p : Plane × ℝ) :
    Excludes K p ↔ p ∉ dual K := by
  unfold Excludes dual
  simp only [Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
  constructor
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [pair_comm]; exact h⟩
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [pair_comm]; exact h⟩

/-- **45° remark, form 2 (mirror; conditional on the ADDED pairing).** -/
theorem mirror_iff (k : ℝ) (hk : 0 < k) :
    (∀ p, p ∉ roundCone k ↔ Excludes (roundCone k) p) ↔ k = 1 := by
  rw [← selfDual_iff k hk]
  constructor
  · intro H; ext p
    have := H p
    rw [excludes_iff_not_mem_dual] at this
    exact (not_iff_not.mp this).symm
  · intro H p; rw [excludes_iff_not_mem_dual, H]

/-! ## 2. The dual interior of a drawn region (F1 section 2, verbatim) -/

/-- ADDED. The dual interior of a region `C`: the places of the slab that no point of `C` opposes. -/
def dualIn (C : Set Point) : Set Point :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ∀ p ∈ C, 0 ≤ pair (fromA q) (fromA p)}

theorem dualIn_subset_cone (C : Set Point) (h : cone ⊆ C) : dualIn C ⊆ cone := by
  intro q hq
  obtain ⟨hq0, hq1, hall⟩ := hq
  have hd : fromA q ∈ dual (trunc 1) := by
    intro t ht
    have hp : ((t.1, 1 - t.2) : Point) ∈ cone := by
      have t2 := nonneg_of_mem_roundCone one_pos ht.1
      rw [mem_cone_iff_roundCone]
      refine ⟨?_, by linarith [ht.2], by linarith⟩
      have : (1 : ℝ) - (1 - t.2) = t.2 := by ring
      simp only [this]; exact ht.1
    have := hall _ (h hp)
    have e : fromA ((t.1, 1 - t.2) : Point) = t := by
      simp only [fromA]; ext <;> simp
    rwa [e] at this
  rw [dual_trunc 1 one_pos, div_one] at hd
  rw [mem_cone_iff_roundCone]
  exact ⟨hd, hq0, hq1⟩

theorem dualIn_cone : dualIn cone = cone := by
  apply le_antisymm (dualIn_subset_cone cone le_rfl)
  intro q hq
  have hq' := (mem_cone_iff_roundCone q).mp hq
  refine ⟨hq'.2.1, hq'.2.2, ?_⟩
  intro p hp
  have hp' := (mem_cone_iff_roundCone p).mp hp
  have : (fromA q) ∈ dual (roundCone 1) := by rw [dual_roundCone_one]; exact hq'.1
  exact this _ hp'.1

theorem dualIn_anti {C C' : Set Point} (h : C ⊆ C') : dualIn C' ⊆ dualIn C :=
  fun _ hq => ⟨hq.1, hq.2.1, fun p hp => hq.2.2 p (h hp)⟩

theorem symmDiff_dualIn (C : Set Point) (h : cone ⊆ C) :
    symmDiff C (dualIn C) = (C \ cone) ∪ (cone \ dualIn C) := by
  ext x
  have h1 := dualIn_subset_cone C h
  simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_diff]
  constructor
  · rintro (⟨hC, hD⟩ | ⟨hD, hC⟩)
    · by_cases hc : x ∈ cone
      · exact Or.inr ⟨hc, hD⟩
      · exact Or.inl ⟨hC, hc⟩
    · exact absurd (h (h1 hD)) hC
  · rintro (⟨hC, hc⟩ | ⟨hc, hD⟩)
    · exact Or.inl ⟨hC, fun hD => hc (h1 hD)⟩
    · exact Or.inl ⟨h hc, hD⟩

/-! ## 3. W3: the dual interior I(σ) of the expressions (F1 section 3, verbatim, plus new lemmas) -/

/-- **W3 (ADDED choice of "the interior").** The places of the cone that no expression opposes.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def exprInterior (P : Set Point) : Set Point :=
  {q | q ∈ cone ∧ ∀ p ∈ P, 0 ≤ pair (fromA q) (fromA p)}

theorem exprInterior_eq_dualIn (P : Set Point) : exprInterior P = dualIn (cone ∪ P) := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    have hq' : q ∈ dualIn cone := by rw [dualIn_cone]; exact hq
    refine ⟨hq'.1, hq'.2.1, fun p hp => ?_⟩
    rcases hp with hp | hp
    · exact hq'.2.2 p hp
    · exact hall p hp
  · intro hq
    have hq' : q ∈ dualIn cone := dualIn_anti Set.subset_union_left hq
    rw [dualIn_cone] at hq'
    exact ⟨hq', fun p hp => hq.2.2 p (Or.inr hp)⟩

theorem exprInterior_anti {P₁ P₂ : Set Point} (h : P₁ ⊆ P₂) :
    exprInterior P₂ ⊆ exprInterior P₁ :=
  fun _ hq => ⟨hq.1, fun p hp => hq.2 p (h hp)⟩

lemma pair_fromA_comb (q x y : Point) (a b : ℝ) (hab : a + b = 1) :
    pair (fromA q) (fromA (a • x + b • y)) =
      a * pair (fromA q) (fromA x) + b * pair (fromA q) (fromA y) := by
  obtain rfl : b = 1 - a := by linarith
  simp only [pair, fromA, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_add_right, real_inner_smul_right]
  ring

lemma halfspace_convex (q : Point) : Convex ℝ {p : Point | 0 ≤ pair (fromA q) (fromA p)} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ pair (fromA q) (fromA x) at hx
  change 0 ≤ pair (fromA q) (fromA y) at hy
  change 0 ≤ pair (fromA q) (fromA (a • x + b • y))
  rw [pair_fromA_comb q x y a b hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem dualIn_convexHull (X : Set Point) : dualIn (convexHull ℝ X) = dualIn X := by
  apply le_antisymm (dualIn_anti (subset_convexHull ℝ _))
  intro q hq
  refine ⟨hq.1, hq.2.1, fun p hp => ?_⟩
  have hsub : convexHull ℝ X ⊆ {p : Point | 0 ≤ pair (fromA q) (fromA p)} :=
    convexHull_min (fun p hp => hq.2.2 p hp) (halfspace_convex q)
  exact hsub hp

theorem dualIn_of_between (P S : Set Point) (h1 : cone ∪ P ⊆ S)
    (h2 : S ⊆ convexHull ℝ (cone ∪ P)) : dualIn S = exprInterior P := by
  apply le_antisymm
  · rw [exprInterior_eq_dualIn]; exact dualIn_anti h1
  · rw [exprInterior_eq_dualIn, ← dualIn_convexHull (cone ∪ P)]; exact dualIn_anti h2

theorem dualIn_le_exprInterior (P S : Set Point) (h1 : cone ∪ P ⊆ S) :
    dualIn S ⊆ exprInterior P := by
  rw [exprInterior_eq_dualIn]; exact dualIn_anti h1

/-- New. Two places of the cone never oppose (the self-duality of the 45° cone, directly). -/
lemma cone_accepts {q x : Point} (hq : q ∈ cone) (hx : x ∈ cone) :
    0 ≤ pair (fromA q) (fromA x) := by
  obtain ⟨_, hq1, hqx⟩ := hq
  obtain ⟨_, hx1, hxx⟩ := hx
  change 0 ≤ inner ℝ q.1 x.1 + (1 - q.2) * (1 - x.2)
  have h1 := abs_real_inner_le_norm q.1 x.1
  have h2 := neg_abs_le (inner ℝ q.1 x.1)
  have h3 : ‖q.1‖ * ‖x.1‖ ≤ (1 - q.2) * (1 - x.2) :=
    mul_le_mul hqx hxx (norm_nonneg _) (by linarith [norm_nonneg q.1])
  linarith

/-- New. Expressions on (or inside) the surface leave the whole cone accounted. -/
theorem exprInterior_eq_cone_of_subset {X : Set Point} (h : X ⊆ cone) : exprInterior X = cone :=
  le_antisymm (fun _ hq => hq.1) (fun _ hq => ⟨hq, fun _ hp => cone_accepts hq (h hp)⟩)

/-- New. Adding the cone to the places changes nothing. -/
theorem exprInterior_union_cone (X : Set Point) : exprInterior (X ∪ cone) = exprInterior X := by
  apply le_antisymm (exprInterior_anti Set.subset_union_left)
  rintro q ⟨hq, hall⟩
  refine ⟨hq, fun p hp => ?_⟩
  rcases hp with hp | hp
  · exact hall p hp
  · exact cone_accepts hq hp

/-- New. The interior is the cone cut by one half-space per expression. -/
theorem exprInterior_eq_iInter (X : Set Point) :
    exprInterior X = cone ∩ ⋂ p ∈ X, exprInterior {p} := by
  ext q
  simp only [Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨hq, hall⟩
    refine ⟨hq, fun p hp => ⟨hq, fun x hx => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hall _ hp
  · rintro ⟨hq, hall⟩
    exact ⟨hq, fun p hp => (hall p hp).2 p (Set.mem_singleton p)⟩

/-! ## 4. W4: the interior residual and its share -/

/-- **W4 (ADDED name).** The interior residual of the expression places `X`: the volume of the part
of the cone that some expression opposes, as a real number.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def irv (X : Set Point) : ℝ := (volume (cone \ exprInterior X)).toReal

/-- **W4 (ADDED name).** Its share of the cone's total volume π/3. No cutoff is chosen.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def iotaE (X : Set Point) : ℝ := irv X / (π / 3)

lemma carved_finite (X : Set Point) : volume (cone \ exprInterior X) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.diff_subset)

theorem iotaE_mem (X : Set Point) : iotaE X ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : volume cone ≠ ⊤ := by rw [volume_cone]; exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hc
    (measure_mono (μ := volume) (Set.sdiff_subset : cone \ exprInterior X ⊆ cone))
  rw [volume_cone, ENNReal.toReal_ofReal (by positivity)] at hle
  have hpi : 0 < π / 3 := by positivity
  exact ⟨div_nonneg ENNReal.toReal_nonneg hpi.le, (div_le_one hpi).mpr hle⟩

theorem irv_nonneg (X : Set Point) : 0 ≤ irv X := ENNReal.toReal_nonneg

/-- A larger interior, a smaller interior residual. -/
theorem irv_le_of_subset {X Y : Set Point} (h : exprInterior Y ⊆ exprInterior X) :
    irv X ≤ irv Y :=
  ENNReal.toReal_mono (carved_finite Y) (measure_mono (Set.diff_subset_diff_right h))

lemma isClosed_halfspace (p : Point) : IsClosed {q : Point | 0 ≤ pair (fromA q) (fromA p)} := by
  apply isClosed_le continuous_const
  show Continuous fun q : Point => inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  exact (continuous_fst.inner continuous_const).add
    ((continuous_const.sub continuous_snd).mul continuous_const)

theorem dualIn_isClosed (C : Set Point) : IsClosed (dualIn C) := by
  have : dualIn C = {q : Point | 0 ≤ q.2} ∩
      ({q : Point | q.2 ≤ 1} ∩ ⋂ p ∈ C, {q : Point | 0 ≤ pair (fromA q) (fromA p)}) := by
    ext q
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_iInter₂]
    exact Iff.rfl
  rw [this]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_biInter fun p _ => isClosed_halfspace p))

/-- F1's drawing-dependent interior residual of a drawn region `C`. -/
def IRV (C : Set Point) : ℝ := (volume (cone \ dualIn C)).toReal

/-- F1's share. -/
def iota (C : Set Point) : ℝ := IRV C / (π / 3)

theorem iota_mem (C : Set Point) : iota C ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : volume cone ≠ ⊤ := by rw [volume_cone]; exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hc
    (measure_mono (μ := volume) (Set.sdiff_subset : cone \ dualIn C ⊆ cone))
  rw [volume_cone, ENNReal.toReal_ofReal (by positivity)] at hle
  have hpi : 0 < π / 3 := by positivity
  exact ⟨div_nonneg ENNReal.toReal_nonneg hpi.le, (div_le_one hpi).mpr hle⟩

/-- The expressions-only residual is F1's residual of the bare region `cone ∪ X`. -/
theorem irv_eq_IRV (X : Set Point) : irv X = IRV (cone ∪ X) := by
  unfold irv IRV; rw [exprInterior_eq_dualIn]

/-! ## 5. Places as points, rays, and the bookkeeping of a window (F2 parts C-D, verbatim) -/

/-- The unit horizontal vector of a direction. -/
def dirVec (θ : Real.Angle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.Angle.cos θ, Real.Angle.sin θ]

theorem norm_dirVec (θ : Real.Angle) : ‖dirVec θ‖ = 1 := by
  have h : ‖dirVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [dirVec, Real.Angle.cos_sq_add_sin_sq]
  have h0 := norm_nonneg (dirVec θ)
  nlinarith

/-- A place (height, direction, distance from the axis) as a point of the ambient space. -/
def toPoint (p : Place) : Point := (p.axisDist • dirVec p.direction, p.height)

theorem toPoint_axisDist (p : Place) : ‖(toPoint p).1‖ = p.axisDist := by
  simp [toPoint, norm_smul, norm_dirVec, abs_of_nonneg p.dist_nonneg]

theorem axisDist_pos_of_outside (p : Place) (h : p.Outside) : 0 < p.axisDist := by
  rcases lt_or_eq_of_le p.dist_nonneg with h0 | h0
  · exact h0
  · exfalso
    have h1 : p.height = 1 := by
      have := h.1; unfold coneRadius at this; rw [← h0] at this; linarith [p.height_mem.2]
    exact h.2 ⟨h1, h0.symm⟩

/-- ADDED (F2): `q` lies on `p`'s horizontal ray (same height, same direction), at least as far
out. -/
def RayDom (p q : Point) : Prop := q.2 = p.2 ∧ ∃ c : ℝ, 1 ≤ c ∧ q.1 = c • p.1

/-- ADDED (F2): every place of `X` has a partner in `Y` further out on its own ray. -/
def Dominated (X Y : Set Point) : Prop := ∀ p ∈ X, ∃ q ∈ Y, RayDom p q

theorem rayDom_toPoint {p q : Place} (hh : p.height = q.height) (hd : p.direction = q.direction)
    (hp : 0 < p.axisDist) (hle : p.axisDist ≤ q.axisDist) : RayDom (toPoint p) (toPoint q) := by
  refine ⟨hh.symm, q.axisDist / p.axisDist, (one_le_div hp).2 hle, ?_⟩
  simp only [toPoint, hd, smul_smul]
  rw [div_mul_cancel₀ _ hp.ne']

variable {Ct Ex : Type*}

/-- **No migration** (A10, as encoded on 2026-10-11: the ray is a function of content alone).
TC-030 (W-071; tracker #107): A10 is no longer a field of `Placement` (W-017, W-024, W-025), so
this result and every result below that uses it take the older-encoding assumption
`P.OlderEncodingFixedRay` as an explicit hypothesis `hR`. They hold for the older fixed-ray
picture only; for cells see `Obelisk/Cells.lean`. -/
theorem no_migration (P : Placement Ct Ex) (hR : P.OlderEncodingFixedRay) {e e' : Ex}
    (h : P.expresses e = P.expresses e') :
    (P.place e).height = (P.place e').height ∧ (P.place e).direction = (P.place e').direction := by
  obtain ⟨ray, hray⟩ := hR
  obtain ⟨h1, d1⟩ := hray e
  obtain ⟨h2, d2⟩ := hray e'
  rw [h] at h1 d1
  exact ⟨h1.trans h2.symm, d1.trans d2.symm⟩

def pt (P : Placement Ct Ex) (e : Ex) : Point := toPoint (P.place e)

/-- The places of a set of expressions (a state). -/
def placesOf (P : Placement Ct Ex) (S : Set Ex) : Set Point := pt P '' S

theorem slab_placesOf (P : Placement Ct Ex) (S : Set Ex) :
    ∀ p ∈ placesOf P S, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rintro _ ⟨e, -, rfl⟩
  exact (P.place e).height_mem

/-- ADDED bookkeeping between the record at t′ (state `S₀`) and the record at t (state `S₁`). -/
def ExpressedIn (P : Placement Ct Ex) (S : Set Ex) (c : Ct) : Prop := ∃ e ∈ S, P.expresses e = c
def Ceased (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop :=
  ExpressedIn P S₀ c ∧ ¬ ExpressedIn P S₁ c
def Appeared (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop :=
  ¬ ExpressedIn P S₀ c ∧ ExpressedIn P S₁ c
def Persists (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop :=
  ExpressedIn P S₀ c ∧ ExpressedIn P S₁ c
/-- ADDED: content `c` moved in: some start expression of `c` lies further out than every end
expression of `c` (for finite states: the outermost departure fell). -/
def Inward (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop :=
  ∃ e ∈ S₀, P.expresses e = c ∧
    ∀ e' ∈ S₁, P.expresses e' = c → (P.place e').departure < (P.place e).departure
/-- ADDED: content `c` moved out (the mirror of `Inward`). -/
def Outward (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (c : Ct) : Prop := Inward P S₁ S₀ c

/-- ADDED: a shrink event of the window (some content ceased, or a persisting content moved in). -/
def ShrinkEvent (P : Placement Ct Ex) (S₀ S₁ : Set Ex) : Prop :=
  (∃ c, Ceased P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Inward P S₀ S₁ c)

/-- ADDED: a growth event of the window (some content appeared, or a persisting content moved
out). -/
def GrowthEvent (P : Placement Ct Ex) (S₀ S₁ : Set Ex) : Prop :=
  (∃ c, Appeared P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Outward P S₀ S₁ c)

/-- A growth event of a window is a shrink event of the reversed window. -/
theorem growth_iff_shrink_swap (P : Placement Ct Ex) (S₀ S₁ : Set Ex) :
    GrowthEvent P S₀ S₁ ↔ ShrinkEvent P S₁ S₀ := by
  constructor
  · rintro (⟨c, h1, h2⟩ | ⟨c, ⟨h1, h2⟩, hi⟩)
    · exact Or.inl ⟨c, h2, h1⟩
    · exact Or.inr ⟨c, ⟨h2, h1⟩, hi⟩
  · rintro (⟨c, h1, h2⟩ | ⟨c, ⟨h1, h2⟩, hi⟩)
    · exact Or.inl ⟨c, h2, h1⟩
    · exact Or.inr ⟨c, ⟨h2, h1⟩, hi⟩

/-- ADDED: every start expression has an end expression of the same content at least as far out. -/
def OuterLE (P : Placement Ct Ex) (S S' : Set Ex) : Prop :=
  ∀ e ∈ S, ∃ e' ∈ S', P.expresses e' = P.expresses e ∧
    (P.place e).departure ≤ (P.place e').departure

/-- With no shrink event, every start expression is matched further out at the end. -/
theorem outerLE_of_no_shrink (P : Placement Ct Ex) (S₀ S₁ : Set Ex)
    (h : ¬ ShrinkEvent P S₀ S₁) : OuterLE P S₀ S₁ := by
  intro e he
  by_contra hno
  push_neg at hno
  apply h
  by_cases h1 : ExpressedIn P S₁ (P.expresses e)
  · exact Or.inr ⟨_, ⟨⟨e, he, rfl⟩, h1⟩, e, he, rfl, hno⟩
  · exact Or.inl ⟨_, ⟨e, he, rfl⟩, h1⟩

/-- A10 turns "same content, further out" into ray dominance of the places. -/
theorem dominated_of_outerLE (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) {S S' : Set Ex} (h : OuterLE P S S') :
    Dominated (placesOf P S) (placesOf P S') := by
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨e', he', hc, hd⟩ := h e he
  obtain ⟨hh, hdir⟩ := no_migration P hR hc.symm
  have hdist : (P.place e).axisDist ≤ (P.place e').axisDist := by
    unfold Place.departure at hd; rw [hh] at hd; linarith
  exact ⟨pt P e', ⟨e', he', rfl⟩,
    rayDom_toPoint hh hdir (axisDist_pos_of_outside _ (P.outside e)) hdist⟩

/-! ## 6. W6: zero exactly at the surface -/

/-- In the slab, "not in the cone" means "strictly beyond the surface". (F1, verbatim) -/
lemma beyond_iff (p : Point) (hp : p ∈ slab) : p ∉ cone ↔ 1 - p.2 < ‖p.1‖ := by
  constructor
  · intro h
    by_contra h'
    exact h ⟨hp.1, hp.2, not_lt.mp h'⟩
  · intro h hc
    exact absurd hc.2.2 (not_le.mpr h)

/-- An open piece of the carved region, next to the base point opposite `p`. (F1, verbatim) -/
def carvedCore (p : Point) : Set Point :=
  {q | 0 < q.2} ∩ ({q | q.2 < 1} ∩ ({q | ‖q.1‖ < 1 - q.2} ∩ {q | pair (fromA q) (fromA p) < 0}))

lemma carvedCore_isOpen (p : Point) : IsOpen (carvedCore p) := by
  unfold carvedCore
  refine (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) (continuous_const.sub continuous_snd)).inter
        (isOpen_lt ?_ continuous_const)))
  show Continuous fun q : Point => inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  exact (continuous_fst.inner continuous_const).add
    ((continuous_const.sub continuous_snd).mul continuous_const)

lemma carvedCore_nonempty (p : Point) (hp1 : p.2 ≤ 1) (hout : 1 - p.2 < ‖p.1‖) :
    (carvedCore p).Nonempty := by
  have hr0 : 0 < ‖p.1‖ := by linarith
  have hr2 : ‖p.1‖ ^ 2 ≠ 0 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((‖p.1‖ + (1 - p.2)) / 4) / ‖p.1‖ ^ 2 := ⟨_, rfl⟩
  have hc2 : c * ‖p.1‖ ^ 2 = (‖p.1‖ + (1 - p.2)) / 4 := by rw [hc]; exact div_mul_cancel₀ _ hr2
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) (sq_nonneg _)
  refine ⟨((-c) • p.1, (1 / 2 : ℝ)), ?_, ?_, ?_, ?_⟩
  · show (0 : ℝ) < 1 / 2; norm_num
  · show (1 / 2 : ℝ) < 1; norm_num
  · show ‖(-c) • p.1‖ < 1 - 1 / 2
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc0]
    have h3 : c * ‖p.1‖ * ‖p.1‖ < 1 / 2 * ‖p.1‖ := by
      have e : c * ‖p.1‖ * ‖p.1‖ = c * ‖p.1‖ ^ 2 := by ring
      rw [e, hc2]; linarith
    have := lt_of_mul_lt_mul_right h3 hr0.le
    linarith
  · show inner ℝ ((-c) • p.1) p.1 + (1 - 1 / 2) * (1 - p.2) < 0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [hc2]

lemma carvedCore_subset (C : Set Point) (p : Point) (hpC : p ∈ C) :
    carvedCore p ⊆ cone \ dualIn C := by
  rintro q ⟨h0, h1, h2, h3⟩
  refine ⟨⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, fun hq => ?_⟩
  exact (not_le.mpr (show pair (fromA q) (fromA p) < 0 from h3)) (hq.2.2 p hpC)

/-- New (the same core, for the expressions-only interior). -/
lemma carvedCore_subset_expr (X : Set Point) (p : Point) (hpX : p ∈ X) :
    carvedCore p ⊆ cone \ exprInterior X := by
  rintro q ⟨h0, h1, h2, h3⟩
  refine ⟨⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, fun hq => ?_⟩
  exact (not_le.mpr (show pair (fromA q) (fromA p) < 0 from h3)) (hq.2 p hpX)

/-- **W6, point form.** The interior residual has zero volume exactly when every expression place
lies in the cone (for expressions: on the surface). No drawing rule enters.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem irvVol_zero_iff (X : Set Point) (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    volume (cone \ exprInterior X) = 0 ↔ X ⊆ cone := by
  constructor
  · intro h0 p hp
    by_contra hpc
    have hout : 1 - p.2 < ‖p.1‖ := (beyond_iff p (hX p hp)).mp hpc
    have hpos := lt_of_lt_of_le ((carvedCore_isOpen p).measure_pos volume
      (carvedCore_nonempty p (hX p hp).2 hout)) (measure_mono (carvedCore_subset_expr X p hp))
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  · intro h
    rw [exprInterior_eq_cone_of_subset h, Set.diff_self, measure_empty]

/-- An expression's point is in the cone exactly when its departure is 0. -/
theorem toPoint_mem_cone_iff (p : Place) (hp : p.Outside) : toPoint p ∈ cone ↔ p.departure = 0 := by
  have hn : ‖(toPoint p).1‖ = p.axisDist := toPoint_axisDist p
  have hd := p.departure_nonneg hp
  have hm := p.height_mem
  unfold Place.departure coneRadius at hd ⊢
  constructor
  · rintro ⟨-, -, hx⟩
    have hx' : ‖(toPoint p).1‖ ≤ 1 - p.height := hx
    rw [hn] at hx'
    linarith
  · intro h0
    refine ⟨hm.1, hm.2, ?_⟩
    show ‖(toPoint p).1‖ ≤ 1 - p.height
    rw [hn]; linarith

theorem placesOf_subset_cone_iff (P : Placement Ct Ex) (S : Set Ex) :
    placesOf P S ⊆ cone ↔ ∀ e ∈ S, (P.place e).departure = 0 := by
  constructor
  · intro h e he
    exact (toPoint_mem_cone_iff _ (P.outside e)).1 (h ⟨e, he, rfl⟩)
  · rintro h _ ⟨e, he, rfl⟩
    exact (toPoint_mem_cone_iff _ (P.outside e)).2 (h e he)

theorem exists_pos_dep_iff (P : Placement Ct Ex) (S : Set Ex) :
    (¬ ∀ e ∈ S, (P.place e).departure = 0) ↔ ∃ e ∈ S, 0 < (P.place e).departure := by
  constructor
  · intro h
    push_neg at h
    obtain ⟨e, he, hne⟩ := h
    exact ⟨e, he, lt_of_le_of_ne ((P.place e).departure_nonneg (P.outside e)) (Ne.symm hne)⟩
  · rintro ⟨e, he, hpos⟩ h
    exact hpos.ne' (h e he)

/-- **W6 (on the approved `Placement`).** The interior residual is zero exactly when every
expression of the state has departure 0.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem interior_residual_zero_iff (P : Placement Ct Ex) (S : Set Ex) :
    volume (cone \ exprInterior (placesOf P S)) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0 :=
  (irvVol_zero_iff _ (slab_placesOf P S)).trans (placesOf_subset_cone_iff P S)

theorem irv_eq_zero_iff (P : Placement Ct Ex) (S : Set Ex) :
    irv (placesOf P S) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0 := by
  rw [irv, ENNReal.toReal_eq_zero_iff, ← interior_residual_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (carved_finite _)
  · intro h; exact Or.inl h

/-- **W6, positive form.** The interior residual is positive exactly when some expression
departs. No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem irv_pos_iff (P : Placement Ct Ex) (S : Set Ex) :
    0 < irv (placesOf P S) ↔ ∃ e ∈ S, 0 < (P.place e).departure := by
  rw [← exists_pos_dep_iff, ← irv_eq_zero_iff]
  constructor
  · intro h h'; rw [h'] at h; exact lt_irrefl _ h
  · intro h; exact lt_of_le_of_ne (irv_nonneg _) (Ne.symm h)

/-! ## 7. W7: one expression (F1 sections 5 and 10, verbatim) -/

/-- Move a place toward A by the factor `t` (A fixed). -/
def towardA (t : ℝ) (q : Point) : Point := (t • q.1, 1 - t * (1 - q.2))

lemma fromA_towardA (t : ℝ) (q : Point) : fromA (towardA t q) = t • fromA q := by
  refine Prod.ext rfl ?_
  show 1 - (1 - t * (1 - q.2)) = t * (1 - q.2)
  ring

lemma towardA_mem_cone {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {q : Point} (hq : q ∈ cone) :
    towardA t q ∈ cone := by
  obtain ⟨h0, h1, hx⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ 1 - t * (1 - q.2)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h1)]
  · show 1 - t * (1 - q.2) ≤ 1
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h1)]
  · show ‖t • q.1‖ ≤ 1 - (1 - t * (1 - q.2))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left hx ht.1]

/-- **The carved region is a cone with tip A** (so one expression's carved share of each
horizontal slice is the same at every height). -/
theorem exprInterior_towardA_iff (P : Set Point) {q : Point} (hq : q ∈ cone) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    towardA t q ∈ exprInterior P ↔ q ∈ exprInterior P := by
  constructor
  · rintro ⟨_, hall⟩
    refine ⟨hq, fun p hp => ?_⟩
    have := hall p hp
    rw [fromA_towardA, pair_smul_left] at this
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg ht.1 hneg
    linarith
  · rintro ⟨_, hall⟩
    refine ⟨towardA_mem_cone ⟨ht.1.le, ht.2⟩ hq, fun p hp => ?_⟩
    rw [fromA_towardA, pair_smul_left]
    exact mul_nonneg ht.1.le (hall p hp)

/-- **The carving depends on an expression only through its direction from A.** -/
theorem exprInterior_ray (p p' : Point) {c : ℝ} (hc : 0 < c) (h : fromA p' = c • fromA p) :
    exprInterior {p'} = exprInterior {p} := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    refine ⟨hq, fun x hx => ?_⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have := hall p' (Set.mem_singleton _)
    rw [h, pair_smul_right] at this
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hc hneg
    linarith
  · rintro ⟨hq, hall⟩
    refine ⟨hq, fun x hx => ?_⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [h, pair_smul_right]
    exact mul_nonneg hc.le (hall p (Set.mem_singleton _))

theorem carved_eq_iUnion (P : Set Point) :
    cone \ exprInterior P = ⋃ p ∈ P, cone \ exprInterior {p} := by
  ext q
  simp only [Set.mem_diff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hq, hnot⟩
    by_contra hcon
    push_neg at hcon
    apply hnot
    refine ⟨hq, fun p hp => ?_⟩
    exact (hcon p hp hq).2 p (Set.mem_singleton p)
  · rintro ⟨p, hp, hq, hnot⟩
    refine ⟨hq, fun hI => hnot ⟨hq, fun x hx => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hI.2 _ hp

theorem irv_single_le (P : Set Point) {p : Point} (hp : p ∈ P) :
    volume (cone \ exprInterior {p}) ≤ volume (cone \ exprInterior P) :=
  measure_mono (Set.diff_subset_diff_right (exprInterior_anti (Set.singleton_subset_iff.mpr hp)))

theorem irv_le_sum (P : Finset Point) :
    volume (cone \ exprInterior (P : Set Point)) ≤ ∑ p ∈ P, volume (cone \ exprInterior {p}) := by
  rw [carved_eq_iUnion]
  exact measure_biUnion_finset_le P _

/-- Mirror across the axis: `(x, h) ↦ (−x, h)`. -/
def mirror (q : Point) : Point := (-q.1, q.2)

lemma mirror_measurePreserving : MeasurePreserving mirror volume volume := by
  have h1 : MeasurePreserving (fun x : Plane => -x) volume volume :=
    Measure.measurePreserving_neg volume
  exact h1.prod (MeasurePreserving.id (volume : Measure ℝ))

lemma mem_carved_single {p q : Point} :
    q ∈ cone \ exprInterior {p} ↔ q ∈ cone ∧ pair (fromA q) (fromA p) < 0 := by
  constructor
  · rintro ⟨hq, hn⟩
    refine ⟨hq, ?_⟩
    by_contra h
    push_neg at h
    exact hn ⟨hq, fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h⟩
  · rintro ⟨hq, h⟩
    exact ⟨hq, fun hI => absurd (hI.2 p (Set.mem_singleton p)) (not_le.mpr h)⟩

/-- **One expression carves at most half of the cone** (the share `f(a)` never exceeds ½). -/
theorem carved_single_le_half (p : Point) (hp : p ∈ slab) :
    2 * volume (cone \ exprInterior {p}) ≤ volume cone := by
  have hK : MeasurableSet (cone \ exprInterior {p}) :=
    cone_isClosed.measurableSet.diff
      (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)
  have hpre : volume (mirror ⁻¹' (cone \ exprInterior {p})) = volume (cone \ exprInterior {p}) :=
    mirror_measurePreserving.measure_preimage hK.nullMeasurableSet
  have hdisj : Disjoint (cone \ exprInterior {p}) (mirror ⁻¹' (cone \ exprInterior {p})) := by
    rw [Set.disjoint_left]
    intro q h1 h2
    rw [Set.mem_preimage, mem_carved_single] at h2
    rw [mem_carved_single] at h1
    have a := h1.2
    have b := h2.2
    have hq := h1.1
    change inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) < 0 at a
    change inner ℝ (-q.1) p.1 + (1 - q.2) * (1 - p.2) < 0 at b
    rw [inner_neg_left] at b
    have : 0 ≤ (1 - q.2) * (1 - p.2) := mul_nonneg (by linarith [hq.2.1]) (by linarith [hp.2])
    linarith
  have hsub : (cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p})) ⊆ cone := by
    rintro q (h | h)
    · exact h.1
    · obtain ⟨a, b, c⟩ := h.1
      change ‖-q.1‖ ≤ 1 - q.2 at c
      rw [norm_neg] at c
      exact ⟨a, b, c⟩
  calc 2 * volume (cone \ exprInterior {p})
      = volume (cone \ exprInterior {p}) + volume (mirror ⁻¹' (cone \ exprInterior {p})) := by
        rw [hpre, two_mul]
    _ = volume ((cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p}))) :=
        (measure_union hdisj (hK.preimage mirror_measurePreserving.measurable)).symm
    _ ≤ volume cone := measure_mono hsub

/-! ## 8. W8, W9: dominance along rays, and only the outermost expression matters (new) -/

/-- The core inequality: if `r` is no higher than A and accepts a place further out on `p`'s
horizontal ray, it accepts `p`.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
lemma pair_rayDom {r p q : Point} (hr : r.2 ≤ 1) (hp : p.2 ≤ 1) (h : RayDom p q)
    (hq : 0 ≤ pair (fromA r) (fromA q)) : 0 ≤ pair (fromA r) (fromA p) := by
  obtain ⟨hh, c, hc, hqc⟩ := h
  change 0 ≤ inner ℝ r.1 q.1 + (1 - r.2) * (1 - q.2) at hq
  change 0 ≤ inner ℝ r.1 p.1 + (1 - r.2) * (1 - p.2)
  rw [hqc, hh, real_inner_smul_right] at hq
  have hb : 0 ≤ (1 - r.2) * (1 - p.2) := mul_nonneg (by linarith) (by linarith)
  by_cases ha : 0 ≤ inner ℝ r.1 p.1
  · linarith
  · push_neg at ha
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (neg_nonneg.mpr ha.le)]

/-- **W8.** Further out on the same horizontal ray opposes everything the nearer place opposes:
`RayDom p p' ⇒ I({p'}) ⊆ I({p})`.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem exprInterior_rayDom {p p' : Point} (hp : p.2 ≤ 1) (h : RayDom p p') :
    exprInterior {p'} ⊆ exprInterior {p} := by
  rintro r ⟨hr, hall⟩
  refine ⟨hr, fun x hx => ?_⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact pair_rayDom hr.2.1 hp h (hall p' (Set.mem_singleton p'))

/-- W8 for sets: if every place of `X` is ray-dominated by a place of `Y`, then `I(Y) ⊆ I(X)`.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem exprInterior_dominated {X Y : Set Point} (hX : ∀ p ∈ X, p.2 ≤ 1) (h : Dominated X Y) :
    exprInterior Y ⊆ exprInterior X := by
  rintro r ⟨hr, hall⟩
  refine ⟨hr, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := h p hp
  exact pair_rayDom hr.2.1 (hX p hp) hpq (hall q hq)

/-- Same content, further out at the end: the end interior lies inside the start interior. -/
theorem exprInterior_outerLE (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) {S S' : Set Ex} (h : OuterLE P S S') :
    exprInterior (placesOf P S') ⊆ exprInterior (placesOf P S) :=
  exprInterior_dominated (fun p hp => (slab_placesOf P S p hp).2) (dominated_of_outerLE P hR h)

/-- **W9, structural form.** The interior depends only on which contents are expressed and how
far out each one's outermost expression lies: mutual matching gives equal interiors.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem exprInterior_eq_of_outerLE (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) {S S' : Set Ex} (h₁ : OuterLE P S S')
    (h₂ : OuterLE P S' S) : exprInterior (placesOf P S) = exprInterior (placesOf P S') :=
  le_antisymm (exprInterior_outerLE P hR h₂) (exprInterior_outerLE P hR h₁)

/-- ADDED name. The outermost expressions of a state: those no expression of the same content
exceeds in departure. -/
def Outermost (P : Placement Ct Ex) (S : Set Ex) : Set Ex :=
  {e | e ∈ S ∧ ∀ e' ∈ S, P.expresses e' = P.expresses e →
    (P.place e').departure ≤ (P.place e).departure}

/-- In a finite state every expression has an outermost partner of the same content. -/
theorem exists_outermost (P : Placement Ct Ex) {S : Set Ex} (hS : S.Finite) {e : Ex}
    (he : e ∈ S) : ∃ m ∈ Outermost P S, P.expresses m = P.expresses e ∧
      (P.place e).departure ≤ (P.place m).departure := by
  have hT : {x | x ∈ S ∧ P.expresses x = P.expresses e}.Finite := hS.subset (fun x hx => hx.1)
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {x | x ∈ S ∧ P.expresses x = P.expresses e}
    (fun x => (P.place x).departure) hT ⟨e, he, rfl⟩
  refine ⟨m, ⟨hm.1, fun e' he' hc => ?_⟩, hm.2, hmax e ⟨he, rfl⟩⟩
  exact hmax e' ⟨he', hc.trans hm.2⟩

/-- Two outermost expressions of one content sit at the same place (G24 Q20c line 2). -/
theorem outermost_place_unique (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) {S : Set Ex} {e₁ e₂ : Ex}
    (h₁ : e₁ ∈ Outermost P S) (h₂ : e₂ ∈ Outermost P S) (hc : P.expresses e₁ = P.expresses e₂) :
    P.place e₁ = P.place e₂ := by
  rw [P.same_content_place_eq_iff hR e₁ e₂ hc]
  exact le_antisymm (h₂.2 e₁ h₁.1 hc) (h₁.2 e₂ h₂.1 hc.symm)

/-- **W9.** For a finite state (A10 as encoded), the interior is fixed by the outermost
expressions alone. No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem exprInterior_outermost (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) {S : Set Ex} (hS : S.Finite) :
    exprInterior (placesOf P S) = exprInterior (placesOf P (Outermost P S)) := by
  apply le_antisymm
  · exact exprInterior_anti (fun _ ⟨e, he, hpe⟩ => ⟨e, he.1, hpe⟩)
  · apply exprInterior_outerLE P hR
    intro e he
    obtain ⟨m, hm, hc, hd⟩ := exists_outermost P hS he
    exact ⟨m, hm, hc, hd⟩

/-- **W9, intersection form.** `I(σ) = cone ∩ ⋂ (outermost e) I({place e})`.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem exprInterior_outermost_iInter (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) {S : Set Ex} (hS : S.Finite) :
    exprInterior (placesOf P S) = cone ∩ ⋂ e ∈ Outermost P S, exprInterior {pt P e} := by
  rw [exprInterior_outermost P hR hS, exprInterior_eq_iInter]
  congr 1
  ext q
  simp only [Set.mem_iInter, placesOf, Set.mem_image]
  constructor
  · intro h e he
    exact h (pt P e) ⟨e, he, rfl⟩
  · rintro h _ ⟨e, he, rfl⟩
    exact h e he

/-! ## 9. Closure-type drawing rules (F2 part A, verbatim) -/

/-- ADDED: the state space drawn by a closure-type rule around the cone and the places `X`. -/
def drawn (Dr : ClosureOperator (Set Point)) (X : Set Point) : Set Point := Dr (X ∪ cone)

/-- The gap (residual volume, D3) of the drawn state space, as a real number. -/
def gapOf (Dr : ClosureOperator (Set Point)) (X : Set Point) : ℝ :=
  (volume (drawn Dr X)).toReal - Real.pi / 3

/-- `Encloses Dr Y X`: every place of `X` lies in the state space drawn around `Y`. -/
def Encloses (Dr : ClosureOperator (Set Point)) (Y X : Set Point) : Prop := X ⊆ drawn Dr Y

theorem drawn_mono (Dr : ClosureOperator (Set Point)) {X Y : Set Point} (h : X ⊆ Y) :
    drawn Dr X ⊆ drawn Dr Y :=
  Dr.monotone (Set.union_subset_union_left cone h)

theorem drawn_subset_of_encloses (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (h : Encloses Dr Y X) : drawn Dr X ⊆ drawn Dr Y := by
  unfold drawn
  have h1 : X ∪ cone ⊆ Dr (Y ∪ cone) :=
    Set.union_subset h (fun p hp => Dr.le_closure (Y ∪ cone) (Set.mem_union_right Y hp))
  exact (Dr.le_closure_iff).1 h1

theorem gap_le_of_encloses (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (h : Encloses Dr Y X) (hY : volume (drawn Dr Y) ≠ ⊤) : gapOf Dr X ≤ gapOf Dr Y := by
  unfold gapOf
  have := ENNReal.toReal_mono hY (measure_mono (drawn_subset_of_encloses Dr h))
  linarith

/-- **Erasure law.** A shrink exhibits a start place outside the end state space. -/
theorem shrink_needs_erasure (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (hY : volume (drawn Dr Y) ≠ ⊤) (hshrink : gapOf Dr Y < gapOf Dr X) :
    ∃ p ∈ X, p ∉ drawn Dr Y := by
  by_contra hno
  push_neg at hno
  exact absurd (gap_le_of_encloses Dr (fun p hp => hno p hp) hY) (not_le.mpr hshrink)

/-- ADDED class: a nearer place on the same ray (inside the slab) is covered by the state space
drawn around the farther one. -/
def DomResp (Dr : ClosureOperator (Set Point)) : Prop :=
  ∀ p q : Point, 0 ≤ p.2 → p.2 ≤ 1 → RayDom p q → p ∈ drawn Dr {q}

theorem encloses_of_dominated (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    {X Y : Set Point} (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) (h : Dominated X Y) :
    Encloses Dr Y X := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := h p hp
  exact drawn_mono Dr (Set.singleton_subset_iff.2 hq) (hD p q (hX p hp).1 (hX p hp).2 hpq)

/-! ## 10. W5, W11: the directions at A as a closure, and the certificate (new) -/

/-- ADDED (C06/C01 join). `Cdir X`: the places whose direction from A is accepted by everything
that accepts the cone and `X` (the closed cone of directions at A spanned by the cone and `X`). -/
def CdirFun (X : Set Point) : Set Point :=
  {p | ∀ r : Point, (∀ x ∈ cone ∪ X, 0 ≤ pair (fromA r) (fromA x)) → 0 ≤ pair (fromA r) (fromA p)}

/-- **W5.** `Cdir` is a closure operator: it keeps what it is given, grows with it, and changes
nothing when applied twice.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
def Cdir : ClosureOperator (Set Point) :=
  ClosureOperator.mk₂ CdirFun
    (fun X p hp r hr => hr p (Or.inr hp))
    (by
      intro X Y hXY p hp r hr
      apply hp r
      rintro x (hx | hx)
      · exact hr x (Or.inl hx)
      · exact hXY hx r hr)

theorem mem_Cdir {X : Set Point} {p : Point} : p ∈ Cdir X ↔ p ∈ CdirFun X := Iff.rfl

theorem Cdir_union_cone (Y : Set Point) : Cdir (Y ∪ cone) = Cdir Y := by
  ext p
  rw [mem_Cdir, mem_Cdir]
  constructor
  · intro hp r hr
    apply hp r
    rintro x (hx | hx | hx)
    · exact hr x (Or.inl hx)
    · exact hr x (Or.inr hx)
    · exact hr x (Or.inl hx)
  · intro hp r hr
    apply hp r
    rintro x (hx | hx)
    · exact hr x (Or.inl hx)
    · exact hr x (Or.inr (Or.inl hx))

/-- **W5.** `I(σ) = cone ∩ (Cdir σ)*`: only the directions at A matter.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem exprInterior_Cdir (X : Set Point) : exprInterior (Cdir X) = exprInterior X := by
  apply le_antisymm (exprInterior_anti (Cdir.le_closure X))
  rintro q ⟨hq, hall⟩
  refine ⟨hq, fun p hp => ?_⟩
  rw [mem_Cdir] at hp
  apply hp q
  rintro x (hx | hx)
  · exact cone_accepts hq hx
  · exact hall x hx

/-- **W5.** `Cdir` respects dominance along rays (it is in C06's class `DomResp`).
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem cdir_domResp : DomResp Cdir := by
  intro p q h0 h1 h
  show p ∈ CdirFun ({q} ∪ cone)
  intro r hr
  have hr1 : r.2 ≤ 1 := by
    have hb : (((0 : Plane), (0 : ℝ)) : Point) ∈ cone := by
      refine ⟨le_refl _, zero_le_one, ?_⟩
      show ‖(0 : Plane)‖ ≤ 1 - 0
      simp
    have := hr ((0 : Plane), 0) (Or.inl hb)
    change 0 ≤ inner ℝ r.1 (0 : Plane) + (1 - r.2) * (1 - 0) at this
    rw [inner_zero_right] at this
    linarith
  exact pair_rayDom hr1 h1 h (hr q (Or.inr (Or.inl rfl)))

/-- **W11, the certificate.** If no end place adds a direction at A beyond those of the start, the
end interior contains the start interior.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem interior_certificate {X₀ X₁ : Set Point} (h : X₁ ⊆ Cdir X₀) :
    exprInterior X₀ ⊆ exprInterior X₁ := by
  rw [← exprInterior_Cdir X₀]
  exact exprInterior_anti h

/-- **W11.** `places(σ_t) ⊆ Cdir(σ_t′) ⇒ IRV(σ_t) ≤ IRV(σ_t′)`: no new direction at A, no new
carving. No volume and no drawing rule is computed.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem irv_certificate {X₀ X₁ : Set Point} (h : X₁ ⊆ Cdir X₀) : irv X₁ ≤ irv X₀ :=
  irv_le_of_subset (interior_certificate h)

/-! ## 11. W10: the interior's two routes, with no drawing rule (new) -/

/-- Without a shrink event the interior residual does not fall. The proof is C06's closure
argument applied to `Cdir`: dominance, then enclosure, then the certificate. -/
theorem irv_le_of_outerLE (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) {S₀ S₁ : Set Ex} (h : OuterLE P S₀ S₁) :
    irv (placesOf P S₀) ≤ irv (placesOf P S₁) := by
  have henc : Encloses Cdir (placesOf P S₁) (placesOf P S₀) :=
    encloses_of_dominated Cdir cdir_domResp (slab_placesOf P S₀) (dominated_of_outerLE P hR h)
  have hsub : placesOf P S₀ ⊆ Cdir (placesOf P S₁) := by
    have h2 := henc
    unfold Encloses drawn at h2
    rwa [Cdir_union_cone] at h2
  exact irv_certificate hsub

/-- **W10, falling.** Between two records, the interior residual can fall only if some content
ceased or some persisting content moved in.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem interior_two_routes (P : Placement Ct Ex) (hR : P.OlderEncodingFixedRay) (S₀ S₁ : Set Ex)
    (h : irv (placesOf P S₁) < irv (placesOf P S₀)) : ShrinkEvent P S₀ S₁ := by
  by_contra hno
  exact absurd (irv_le_of_outerLE P hR (outerLE_of_no_shrink P S₀ S₁ hno)) (not_le.mpr h)

/-- **W10, rising.** The interior residual can rise only if some content appeared or some
persisting content moved out.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem interior_growth_routes (P : Placement Ct Ex) (hR : P.OlderEncodingFixedRay) (S₀ S₁ : Set Ex)
    (h : irv (placesOf P S₀) < irv (placesOf P S₁)) : GrowthEvent P S₀ S₁ :=
  (growth_iff_shrink_swap P S₀ S₁).2 (interior_two_routes P hR S₁ S₀ h)

/-! ## 12. W12: the outside gap's two routes (F2 parts B-D, verbatim) -/

theorem convex_cone : Convex ℝ cone := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp0, hp1, hpx⟩ := hp
  obtain ⟨hq0, hq1, hqx⟩ := hq
  have e2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  have e1 : (a • p + b • q).1 = a • p.1 + b • q.1 := by simp
  have hn : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : a * ‖p.1‖ ≤ a * (1 - p.2) := mul_le_mul_of_nonneg_left hpx ha
  have h2 : b * ‖q.1‖ ≤ b * (1 - q.2) := mul_le_mul_of_nonneg_left hqx hb
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; positivity
  · rw [e2]; nlinarith
  · rw [e1, e2]; nlinarith

theorem hull_cone_self {p : Point} (hp : p ∈ cone) : convexHull ℝ ({p} ∪ cone) ⊆ cone :=
  convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 hp) le_rfl) convex_cone

/-- ADDED (E3's shadow rule): the cone together with each place's shadow `conv(cone ∪ {p})`. -/
def shadowFun (X : Set Point) : Set Point := cone ∪ ⋃ p ∈ X, convexHull ℝ ({p} ∪ cone)

/-- The shadow rule is a closure operator. -/
def shadowCl : ClosureOperator (Set Point) :=
  ClosureOperator.mk₂ shadowFun
    (fun X p hp => Or.inr (Set.mem_iUnion₂.2
      ⟨p, hp, subset_convexHull ℝ _ (Set.mem_union_left _ (Set.mem_singleton p))⟩))
    (by
      intro X Y hXY r hr
      rcases hr with hr | hr
      · exact Or.inl hr
      · obtain ⟨p, hp, hrp⟩ := Set.mem_iUnion₂.1 hr
        rcases hXY hp with hpc | hp'
        · exact Or.inl (hull_cone_self hpc hrp)
        · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 hp'
          refine Or.inr (Set.mem_iUnion₂.2 ⟨q, hq, ?_⟩)
          have hsub : convexHull ℝ ({p} ∪ cone) ⊆ convexHull ℝ ({q} ∪ cone) :=
            convexHull_min (Set.union_subset (Set.singleton_subset_iff.2 hpq)
              (Set.subset_union_right.trans (subset_convexHull ℝ _))) (convex_convexHull ℝ _)
          exact hsub hrp)

theorem drawn_shadow_eq (X : Set Point) :
    drawn shadowCl X = cone ∪ ⋃ p ∈ X, convexHull ℝ ({p} ∪ cone) := by
  apply Set.Subset.antisymm
  · intro r hr
    change r ∈ shadowFun (X ∪ cone) at hr
    rcases hr with hr | hr
    · exact Or.inl hr
    · obtain ⟨p, hp, hrp⟩ := Set.mem_iUnion₂.1 hr
      rcases hp with hp | hp
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, hrp⟩)
      · exact Or.inl (hull_cone_self hp hrp)
  · intro r hr
    change r ∈ shadowFun (X ∪ cone)
    rcases hr with hr | hr
    · exact Or.inl hr
    · obtain ⟨p, hp, hrp⟩ := Set.mem_iUnion₂.1 hr
      exact Or.inr (Set.mem_iUnion₂.2 ⟨p, Or.inl hp, hrp⟩)

/-- ADDED (L07): `q` lies in the 45° downward cone with apex `p`. -/
def Reach (q p : Point) : Prop := ‖q.1 - p.1‖ ≤ p.2 - q.2

theorem reach_refl (p : Point) : Reach p p := by simp [Reach]

theorem reach_trans {r q p : Point} (h₁ : Reach r q) (h₂ : Reach q p) : Reach r p := by
  unfold Reach at *
  calc ‖r.1 - p.1‖ ≤ ‖r.1 - q.1‖ + ‖q.1 - p.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (q.2 - r.2) + (p.2 - q.2) := add_le_add h₁ h₂
    _ = p.2 - r.2 := by ring

/-- ADDED: the places themselves and every place above the material end within reach of one. -/
def reachFun (X : Set Point) : Set Point := X ∪ {q | 0 ≤ q.2 ∧ ∃ p ∈ X, Reach q p}

/-- The reach rule is a closure operator. -/
def reachCl : ClosureOperator (Set Point) :=
  ClosureOperator.mk₂ reachFun (fun _ => Set.subset_union_left) (by
    intro X Y hXY r hr
    rcases hr with hr | ⟨h0, p, hp, hrp⟩
    · exact hXY hr
    · rcases hXY hp with hpY | ⟨_, p', hp', hpp'⟩
      · exact Or.inr ⟨h0, p, hpY, hrp⟩
      · exact Or.inr ⟨h0, p', hp', reach_trans hrp hpp'⟩)

/-- The nearer place is on the segment from the farther one to the axis point at its height. -/
theorem mem_hull_of_rayDom {p q : Point} (h0 : 0 ≤ p.2) (h1 : p.2 ≤ 1) (h : RayDom p q) :
    p ∈ convexHull ℝ ({q} ∪ cone) := by
  obtain ⟨hh, c, hc, hqc⟩ := h
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
  have hax : ((0 : EuclideanSpace ℝ (Fin 2)), p.2) ∈ cone := by
    refine ⟨h0, h1, ?_⟩; simp; linarith
  have hq' : q ∈ convexHull ℝ ({q} ∪ cone) :=
    subset_convexHull ℝ _ (Set.mem_union_left _ (Set.mem_singleton q))
  have ha' : ((0 : EuclideanSpace ℝ (Fin 2)), p.2) ∈ convexHull ℝ ({q} ∪ cone) :=
    subset_convexHull ℝ _ (Or.inr hax)
  have hmem := (convex_convexHull ℝ ({q} ∪ cone)) hq' ha'
    (a := c⁻¹) (b := 1 - c⁻¹) (inv_nonneg.mpr hc0.le)
    (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hc) (by ring)
  convert hmem using 1
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1, p2⟩ := p
  simp only at hh hqc
  subst hh hqc
  ext1
  · simp [smul_smul, inv_mul_cancel₀ hc0.ne']
  · simp; ring

/-- The hull rule respects dominance. -/
theorem hull_domResp : DomResp (convexHull ℝ) :=
  fun _ _ h0 h1 h => mem_hull_of_rayDom h0 h1 h

/-- The shadow rule respects dominance. -/
theorem shadow_domResp : DomResp shadowCl := by
  intro p q h0 h1 h
  change p ∈ shadowFun ({q} ∪ cone)
  exact Or.inr (Set.mem_iUnion₂.2
    ⟨q, Set.mem_union_left _ (Set.mem_singleton q), mem_hull_of_rayDom h0 h1 h⟩)

/-- Under the reach rule, a place strictly beyond the surface is covered by no other place at its
own height. -/
theorem reach_uncovers {p q : Point} (hh : q.2 = p.2) (hne : p ≠ q) (hout : 1 - p.2 < ‖p.1‖) :
    p ∉ drawn reachCl {q} := by
  intro hp
  change p ∈ reachFun ({q} ∪ cone) at hp
  rcases hp with (hq | hc) | ⟨_, s, hs, hps⟩
  · exact hne hq
  · exact absurd hc.2.2 (not_le.mpr hout)
  · rcases hs with hsq | hsc
    · have hs' : s = q := hsq
      subst hs'
      unfold Reach at hps
      rw [hh, sub_self] at hps
      have : p.1 - s.1 = 0 := norm_le_zero_iff.1 hps
      exact hne (Prod.ext (sub_eq_zero.1 this) hh.symm)
    · obtain ⟨-, -, hsx⟩ := hsc
      unfold Reach at hps
      have := norm_sub_norm_le p.1 s.1
      linarith

/-- The reach rule is closure-type but not dominance-respecting (C06's fork). -/
theorem reach_not_domResp : ¬ DomResp reachCl := by
  intro hD
  have hu : ‖dirVec 0‖ = 1 := norm_dirVec 0
  have hray : RayDom (dirVec 0, (1 / 2 : ℝ)) ((2 : ℝ) • dirVec 0, 1 / 2) :=
    ⟨rfl, 2, by norm_num, rfl⟩
  have hmem := hD (dirVec 0, 1 / 2) ((2 : ℝ) • dirVec 0, 1 / 2) (by norm_num) (by norm_num) hray
  refine reach_uncovers (p := (dirVec 0, 1 / 2)) (q := ((2 : ℝ) • dirVec 0, 1 / 2)) rfl ?_ ?_ hmem
  · intro h
    have h1 := congrArg (fun x : Point => ‖x.1‖) h
    simp only [norm_smul, hu, Real.norm_eq_abs] at h1
    norm_num at h1
  · show 1 - 1 / 2 < ‖dirVec 0‖
    rw [hu]; norm_num

/-- What an erased trace is made of (F2, verbatim). -/
theorem erased_place_route (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    (P : Placement Ct Ex) (hR : P.OlderEncodingFixedRay) (S₀ S₁ : Set Ex) {e : Ex} (he : e ∈ S₀)
    (hun : pt P e ∉ drawn Dr (placesOf P S₁)) :
    Ceased P S₀ S₁ (P.expresses e) ∨
      (Persists P S₀ S₁ (P.expresses e) ∧ ∀ e' ∈ S₁, P.expresses e' = P.expresses e →
        (P.place e').departure < (P.place e).departure) := by
  by_cases h1 : ExpressedIn P S₁ (P.expresses e)
  · right
    refine ⟨⟨⟨e, he, rfl⟩, h1⟩, ?_⟩
    intro e' he' hce'
    by_contra hle
    push_neg at hle
    apply hun
    obtain ⟨hh, hd⟩ := no_migration P hR hce'.symm
    have hdist : (P.place e).axisDist ≤ (P.place e').axisDist := by
      unfold Place.departure at hle; rw [hh] at hle; linarith
    have hray : RayDom (pt P e) (pt P e') :=
      rayDom_toPoint hh hd (axisDist_pos_of_outside _ (P.outside e)) hdist
    have hin := hD (pt P e) (pt P e') (P.place e).height_mem.1 (P.place e).height_mem.2 hray
    have hmem : pt P e' ∈ placesOf P S₁ := ⟨e', he', rfl⟩
    exact drawn_mono Dr (Set.singleton_subset_iff.2 hmem) hin
  · left; exact ⟨⟨e, he, rfl⟩, h1⟩

/-- **W12, falling (C06's two routes, F2 verbatim).** -/
theorem two_routes (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr) (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay)
    (S₀ S₁ : Set Ex) (hfin : volume (drawn Dr (placesOf P S₁)) ≠ ⊤)
    (hshrink : gapOf Dr (placesOf P S₁) < gapOf Dr (placesOf P S₀)) :
    (∃ c, Ceased P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Inward P S₀ S₁ c) := by
  obtain ⟨_, ⟨e, he, rfl⟩, hun⟩ := shrink_needs_erasure Dr hfin hshrink
  rcases erased_place_route Dr hD P hR S₀ S₁ he hun with h | ⟨hp, hall⟩
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr ⟨_, hp, e, he, rfl, hall⟩

/-- **W12, rising (C06's mirror law, F2 verbatim).** -/
theorem growth_routes (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr) (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay)
    (S₀ S₁ : Set Ex) (hfin : volume (drawn Dr (placesOf P S₀)) ≠ ⊤)
    (hgrow : gapOf Dr (placesOf P S₀) < gapOf Dr (placesOf P S₁)) :
    (∃ c, Appeared P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Outward P S₀ S₁ c) := by
  rcases two_routes Dr hD P hR S₁ S₀ hfin hgrow with ⟨c, h1, h2⟩ | ⟨c, ⟨h1, h2⟩, hi⟩
  · exact Or.inl ⟨c, h2, h1⟩
  · exact Or.inr ⟨c, ⟨h2, h1⟩, hi⟩

theorem L3_of_gaps {M Ax : Type*} [LinearOrder M] (W : WindowData M Ax) (n : Normalization)
    {g₀ g₁ y : ℝ} (h0 : W.gapStart = some g₀) (h1 : W.gapStop = some g₁)
    (hy : W.L3 n = some y) : y = n.toFun (g₀ - g₁) := by
  obtain ⟨r, hr, hry⟩ := (W.L3_eq_some_iff n y).1 hy
  simp only [WindowData.rawChange, h0, h1, Option.some.injEq] at hr
  rw [← hry, ← hr]

/-- **W12 on the State Law's window data, every admissible normalization (F2 verbatim).** -/
theorem two_routes_window {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    (hD : DomResp Dr) (P : Placement Ct Ex) (hR : P.OlderEncodingFixedRay) (S₀ S₁ : Set Ex)
    (hfin : volume (drawn Dr (placesOf P S₁)) ≠ ⊤) (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = some (gapOf Dr (placesOf P S₀)))
    (h1 : W.gapStop = some (gapOf Dr (placesOf P S₁)))
    {y : ℝ} (hy : W.L3 n = some y) (hpos : 0 < y) :
    (∃ c, Ceased P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Inward P S₀ S₁ c) := by
  apply two_routes Dr hD P hR S₀ S₁ hfin
  rw [L3_of_gaps W n h0 h1 hy] at hpos
  have := (n.pos_iff _).1 hpos
  linarith

/-! ## 13. W13: the two residuals move in opposite directions only in mixed windows (new) -/

/-- **W13.** Under a dominance-respecting drawing rule with finite drawn volumes, if the gap and the
interior residual move strictly in opposite directions, the window has a growth event and a shrink
event. No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem residuals_oppose_needs_mixed (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    (P : Placement Ct Ex) (hR : P.OlderEncodingFixedRay) (S₀ S₁ : Set Ex)
    (hfin₀ : volume (drawn Dr (placesOf P S₀)) ≠ ⊤)
    (hfin₁ : volume (drawn Dr (placesOf P S₁)) ≠ ⊤)
    (h : (gapOf Dr (placesOf P S₀) < gapOf Dr (placesOf P S₁) ∧
          irv (placesOf P S₁) < irv (placesOf P S₀)) ∨
         (gapOf Dr (placesOf P S₁) < gapOf Dr (placesOf P S₀) ∧
          irv (placesOf P S₀) < irv (placesOf P S₁))) :
    GrowthEvent P S₀ S₁ ∧ ShrinkEvent P S₀ S₁ := by
  rcases h with ⟨hg, hi⟩ | ⟨hg, hi⟩
  · exact ⟨growth_routes Dr hD P hR S₀ S₁ hfin₀ hg, interior_two_routes P hR S₀ S₁ hi⟩
  · exact ⟨interior_growth_routes P hR S₀ S₁ hi, two_routes Dr hD P hR S₀ S₁ hfin₁ hg⟩

/-- **HY-W part (a), growth-only windows.** With no shrink event, neither residual falls. -/
theorem growth_only_no_fall (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) (S₀ S₁ : Set Ex) (hfin₁ : volume (drawn Dr (placesOf P S₁)) ≠ ⊤)
    (h : ¬ ShrinkEvent P S₀ S₁) :
    gapOf Dr (placesOf P S₀) ≤ gapOf Dr (placesOf P S₁) ∧
      irv (placesOf P S₀) ≤ irv (placesOf P S₁) :=
  ⟨not_lt.mp (fun hlt => h (two_routes Dr hD P hR S₀ S₁ hfin₁ hlt)),
    not_lt.mp (fun hlt => h (interior_two_routes P hR S₀ S₁ hlt))⟩

/-- **HY-W part (a), shrink-only windows.** With no growth event, neither residual rises. -/
theorem shrink_only_no_rise (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    (P : Placement Ct Ex)
    (hR : P.OlderEncodingFixedRay) (S₀ S₁ : Set Ex) (hfin₀ : volume (drawn Dr (placesOf P S₀)) ≠ ⊤)
    (h : ¬ GrowthEvent P S₀ S₁) :
    gapOf Dr (placesOf P S₁) ≤ gapOf Dr (placesOf P S₀) ∧
      irv (placesOf P S₁) ≤ irv (placesOf P S₀) :=
  ⟨not_lt.mp (fun hlt => h (growth_routes Dr hD P hR S₀ S₁ hfin₀ hlt)),
    not_lt.mp (fun hlt => h (interior_growth_routes P hR S₀ S₁ hlt))⟩

/-! ## 14. W14: the zero sets agree under the hull and shadow rules (new joins; P3 from F3/C10) -/

/-- The shadow of one place (E3): the convex hull of the place and the cone. -/
def shadowOf (p : Point) : Set Point := convexHull ℝ ({p} ∪ cone)

/-- The point at height 1/4 on the axis is interior to the cone. (F3, verbatim) -/
theorem center_mem_interior : ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 4 : ℝ)) ∈ interior cone := by
  rw [mem_interior]
  refine ⟨Metric.ball _ (1 / 4), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  intro q hq
  rw [Metric.mem_ball, Prod.dist_eq] at hq
  have h1 : dist q.1 0 < 1 / 4 := lt_of_le_of_lt (le_max_left _ _) hq
  have h2 : dist q.2 (1 / 4) < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) hq
  rw [dist_zero_right] at h1
  rw [Real.dist_eq, abs_lt] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **P3, hard half (F3's `vol_shadow_diff_pos`, with `{p} ∪ cone`).** A place off the cone casts a
shadow with positive volume outside the cone. -/
theorem vol_shadowOf_diff_pos {p : Point} (hp : p ∉ cone) : 0 < volume (shadowOf p \ cone) := by
  set c : Point := ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 4 : ℝ)) with hc_def
  have hconv : Convex ℝ (shadowOf p) := convex_convexHull ℝ _
  have hcone_sub : cone ⊆ shadowOf p := Set.subset_union_right.trans (subset_convexHull ℝ _)
  have hpmem : p ∈ shadowOf p := subset_convexHull ℝ _ (Or.inl rfl)
  have hci : c ∈ interior (shadowOf p) := interior_mono hcone_sub center_mem_interior
  have hseg := hconv.openSegment_interior_closure_subset_interior hci (subset_closure hpmem)
  have hopen : IsOpen coneᶜ := cone_isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  set t : ℝ := min (1 / 2) (ε / (2 * (dist c p + 1))) with ht
  have hdp : 0 ≤ dist c p := dist_nonneg
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set z : Point := t • c + (1 - t) • p with hz_def
  have hz_seg : z ∈ openSegment ℝ c p := ⟨t, 1 - t, ht0, by linarith, by ring, rfl⟩
  have hz_near : dist z p < ε := by
    have e : z - p = t • (c - p) := by
      rw [hz_def, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    calc t * dist c p ≤ ε / (2 * (dist c p + 1)) * dist c p := by
          gcongr; exact min_le_right _ _
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hz_out : z ∈ coneᶜ := hball (Metric.mem_ball.mpr hz_near)
  have hU : IsOpen (interior (shadowOf p) ∩ coneᶜ) := isOpen_interior.inter hopen
  have hpos : 0 < volume (interior (shadowOf p) ∩ coneᶜ) :=
    hU.measure_pos volume ⟨z, hseg hz_seg, hz_out⟩
  exact lt_of_lt_of_le hpos (measure_mono (fun x hx => ⟨interior_subset hx.1, hx.2⟩))

/-- **P3 for the hull rule (C10Attack's `hull_P3`, on `drawn`).** -/
theorem hull_P3 (X : Set Point) : volume (drawn (convexHull ℝ) X \ cone) = 0 ↔ X ⊆ cone := by
  constructor
  · intro h p hp
    by_contra hpc
    have hsub : shadowOf p \ cone ⊆ drawn (convexHull ℝ) X \ cone := fun x hx =>
      ⟨convexHull_mono (Set.union_subset_union_left cone (Set.singleton_subset_iff.mpr hp)) hx.1,
        hx.2⟩
    have := lt_of_lt_of_le (vol_shadowOf_diff_pos hpc) (measure_mono hsub)
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    have : drawn (convexHull ℝ) X = cone := by
      show convexHull ℝ (X ∪ cone) = cone
      rw [Set.union_eq_right.mpr h, convex_cone.convexHull_eq]
    rw [this, Set.diff_self, measure_empty]

/-- **P3 for the shadow rule (F3's `shadow_P3`, on `drawn`, any set of places).** -/
theorem shadow_P3 (X : Set Point) : volume (drawn shadowCl X \ cone) = 0 ↔ X ⊆ cone := by
  rw [drawn_shadow_eq]
  constructor
  · intro h p hp
    by_contra hpc
    have hsub : shadowOf p \ cone ⊆ (cone ∪ ⋃ p ∈ X, convexHull ℝ ({p} ∪ cone)) \ cone :=
      fun x hx => ⟨Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, hx.1⟩), hx.2⟩
    have := lt_of_lt_of_le (vol_shadowOf_diff_pos hpc) (measure_mono hsub)
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    have : (cone ∪ ⋃ p ∈ X, convexHull ℝ ({p} ∪ cone)) \ cone = ∅ := by
      rw [Set.diff_eq_empty]
      rintro x (hx | hx)
      · exact hx
      · obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 hx
        exact hull_cone_self (h hp) hxp
    rw [this, measure_empty]

/-- **W14, volume form, hull rule (no finiteness needed).** Outside residual zero ⇔ interior
residual zero ⇔ every departure zero.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem zero_sets_agree_hull_vol (P : Placement Ct Ex) (S : Set Ex) :
    (volume (drawn (convexHull ℝ) (placesOf P S) \ cone) = 0 ↔
      volume (cone \ exprInterior (placesOf P S)) = 0) ∧
    (volume (cone \ exprInterior (placesOf P S)) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0) :=
  ⟨(hull_P3 _).trans (irvVol_zero_iff _ (slab_placesOf P S)).symm,
    interior_residual_zero_iff P S⟩

/-- **W14, volume form, shadow rule.**
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem zero_sets_agree_shadow_vol (P : Placement Ct Ex) (S : Set Ex) :
    (volume (drawn shadowCl (placesOf P S) \ cone) = 0 ↔
      volume (cone \ exprInterior (placesOf P S)) = 0) ∧
    (volume (cone \ exprInterior (placesOf P S)) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0) :=
  ⟨(shadow_P3 _).trans (irvVol_zero_iff _ (slab_placesOf P S)).symm,
    interior_residual_zero_iff P S⟩

/-- The drawn gap is the volume of the drawn residual space, when the drawn volume is finite. -/
theorem gapOf_eq (Dr : ClosureOperator (Set Point)) (X : Set Point)
    (hfin : volume (drawn Dr X) ≠ ⊤) : gapOf Dr X = (volume (drawn Dr X \ cone)).toReal := by
  have hc : volume cone ≠ ⊤ := by rw [volume_cone]; exact ENNReal.ofReal_ne_top
  have hsub : cone ⊆ drawn Dr X := fun p hp => Dr.le_closure _ (Set.mem_union_right X hp)
  rw [measure_sdiff hsub cone_isClosed.measurableSet.nullMeasurableSet hc,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin, volume_cone,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- A vertical tube of radius `R` over the slab. -/
def tube (R : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ R}

theorem convex_tube (R : ℝ) : Convex ℝ (tube R) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp0, hp1, hpx⟩ := hp
  obtain ⟨hq0, hq1, hqx⟩ := hq
  have e2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  have e1 : (a • p + b • q).1 = a • p.1 + b • q.1 := by simp
  have hn : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : a * ‖p.1‖ ≤ a * R := mul_le_mul_of_nonneg_left hpx ha
  have h2 : b * ‖q.1‖ ≤ b * R := mul_le_mul_of_nonneg_left hqx hb
  have hR : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; positivity
  · rw [e2]; nlinarith
  · show ‖(a • p + b • q).1‖ ≤ R
    rw [e1]; linarith

theorem volume_tube_ne_top (R : ℝ) (hR : 0 ≤ R) : volume (tube R) ≠ ⊤ := by
  have hv := volume_slices (fun _ : ℝ => R) continuous_const (fun _ _ => hR)
  have e : tube R = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun _ : ℝ => R) p.2} := rfl
  rw [e, hv]; exact ENNReal.ofReal_ne_top

/-- ADDED (finitely many expressions): the hull of finitely many places has finite volume. -/
theorem hull_volume_ne_top {X : Set Point} (hX : X.Finite)
    (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) : volume (drawn (convexHull ℝ) X) ≠ ⊤ := by
  obtain ⟨B, hB⟩ := (hX.image (fun p : Point => ‖p.1‖)).bddAbove
  have hsub : X ∪ cone ⊆ tube (max B 1) := by
    rintro p (hp | ⟨h0, h1, hx⟩)
    · exact ⟨(hslab p hp).1, (hslab p hp).2, le_trans (hB ⟨p, hp, rfl⟩) (le_max_left _ _)⟩
    · exact ⟨h0, h1, by linarith [le_max_right B 1]⟩
  exact ne_top_of_le_ne_top (volume_tube_ne_top _ (le_trans zero_le_one (le_max_right _ _)))
    (measure_mono (convexHull_min hsub (convex_tube _)))

theorem shadow_sub_hull (X : Set Point) : drawn shadowCl X ⊆ drawn (convexHull ℝ) X := by
  rw [drawn_shadow_eq]
  rintro r (hr | hr)
  · show r ∈ convexHull ℝ (X ∪ cone)
    exact subset_convexHull ℝ _ (Or.inr hr)
  · show r ∈ convexHull ℝ (X ∪ cone)
    obtain ⟨p, hp, hrp⟩ := Set.mem_iUnion₂.1 hr
    exact convexHull_mono (Set.union_subset_union_left cone (Set.singleton_subset_iff.2 hp)) hrp

theorem shadow_volume_ne_top {X : Set Point} (hX : X.Finite)
    (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) : volume (drawn shadowCl X) ≠ ⊤ :=
  ne_top_of_le_ne_top (hull_volume_ne_top hX hslab) (measure_mono (shadow_sub_hull X))

lemma placesOf_finite (P : Placement Ct Ex) {S : Set Ex} (hS : S.Finite) :
    (placesOf P S).Finite := hS.image _

/-- Any drawing rule with P3: gap zero ⇔ every departure zero. -/
theorem gap_eq_zero_iff_of_P3 (Dr : ClosureOperator (Set Point)) (P : Placement Ct Ex) (S : Set Ex)
    (hfin : volume (drawn Dr (placesOf P S)) ≠ ⊤)
    (hP3 : volume (drawn Dr (placesOf P S) \ cone) = 0 ↔ placesOf P S ⊆ cone) :
    gapOf Dr (placesOf P S) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0 := by
  rw [gapOf_eq Dr _ hfin, ENNReal.toReal_eq_zero_iff]
  have hne : volume (drawn Dr (placesOf P S) \ cone) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset)
  constructor
  · rintro (h | h)
    · exact (placesOf_subset_cone_iff P S).1 (hP3.1 h)
    · exact absurd h hne
  · intro h
    exact Or.inl (hP3.2 ((placesOf_subset_cone_iff P S).2 h))

/-- Any drawing rule with P3: gap positive ⇔ some departure positive. -/
theorem gap_pos_iff_of_P3 (Dr : ClosureOperator (Set Point)) (P : Placement Ct Ex) (S : Set Ex)
    (hfin : volume (drawn Dr (placesOf P S)) ≠ ⊤)
    (hP3 : volume (drawn Dr (placesOf P S) \ cone) = 0 ↔ placesOf P S ⊆ cone) :
    0 < gapOf Dr (placesOf P S) ↔ ∃ e ∈ S, 0 < (P.place e).departure := by
  rw [← exists_pos_dep_iff, ← gap_eq_zero_iff_of_P3 Dr P S hfin hP3]
  have h0 : 0 ≤ gapOf Dr (placesOf P S) := by
    rw [gapOf_eq Dr _ hfin]; exact ENNReal.toReal_nonneg
  constructor
  · intro h h'; rw [h'] at h; exact lt_irrefl _ h
  · intro h; exact lt_of_le_of_ne h0 (Ne.symm h)

theorem gap_eq_zero_iff_hull (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite) :
    gapOf (convexHull ℝ) (placesOf P S) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0 :=
  gap_eq_zero_iff_of_P3 _ P S
    (hull_volume_ne_top (placesOf_finite P hS) (slab_placesOf P S)) (hull_P3 _)

theorem gap_eq_zero_iff_shadow (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite) :
    gapOf shadowCl (placesOf P S) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0 :=
  gap_eq_zero_iff_of_P3 _ P S
    (shadow_volume_ne_top (placesOf_finite P hS) (slab_placesOf P S)) (shadow_P3 _)

theorem gap_pos_iff_hull (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite) :
    0 < gapOf (convexHull ℝ) (placesOf P S) ↔ ∃ e ∈ S, 0 < (P.place e).departure :=
  gap_pos_iff_of_P3 _ P S
    (hull_volume_ne_top (placesOf_finite P hS) (slab_placesOf P S)) (hull_P3 _)

theorem gap_pos_iff_shadow (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite) :
    0 < gapOf shadowCl (placesOf P S) ↔ ∃ e ∈ S, 0 < (P.place e).departure :=
  gap_pos_iff_of_P3 _ P S
    (shadow_volume_ne_top (placesOf_finite P hS) (slab_placesOf P S)) (shadow_P3 _)

/-- **W14 (hull rule, finitely many expressions).** gap = 0 ⇔ IRV = 0 ⇔ every departure is 0.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem zero_sets_agree_hull (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite) :
    (gapOf (convexHull ℝ) (placesOf P S) = 0 ↔ irv (placesOf P S) = 0) ∧
    (irv (placesOf P S) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0) :=
  ⟨(gap_eq_zero_iff_hull P S hS).trans (irv_eq_zero_iff P S).symm, irv_eq_zero_iff P S⟩

/-- **W14 (shadow rule, finitely many expressions).**
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem zero_sets_agree_shadow (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite) :
    (gapOf shadowCl (placesOf P S) = 0 ↔ irv (placesOf P S) = 0) ∧
    (irv (placesOf P S) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0) :=
  ⟨(gap_eq_zero_iff_shadow P S hS).trans (irv_eq_zero_iff P S).symm, irv_eq_zero_iff P S⟩

/-! ## 15. W15: total gap = outside residual + interior residual (F1, plus the hull/shadow joins) -/

/-- **Total gap (F1's `totalGap_eq`, verbatim).** -/
theorem totalGap_eq (S : StateSpace) :
    (volume (symmDiff S.carrier (dualIn S.carrier))).toReal = S.residualVolume + IRV S.carrier := by
  rw [symmDiff_dualIn S.carrier S.cone_subset]
  have hdisj : Disjoint (S.carrier \ cone) (cone \ dualIn S.carrier) :=
    Set.disjoint_left.mpr fun x hx hy => hx.2 hy.1
  have hm : MeasurableSet (cone \ dualIn S.carrier) :=
    cone_isClosed.measurableSet.diff (dualIn_isClosed _).measurableSet
  rw [measure_union hdisj hm]
  have h1 : volume (S.carrier \ cone) ≠ ⊤ :=
    ne_top_of_le_ne_top S.finite (measure_mono Set.sdiff_subset)
  have h2 : volume (cone \ dualIn S.carrier) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.sdiff_subset)
  rw [ENNReal.toReal_add h1 h2, IRV]
  congr 1
  exact S.residualVolume_eq.1.symm

theorem dualIn_drawn_hull (X : Set Point) : dualIn (drawn (convexHull ℝ) X) = exprInterior X := by
  apply dualIn_of_between
  · intro x hx
    show x ∈ convexHull ℝ (X ∪ cone)
    apply subset_convexHull ℝ
    rcases hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx
  · show convexHull ℝ (X ∪ cone) ⊆ convexHull ℝ (cone ∪ X)
    apply convexHull_mono
    rintro x (hx | hx)
    · exact Or.inr hx
    · exact Or.inl hx

theorem dualIn_drawn_shadow (X : Set Point) : dualIn (drawn shadowCl X) = exprInterior X := by
  rw [drawn_shadow_eq]
  apply dualIn_of_between
  · rintro x (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, subset_convexHull ℝ _ (Or.inl rfl)⟩)
  · apply Set.union_subset (Set.subset_union_left.trans (subset_convexHull ℝ _))
    apply Set.iUnion₂_subset
    intro p hp
    apply convexHull_mono
    rintro y (hy | hy)
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Or.inr hp
    · exact Or.inl hy

/-- If the drawn state space has the expressions' dual interior, total gap = gap + irv. -/
theorem totalGap_of_dualIn (S : StateSpace) (X : Set Point)
    (hI : dualIn S.carrier = exprInterior X) :
    (volume (symmDiff S.carrier (exprInterior X))).toReal = S.residualVolume + irv X := by
  have h2 : IRV S.carrier = irv X := by unfold IRV irv; rw [hI]
  rw [← hI, totalGap_eq, h2]

/-- **W15, hull rule.** `vol(S Δ I(σ)) = gap + IRV` for a state space drawn by the hull rule.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem totalGap_hull (S : StateSpace) (X : Set Point) (hS : S.carrier = drawn (convexHull ℝ) X) :
    (volume (symmDiff S.carrier (exprInterior X))).toReal = S.residualVolume + irv X :=
  totalGap_of_dualIn S X (by rw [hS]; exact dualIn_drawn_hull X)

/-- **W15, shadow rule.**
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem totalGap_shadow (S : StateSpace) (X : Set Point) (hS : S.carrier = drawn shadowCl X) :
    (volume (symmDiff S.carrier (exprInterior X))).toReal = S.residualVolume + irv X :=
  totalGap_of_dualIn S X (by rw [hS]; exact dualIn_drawn_shadow X)

/-! ## 15b. The hull and shadow drawings of finitely many places are admissible (new) -/

lemma cone_isCompact : IsCompact cone := by
  apply Metric.isCompact_of_isClosed_isBounded cone_isClosed
  refine (Metric.isBounded_closedBall (x := (0 : Point)) (r := 1)).subset ?_
  rintro p ⟨h0, h1, hx⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  apply max_le
  · linarith [norm_nonneg p.1]
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- The join of a point with a compact set is compact. -/
lemma isCompact_join_point (x : Point) {K : Set Point} (hK : IsCompact K) :
    IsCompact (convexJoin ℝ {x} K) := by
  have e : convexJoin ℝ {x} K =
      (fun z : ℝ × Point => (1 - z.1) • x + z.1 • z.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ K) := by
    apply Set.Subset.antisymm
    · intro w hw
      rw [convexJoin_singleton_left] at hw
      obtain ⟨y, hy, hw⟩ := Set.mem_iUnion₂.1 hw
      rw [segment_eq_image] at hw
      obtain ⟨θ, hθ, rfl⟩ := hw
      exact ⟨(θ, y), ⟨hθ, hy⟩, rfl⟩
    · rintro w ⟨⟨θ, y⟩, ⟨hθ, hy⟩, rfl⟩
      rw [convexJoin_singleton_left]
      refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
      rw [segment_eq_image]
      exact ⟨θ, hθ, rfl⟩
  rw [e]
  exact (isCompact_Icc.prod hK).image (by fun_prop)

/-- The hull drawing of finitely many places is compact. -/
theorem hull_isCompact {X : Set Point} (hX : X.Finite) : IsCompact (drawn (convexHull ℝ) X) := by
  show IsCompact (convexHull ℝ (X ∪ cone))
  refine Set.Finite.induction_on (motive := fun X _ => IsCompact (convexHull ℝ (X ∪ cone)))
    X hX ?_ ?_
  · rw [Set.empty_union, convex_cone.convexHull_eq]; exact cone_isCompact
  · intro a s _ _ ih
    rw [Set.insert_union, convexHull_insert ⟨apexPt, Or.inr apex_mem_cone⟩]
    exact isCompact_join_point a ih

/-- The shadow drawing of finitely many places is compact. -/
theorem shadow_isCompact {X : Set Point} (hX : X.Finite) : IsCompact (drawn shadowCl X) := by
  rw [drawn_shadow_eq]
  refine cone_isCompact.union (hX.isCompact_biUnion fun p _ => ?_)
  rw [Set.singleton_union, convexHull_insert ⟨apexPt, apex_mem_cone⟩, convex_cone.convexHull_eq]
  exact isCompact_join_point p cone_isCompact

lemma convex_slab : Convex ℝ slab := by
  intro p hp q hq a b ha hb hab
  have e2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  refine ⟨?_, ?_⟩
  · show 0 ≤ (a • p + b • q).2
    rw [e2]; nlinarith [mul_nonneg ha hp.1, mul_nonneg hb hq.1]
  · show (a • p + b • q).2 ≤ 1
    rw [e2]; nlinarith [mul_le_mul_of_nonneg_left hp.2 ha, mul_le_mul_of_nonneg_left hq.2 hb]

/-- The hull drawing of finitely many places in the slab meets A5-A8: an admissible state space. -/
def hullSpace (X : Set Point) (hX : X.Finite) (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    StateSpace where
  carrier := drawn (convexHull ℝ) X
  measurable := (hull_isCompact hX).isClosed.measurableSet
  cone_subset := fun p hp => (convexHull ℝ).le_closure (X ∪ cone) (Set.mem_union_right X hp)
  slab := fun p hp => convexHull_min (Set.union_subset (fun q hq => hslab q hq)
    (fun q hq => by exact ⟨hq.1, hq.2.1⟩)) convex_slab hp
  finite := hull_volume_ne_top hX hslab

/-- The shadow drawing of finitely many places in the slab is an admissible state space. -/
def shadowSpace (X : Set Point) (hX : X.Finite) (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    StateSpace where
  carrier := drawn shadowCl X
  measurable := (shadow_isCompact hX).isClosed.measurableSet
  cone_subset := fun p hp => shadowCl.le_closure (X ∪ cone) (Set.mem_union_right X hp)
  slab := fun p hp => (hullSpace X hX hslab).slab p (shadow_sub_hull X hp)
  finite := shadow_volume_ne_top hX hslab

theorem hullSpace_gap (X : Set Point) (hX : X.Finite) (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    (hullSpace X hX hslab).residualVolume = gapOf (convexHull ℝ) X := rfl

theorem shadowSpace_gap (X : Set Point) (hX : X.Finite) (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    (shadowSpace X hX hslab).residualVolume = gapOf shadowCl X := rfl

/-- **W15, hull rule, unconditional for finitely many places.**
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem totalGap_hull_finite (X : Set Point) (hX : X.Finite)
    (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    (volume (symmDiff (drawn (convexHull ℝ) X) (exprInterior X))).toReal =
      gapOf (convexHull ℝ) X + irv X :=
  totalGap_hull (hullSpace X hX hslab) X rfl

/-- **W15, shadow rule, unconditional for finitely many places.**
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem totalGap_shadow_finite (X : Set Point) (hX : X.Finite)
    (hslab : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    (volume (symmDiff (drawn shadowCl X) (exprInterior X))).toReal = gapOf shadowCl X + irv X :=
  totalGap_shadow (shadowSpace X hX hslab) X rfl

/-! ## 16. W16: H1's inside form under the hull and shadow rules (new) -/

/-- **W16, hull rule.** With finitely many expressions at each moment: H1 for the gap ("never
zero") ⇔ the interior residual is never zero ⇔ at every moment some expression departs. H1 stays a
hypothesis (T17); this is an equivalence of readings, not a claim that H1 holds.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem H1_iff_interior_hull {M : Type*} (P : Placement Ct Ex) (S : M → Set Ex)
    (hS : ∀ s, (S s).Finite) :
    ((∀ s, 0 < gapOf (convexHull ℝ) (placesOf P (S s))) ↔ ∀ s, 0 < irv (placesOf P (S s))) ∧
    ((∀ s, 0 < irv (placesOf P (S s))) ↔ ∀ s, ∃ e ∈ S s, 0 < (P.place e).departure) := by
  refine ⟨forall_congr' fun s => ?_, forall_congr' fun s => irv_pos_iff P (S s)⟩
  rw [gap_pos_iff_hull P (S s) (hS s), irv_pos_iff]

/-- **W16, shadow rule.**
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem H1_iff_interior_shadow {M : Type*} (P : Placement Ct Ex) (S : M → Set Ex)
    (hS : ∀ s, (S s).Finite) :
    ((∀ s, 0 < gapOf shadowCl (placesOf P (S s))) ↔ ∀ s, 0 < irv (placesOf P (S s))) ∧
    ((∀ s, 0 < irv (placesOf P (S s))) ↔ ∀ s, ∃ e ∈ S s, 0 < (P.place e).departure) := by
  refine ⟨forall_congr' fun s => ?_, forall_congr' fun s => irv_pos_iff P (S s)⟩
  rw [gap_pos_iff_shadow P (S s) (hS s), irv_pos_iff]

/-! ## 17. W17: outside the hull and shadow class (F1 section 11, F1Attack, verbatim) -/

/-- One place strictly beyond the surface carves positive volume under every drawing rule. -/
theorem carved_pos (C : Set Point) (p : Point) (hpC : p ∈ C) (hp1 : p.2 ≤ 1)
    (hout : 1 - p.2 < ‖p.1‖) : 0 < volume (cone \ dualIn C) :=
  lt_of_lt_of_le ((carvedCore_isOpen p).measure_pos volume (carvedCore_nonempty p hp1 hout))
    (measure_mono (carvedCore_subset C p hpC))

/-- The drawn interior residual is zero exactly at rest, for every state space. -/
theorem irv_zero_iff (S : StateSpace) :
    volume (cone \ dualIn S.carrier) = 0 ↔ S.carrier = cone := by
  constructor
  · intro h0
    by_contra hne
    have hex : ∃ p ∈ S.carrier, p ∉ cone := by
      by_contra hall
      push_neg at hall
      exact hne (Set.Subset.antisymm hall S.cone_subset)
    obtain ⟨p, hpS, hpc⟩ := hex
    have hs := S.slab p hpS
    have hout : 1 - p.2 < ‖p.1‖ := (beyond_iff p hs).mp hpc
    have := carved_pos S.carrier p hpS hs.2 hout
    rw [h0] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, dualIn_cone, Set.diff_self, measure_empty]

theorem irv_pos_of_gap_pos (S : StateSpace) (h : 0 < S.residualVolume) :
    0 < volume (cone \ dualIn S.carrier) := by
  rw [pos_iff_ne_zero, Ne, irv_zero_iff]
  intro hc
  have h0 : S.residualVolume = 0 := by
    unfold StateSpace.residualVolume
    rw [hc, volume_cone, ENNReal.toReal_ofReal (by positivity)]
    ring
  linarith

/-- **W17 (any admissible drawing).** H1 ⇒ the drawn interior is never the whole cone.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem H1_interior_of_H1 {M : Type*} (S : M → StateSpace)
    (hH1 : ∀ s, 0 < (S s).residualVolume) :
    ∀ s, 0 < volume (cone \ dualIn (S s).carrier) :=
  fun s => irv_pos_of_gap_pos (S s) (hH1 s)

/-- An expression exactly on the surface (height 0, distance 1 from the axis). -/
def q1 : Point := (e0, 0)

theorem q1_surface : exprInterior ({q1} : Set Point) = cone := by
  apply le_antisymm (fun q hq => hq.1)
  intro q hq
  refine ⟨hq, fun p hp => ?_⟩
  rw [Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨_, h1, hx⟩ := hq
  change 0 ≤ inner ℝ q.1 e0 + (1 - q.2) * (1 - 0)
  have := neg_abs_le (inner ℝ q.1 e0)
  have h2 := abs_real_inner_le_norm q.1 e0
  rw [norm_e0, mul_one] at h2
  linarith

/-- Will's cylinder as an admissible drawn state space (used only as a drawing). [Note 2026-11-11 (agent-written, review of TC-037 #135):
[the owner's words; kept in the source repository] is the cylinder of W-088 (superseded by W-092).] -/
def SCyl : StateSpace where
  carrier := cylinder
  measurable := cylinder_isClosed.measurableSet
  cone_subset := cone_subset_cylinder
  slab := fun _ hq => ⟨hq.1, hq.2.1⟩
  finite := by rw [volume_cylinder]; exact ENNReal.ofReal_ne_top

theorem cyl_gap : SCyl.residualVolume = 2 * π / 3 := by
  unfold StateSpace.residualVolume
  show (volume cylinder).toReal - π / 3 = 2 * π / 3
  rw [volume_cylinder, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem cyl_gap_pos : 0 < SCyl.residualVolume := by
  rw [cyl_gap]; positivity

lemma q1_mem_cyl : q1 ∈ cylinder := by
  refine ⟨le_refl _, zero_le_one, ?_⟩
  show ‖e0‖ ≤ 1
  rw [norm_e0]

/-- **W17, the limit.** H1 does not imply the expressions-only reading under every drawing.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem H1_not_imp_exprReading :
    ∃ (S : StateSpace) (P : Set Point), cone ∪ P ⊆ S.carrier ∧ 0 < S.residualVolume ∧
      volume (cone \ exprInterior P) = 0 := by
  refine ⟨SCyl, {q1}, ?_, cyl_gap_pos, ?_⟩
  · rintro x (hx | hx)
    · exact cone_subset_cylinder hx
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact q1_mem_cyl
  · rw [q1_surface, Set.diff_self, measure_empty]

theorem dualIn_cylinder_axis : dualIn cylinder ⊆ {q : Point | q.1 = 0} := by
  intro q hq
  by_contra h0
  have hn : 0 < ‖q.1‖ := norm_pos_iff.mpr h0
  have hp : (((-(1 / ‖q.1‖)) • q.1, (1 : ℝ)) : Point) ∈ cylinder := by
    refine ⟨zero_le_one, le_refl _, ?_⟩
    show ‖(-(1 / ‖q.1‖)) • q.1‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hn), one_div,
      inv_mul_cancel₀ hn.ne']
  have h := hq.2.2 _ hp
  change 0 ≤ inner ℝ q.1 ((-(1 / ‖q.1‖)) • q.1) + (1 - q.2) * (1 - 1) at h
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have key : -(1 / ‖q.1‖) * ‖q.1‖ ^ 2 = -‖q.1‖ := by
    field_simp
  rw [key] at h
  linarith

lemma axis_null : volume {q : Point | q.1 = 0} = 0 := by
  have : {q : Point | q.1 = 0} = ({0} : Set Plane) ×ˢ (Set.univ : Set ℝ) := by
    ext q; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

theorem cyl_irv_full : volume (cone \ dualIn SCyl.carrier) = volume cone := by
  apply le_antisymm (measure_mono Set.diff_subset)
  calc volume cone ≤ volume ((cone \ dualIn cylinder) ∪ {q : Point | q.1 = 0}) := by
        apply measure_mono
        intro q hq
        by_cases h : q ∈ dualIn cylinder
        · exact Or.inr (dualIn_cylinder_axis h)
        · exact Or.inl ⟨hq, h⟩
    _ ≤ volume (cone \ dualIn cylinder) + volume {q : Point | q.1 = 0} := measure_union_le _ _
    _ = volume (cone \ dualIn SCyl.carrier) := by rw [axis_null, add_zero]; rfl

/-- **W17, the limit (drawn reading).** Under the cylinder drawing the drawn share is 1 although
no expression departs. No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem cyl_iota_one : iota SCyl.carrier = 1 := by
  unfold iota IRV
  rw [cyl_irv_full, volume_cone, ENNReal.toReal_ofReal (by positivity)]
  have : (0 : ℝ) < π / 3 := by positivity
  field_simp

/-! ## 18. Satisfiability models (non-vacuity) -/

/-- Model place A: height 0, global direction, distance 2 from the axis (departure 1). -/
def plA : Place := ⟨0, globalDir, 2, ⟨le_refl 0, zero_le_one⟩, by norm_num⟩

lemma plA_outside : plA.Outside := by
  refine ⟨?_, ?_⟩
  · show coneRadius 0 ≤ 2
    unfold coneRadius; norm_num
  · rintro ⟨h1, _⟩
    norm_num [plA] at h1

lemma plA_dep : plA.departure = 1 := by norm_num [Place.departure, coneRadius, plA]

/-- One content, one expression, placed at `plA`. A13 holds by construction; the older
fixed-ray assumption holds too (`MA_olderEncodingFixedRay`), trivially, with one expression. -/
def MA : Placement Unit Unit where
  expresses := id
  place := fun _ => plA
  outside := fun _ => plA_outside

/-- Model place B: height 0, distance 1 from the axis: exactly on the surface (departure 0). -/
def plB : Place := ⟨0, globalDir, 1, ⟨le_refl 0, zero_le_one⟩, zero_le_one⟩

lemma plB_outside : plB.Outside := by
  refine ⟨?_, ?_⟩
  · show coneRadius 0 ≤ 1
    unfold coneRadius; norm_num
  · rintro ⟨h1, _⟩
    norm_num [plB] at h1

lemma plB_dep : plB.departure = 0 := by norm_num [Place.departure, coneRadius, plB]

def MB : Placement Unit Unit where
  expresses := id
  place := fun _ => plB
  outside := fun _ => plB_outside

/-- TC-030 (tracker #107): the one-expression models satisfy the older-encoding assumption, so the
fixed-ray results above apply to them as before. -/
theorem MA_olderEncodingFixedRay : MA.OlderEncodingFixedRay :=
  ⟨fun _ => ((0 : ℝ), globalDir), fun _ => ⟨rfl, rfl⟩⟩

theorem MB_olderEncodingFixedRay : MB.OlderEncodingFixedRay :=
  ⟨fun _ => ((0 : ℝ), globalDir), fun _ => ⟨rfl, rfl⟩⟩

theorem modelA_ceased : Ceased MA Set.univ ∅ () :=
  ⟨⟨(), Set.mem_univ _, rfl⟩, by rintro ⟨e, he, -⟩; simp at he⟩

theorem modelA_shrink : ShrinkEvent MA Set.univ ∅ := Or.inl ⟨(), modelA_ceased⟩

theorem modelA_no_growth : ¬ GrowthEvent MA Set.univ ∅ := by
  rintro (⟨c, -, ⟨e, he, -⟩⟩ | ⟨c, ⟨-, ⟨e, he, -⟩⟩, -⟩) <;> simp at he

theorem modelA_irv_stop : irv (placesOf MA ∅) = 0 := by
  rw [irv_eq_zero_iff]; intro e he; simp at he

theorem modelA_irv_start : 0 < irv (placesOf MA Set.univ) :=
  (irv_pos_iff MA _).2 ⟨(), Set.mem_univ _, by
    show (0 : ℝ) < plA.departure
    rw [plA_dep]; norm_num⟩

theorem modelA_gap_stop_hull : gapOf (convexHull ℝ) (placesOf MA ∅) = 0 := by
  rw [gap_eq_zero_iff_hull MA ∅ Set.finite_empty]; intro e he; simp at he

theorem modelA_gap_start_hull : 0 < gapOf (convexHull ℝ) (placesOf MA Set.univ) :=
  (gap_pos_iff_hull MA _ Set.finite_univ).2 ⟨(), Set.mem_univ _, by
    show (0 : ℝ) < plA.departure
    rw [plA_dep]; norm_num⟩

theorem modelA_gap_stop_shadow : gapOf shadowCl (placesOf MA ∅) = 0 := by
  rw [gap_eq_zero_iff_shadow MA ∅ Set.finite_empty]; intro e he; simp at he

theorem modelA_gap_start_shadow : 0 < gapOf shadowCl (placesOf MA Set.univ) :=
  (gap_pos_iff_shadow MA _ Set.finite_univ).2 ⟨(), Set.mem_univ _, by
    show (0 : ℝ) < plA.departure
    rw [plA_dep]; norm_num⟩

/-- **Model 1 (C06's missing non-vacuity model, and both residuals).** One departing expression
ceases: a pure shrink window. Under the hull and the shadow rules the gap strictly shrinks, and the
interior residual strictly falls, with no drawing rule. -/
theorem model_strict_shrink :
    ShrinkEvent MA Set.univ ∅ ∧ ¬ GrowthEvent MA Set.univ ∅ ∧
    irv (placesOf MA ∅) < irv (placesOf MA Set.univ) ∧
    gapOf (convexHull ℝ) (placesOf MA ∅) < gapOf (convexHull ℝ) (placesOf MA Set.univ) ∧
    gapOf shadowCl (placesOf MA ∅) < gapOf shadowCl (placesOf MA Set.univ) := by
  refine ⟨modelA_shrink, modelA_no_growth, ?_, ?_, ?_⟩
  · rw [modelA_irv_stop]; exact modelA_irv_start
  · rw [modelA_gap_stop_hull]; exact modelA_gap_start_hull
  · rw [modelA_gap_stop_shadow]; exact modelA_gap_start_shadow

/-- **Model 2.** The same expression appears: a pure growth window; both residuals strictly rise. -/
theorem model_strict_growth :
    GrowthEvent MA ∅ Set.univ ∧ ¬ ShrinkEvent MA ∅ Set.univ ∧
    irv (placesOf MA ∅) < irv (placesOf MA Set.univ) ∧
    gapOf (convexHull ℝ) (placesOf MA ∅) < gapOf (convexHull ℝ) (placesOf MA Set.univ) := by
  refine ⟨(growth_iff_shrink_swap MA ∅ Set.univ).2 modelA_shrink, ?_, ?_, ?_⟩
  · intro h
    exact modelA_no_growth ((growth_iff_shrink_swap MA Set.univ ∅).2 h)
  · rw [modelA_irv_stop]; exact modelA_irv_start
  · rw [modelA_gap_stop_hull]; exact modelA_gap_start_hull

/-- **Model 2b (W15 non-vacuous).** For model place A under the hull rule, the total gap is the
sum of two strictly positive residuals.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem model_totalGap_hull :
    (volume (symmDiff (drawn (convexHull ℝ) (placesOf MA Set.univ))
      (exprInterior (placesOf MA Set.univ)))).toReal =
      gapOf (convexHull ℝ) (placesOf MA Set.univ) + irv (placesOf MA Set.univ) ∧
    0 < gapOf (convexHull ℝ) (placesOf MA Set.univ) ∧ 0 < irv (placesOf MA Set.univ) :=
  ⟨totalGap_hull_finite _ (placesOf_finite MA Set.finite_univ) (slab_placesOf MA _),
    modelA_gap_start_hull, modelA_irv_start⟩

/-- **Model 3 (W6, W14 at the surface).** One expression exactly on the surface: the interior
residual is zero and, under the hull and shadow rules, so is the gap.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem model_surface :
    irv (placesOf MB Set.univ) = 0 ∧ gapOf (convexHull ℝ) (placesOf MB Set.univ) = 0 ∧
      gapOf shadowCl (placesOf MB Set.univ) = 0 := by
  have h : ∀ e ∈ (Set.univ : Set Unit), (MB.place e).departure = 0 := fun _ _ => plB_dep
  exact ⟨(irv_eq_zero_iff MB _).2 h, (gap_eq_zero_iff_hull MB _ Set.finite_univ).2 h,
    (gap_eq_zero_iff_shadow MB _ Set.finite_univ).2 h⟩

/-- **Model 4 (W16 non-vacuous).** The constant history at model place A satisfies all three
readings of H1 under the hull rule.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
theorem model_H1_hull :
    (∀ _s : ℕ, 0 < gapOf (convexHull ℝ) (placesOf MA Set.univ)) ∧
    (∀ _s : ℕ, 0 < irv (placesOf MA Set.univ)) :=
  ⟨fun _ => modelA_gap_start_hull, fun _ => modelA_irv_start⟩

end

end ObeliskV1.Interior
