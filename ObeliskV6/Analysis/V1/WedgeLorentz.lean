import ObeliskV6.Analysis.V1.Wedges

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/WedgeLorentz.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Wedges in the Lorentz form: apart, crossing, nested (fold-in 2026-11-10)

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* one statement, `lform_eq_neg_lpair` (the Lorentz form as `WeekFacts.lpair`
on `fromA`). *Do not rest on it:* the other 71, including `depthA`, `lform`, `sep`, `nform` and
every result on wedges, crossing, nesting and `Precedes`.

Measures along lines from A used here (`depthA`, `sep`, `halfWidth`) are kept as quantities only: no
meaning and no constraint is attached to them (Will, 2026-11-10, ledger
`dec-20261110-measures-from-a-kept-no-meaning`).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

fold-in 2026-11-10 (no tracker issue; lead session 346801cb). Owner: alpha-trion.

Tests, on Obelisk's own objects (`Point`, `halfWidth`, `WedgesApart`, `wedge`, `toPoint`,
`Place.departure`, `lpair`), the agent-written paper claims of
`research/handoffs/obelisk-lead-handoff-20261109/AUDIT-REPORT.md` §2.1, §4.2 and
`FOLD-IN-FINDINGS.md` §4.1 (G1, G2, G3), and of
`research/handoffs/cone-dynamics-20261109/proofs/UNIFIED-MODEL-20261109.md` §3.7 (Theorem C).

Notation. For a point `p = (v, h)`: depth below A `D = depthA p = 1 − h`, distance from the axis
`ρ = ‖v‖`, Lorentz form `lform p q = ⟪v_p, v_q⟫ − D_p D_q` (`lform_eq_neg_lpair`: it is minus
the library's `lpair` on `fromA`), separation `sep p = √(ρ² − D²)`, normalized form
`nform p q = lform p q / (sep p · sep q)`. `OutBelow p` means `0 ≤ D < ρ`: at or below A's height
and strictly outside the cone's section at that height. It excludes the surface, which the
library's `Place.Outside` allows: a place outside the cone is `OutBelow` exactly when its departure
is positive (`outBelow_toPoint_iff`). Surface cells are treated separately in §7 under `OnOut p`
(`0 ≤ D ≤ ρ`, `0 < ρ`), which every outside place satisfies (`onOut_toPoint`); nothing outside the
cone is left out of the picture.

Contents.
1. **T1** `nform_eq`: `nform = (cos Δ − cos α_p cos α_q)/(sin α_p sin α_q)`, `α = halfWidth`,
   `Δ = angle p.1 q.1`. Behind it, two exact identities `lform_add_sep`, `lform_sub_sep`:
   `L ± σ_pσ_q = ρ_pρ_q (cos Δ − cos(α_p ∓ α_q))`.
2. **T2 (G1)** `wedgesApart_iff_lform`, `wedgesApart_iff_nform`: for `OutBelow p`, `OutBelow q`,
   `WedgesApart p q ↔ L ≤ −σ_pσ_q ↔ nform ≤ −1`. The hypothesis `0 ≤ D` cannot be dropped:
   `wedgesApart_iff_fails_above_A` is a pair above A's height for which the right side holds and
   `WedgesApart` fails.
3. **T3** `trichotomy`, `nested_iff_angle`, `crossing_iff_angle`, and `wedge_subset_of_nested`
   (the angle condition for nesting gives inclusion of wedges; the converse is E2 in §9). These
   three are stated in the sign of `L` against `σ_pσ_q`; their meaning as relations between the
   sets `wedge p`, `wedge q` is §9.
4. **T4 (G2)** `sep_sq_eq_departure`, `tan_half_halfWidth`, and the `Place` forms
   `place_sep_sq`, `place_tan_half`.
5. **T5 (Theorem C(b) and its corollary)** with the causal order `Precedes p q :
   ‖v_q − v_p‖ ≤ D_q − D_p` (UNIFIED P-L: `q − p ∈ C_N`, round section): `theoremC_b`
   (the source's bound, verbatim, for the round cross-section), `precedes_nested` (a sharpening,
   derived from the source's own inequality), `precedes_angle_lt_pi_div_two`.
6. **T6 (Theorem C(a), round section only)** `precedes_not_opposite`.
7. **E1 (surface cells)** `OnOut`, `onOut_toPoint`, `outBelow_toPoint_iff`, `surface_facts`
   (on the surface `σ = 0`, `α = 0`, empty wedge), the un-normalized `wedgesApart_iff_lform'`,
   `nested_iff_angle'`, `crossing_iff_angle'` for `OnOut` pairs, `trichotomy'` (apart and nested
   can then hold together, only when `σ_pσ_q = 0` and `L = 0`), and `surface_left`,
   `surface_right` (a surface cell never crosses; apart iff its direction is at least the other's
   half-width away, nested iff at most, both iff exactly on the edge).
8. A planar lemma `exists_unit_rot`, `exists_dir`: a unit direction at a chosen angle.
9. **E2, E3 (the sets)** For strictly outside cells: `wedge_subset_iff` (`wedge p ⊆ wedge q ↔
   Δ ≤ α_q − α_p`), `wedge_inter_nonempty_iff` (the wedges meet iff not `WedgesApart`),
   `apart_iff_disjoint`, `nested_iff_subset`, `crossing_iff_sets` (crossing iff the wedges meet
   and neither contains the other). Strictness is needed: a surface cell's wedge is empty, so it is
   disjoint from and contained in every wedge while its angle class is apart or nested (§7).
10. **E4** `precedes_iff_reach`: `Precedes p q ↔ Reach q p`. This restates the library's `Reach`
   inequality (Interior.lean), which `Precedes` was defined to match; it shows that two definitions
   are the same relation and adopts no reading of that relation.

**Status.** Research consequences with proof status only. ADDED encoding choices: `depthA`,
`lform`, `sep`, `nform`, `OutBelow`, `OnOut`, `Apart`, `Crossing`, `Nested`, `Precedes`. The Lorentz form
and the causal order transcribe the agent-written light-cone reading (UNIFIED premise P-L), which
Obelisk has not adopted; a passing build adopts none of them and does not adopt that reading. The
results are statements about the existing `halfWidth`/`WedgesApart`, which are themselves
application-verification encodings of the package's grouping (see `Wedges.lean`). Only the round
cross-section is modelled; Theorem C(a) [the owner's words; kept in the source repository] is not. `Precedes` is the same
relation as the library's `Reach` (E4); that identity of definitions adopts no reading of it.
Nothing in this module concerns the coded candidate law (its links use window overlap, not
`Precedes`).
-/

namespace ObeliskV1.WedgeLorentz

open Real ObeliskV1 ObeliskV1.Interior InnerProductGeometry

noncomputable section

/-! ## 0. Notation and basic facts -/

/-- ADDED: depth below A, `D = 1 − h`. -/
def depthA (p : Point) : ℝ := 1 - p.2

/-- ADDED: the Lorentz form `⟪v_p, v_q⟫ − D_p D_q` (signature `(+,+,−)`, A at the origin). -/
def lform (p q : Point) : ℝ := inner ℝ p.1 q.1 - depthA p * depthA q

/-- ADDED: the separation `σ = √(ρ² − D²)`. -/
def sep (p : Point) : ℝ := Real.sqrt (‖p.1‖ ^ 2 - depthA p ^ 2)

/-- ADDED: the normalized form `L(p,q)/(σ_p σ_q)`. -/
def nform (p q : Point) : ℝ := lform p q / (sep p * sep q)

/-- ADDED: at or below A's height and strictly outside the cone's section there: `0 ≤ D < ρ`. -/
def OutBelow (p : Point) : Prop := 0 ≤ depthA p ∧ depthA p < ‖p.1‖

/-- The form is minus the library's `lpair` (WeekFacts §5) read on `fromA`. -/
theorem lform_eq_neg_lpair (p q : Point) : lform p q = -lpair (fromA p) (fromA q) := by
  simp only [lform, lpair, fromA, depthA]; ring

theorem lform_comm (p q : Point) : lform p q = lform q p := by
  unfold lform; rw [real_inner_comm]; ring

section basic

variable {p q : Point}

lemma OutBelow.rad_pos (h : OutBelow p) : 0 < ‖p.1‖ := lt_of_le_of_lt h.1 h.2

lemma sep_sq_of_le (h0 : 0 ≤ depthA p) (h : depthA p ≤ ‖p.1‖) :
    sep p ^ 2 = ‖p.1‖ ^ 2 - depthA p ^ 2 :=
  Real.sq_sqrt (by nlinarith)

lemma OutBelow.sep_sq (h : OutBelow p) : sep p ^ 2 = ‖p.1‖ ^ 2 - depthA p ^ 2 :=
  sep_sq_of_le h.1 h.2.le

lemma OutBelow.sep_pos (h : OutBelow p) : 0 < sep p :=
  Real.sqrt_pos.2 (by nlinarith [h.1, h.2])

lemma OutBelow.halfWidth_eq (h : OutBelow p) : halfWidth p = arccos (depthA p / ‖p.1‖) := by
  have hn : ¬ ‖p.1‖ ≤ 1 - p.2 := not_le.2 h.2
  simp only [halfWidth, hn, ↓reduceIte]; rfl

lemma OutBelow.ratio_mem (h : OutBelow p) : 0 ≤ depthA p / ‖p.1‖ ∧ depthA p / ‖p.1‖ < 1 :=
  ⟨div_nonneg h.1 h.rad_pos.le, (div_lt_one h.rad_pos).2 h.2⟩

/-- `α ∈ (0, π/2]`. -/
lemma OutBelow.halfWidth_mem (h : OutBelow p) : 0 < halfWidth p ∧ halfWidth p ≤ π / 2 := by
  rw [h.halfWidth_eq]
  exact ⟨Real.arccos_pos.2 h.ratio_mem.2, Real.arccos_le_pi_div_two.2 h.ratio_mem.1⟩

/-- `ρ cos α = D`. -/
lemma OutBelow.rad_mul_cos (h : OutBelow p) : ‖p.1‖ * cos (halfWidth p) = depthA p := by
  rw [h.halfWidth_eq, Real.cos_arccos (by linarith [h.ratio_mem.1]) h.ratio_mem.2.le]
  field_simp [h.rad_pos.ne']

/-- `ρ sin α = σ`. -/
lemma OutBelow.rad_mul_sin (h : OutBelow p) : ‖p.1‖ * sin (halfWidth p) = sep p := by
  have hs0 : 0 ≤ sin (halfWidth p) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h.halfWidth_mem.1.le
      (by linarith [h.halfWidth_mem.2, Real.pi_pos])
  have hnn : 0 ≤ ‖p.1‖ * sin (halfWidth p) := mul_nonneg h.rad_pos.le hs0
  rw [sep, ← Real.sqrt_sq hnn]
  congr 1
  have py := sin_sq_add_cos_sq (halfWidth p)
  have hc := h.rad_mul_cos
  linear_combination ‖p.1‖ ^ 2 * py - (‖p.1‖ * cos (halfWidth p) + depthA p) * hc

lemma inner_eq_cos (p q : Point) :
    inner ℝ p.1 q.1 = ‖p.1‖ * ‖q.1‖ * cos (angle p.1 q.1) := by
  rw [← cos_angle_mul_norm_mul_norm]; ring

lemma angle_mem (p q : Point) : 0 ≤ angle p.1 q.1 ∧ angle p.1 q.1 ≤ π :=
  ⟨angle_nonneg _ _, angle_le_pi _ _⟩

end basic

/-! ## 1. T1: the normalized form in angles -/

section T1

variable {p q : Point}

/-- `L + σ_pσ_q = ρ_pρ_q (cos Δ − cos(α_p + α_q))`. -/
theorem lform_add_sep (hp : OutBelow p) (hq : OutBelow q) :
    lform p q + sep p * sep q =
      ‖p.1‖ * ‖q.1‖ * (cos (angle p.1 q.1) - cos (halfWidth p + halfWidth q)) := by
  rw [cos_add, lform, inner_eq_cos, ← hp.rad_mul_cos, ← hq.rad_mul_cos, ← hp.rad_mul_sin,
    ← hq.rad_mul_sin]
  ring

/-- `L − σ_pσ_q = ρ_pρ_q (cos Δ − cos(α_p − α_q))`. -/
theorem lform_sub_sep (hp : OutBelow p) (hq : OutBelow q) :
    lform p q - sep p * sep q =
      ‖p.1‖ * ‖q.1‖ * (cos (angle p.1 q.1) - cos (halfWidth p - halfWidth q)) := by
  rw [cos_sub, lform, inner_eq_cos, ← hp.rad_mul_cos, ← hq.rad_mul_cos, ← hp.rad_mul_sin,
    ← hq.rad_mul_sin]
  ring

/-- **T1.** `σ² > 0` and `L/(σ_pσ_q) = (cos Δ − cos α_p cos α_q)/(sin α_p sin α_q)`. -/
theorem nform_eq (hp : OutBelow p) (hq : OutBelow q) :
    0 < sep p ^ 2 ∧ 0 < sep q ^ 2 ∧
    nform p q = (cos (angle p.1 q.1) - cos (halfWidth p) * cos (halfWidth q)) /
      (sin (halfWidth p) * sin (halfWidth q)) := by
  refine ⟨pow_pos hp.sep_pos 2, pow_pos hq.sep_pos 2, ?_⟩
  have hL : lform p q = ‖p.1‖ * ‖q.1‖ *
      (cos (angle p.1 q.1) - cos (halfWidth p) * cos (halfWidth q)) := by
    rw [lform, inner_eq_cos, ← hp.rad_mul_cos, ← hq.rad_mul_cos]; ring
  have hS : sep p * sep q = ‖p.1‖ * ‖q.1‖ * (sin (halfWidth p) * sin (halfWidth q)) := by
    rw [← hp.rad_mul_sin, ← hq.rad_mul_sin]; ring
  rw [nform, hL, hS, mul_div_mul_left _ _ (mul_pos hp.rad_pos hq.rad_pos).ne']

end T1

/-! ## 2. T2 (G1): `WedgesApart` is `L ≤ −σ_pσ_q` -/

section T2

variable {p q : Point}

/-- For `x, y ∈ [0, π]`: `cos x ≤ cos y ↔ y ≤ x`. -/
lemma cos_le_cos_iff {x y : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) (hy0 : 0 ≤ y) (hyπ : y ≤ π) :
    cos x ≤ cos y ↔ y ≤ x :=
  Real.strictAntiOn_cos.le_iff_ge ⟨hx0, hxπ⟩ ⟨hy0, hyπ⟩

/-- **T2 (G1).** Both points at or below A's height and strictly outside the cone:
`WedgesApart p q ↔ L(p,q) ≤ −σ_pσ_q`. -/
theorem wedgesApart_iff_lform (hp : OutBelow p) (hq : OutBelow q) :
    WedgesApart p q ↔ lform p q ≤ -(sep p * sep q) := by
  have hρ := mul_pos hp.rad_pos hq.rad_pos
  have e := lform_add_sep hp hq
  have ha := hp.halfWidth_mem; have hb := hq.halfWidth_mem
  have hΔ := angle_mem p q
  unfold WedgesApart
  rw [← cos_le_cos_iff hΔ.1 hΔ.2 (by linarith) (by linarith)]
  constructor
  · intro hc; nlinarith
  · intro hl
    by_contra hc; push Not at hc
    nlinarith

/-- **T2 (G1), normalized.** `WedgesApart p q ↔ nform p q ≤ −1`. -/
theorem wedgesApart_iff_nform (hp : OutBelow p) (hq : OutBelow q) :
    WedgesApart p q ↔ nform p q ≤ -1 := by
  rw [wedgesApart_iff_lform hp hq, nform, div_le_iff₀ (mul_pos hp.sep_pos hq.sep_pos)]
  constructor <;> intro h <;> linarith

/-- **The hypothesis `0 ≤ D` is needed in T2.** Two points above A's height (`h = 1.9`, so
`D = −0.9`), at distance 1 from the axis in opposite directions: strictly outside in the sense
`|D| < ρ`, with `L ≤ −σ_pσ_q`, yet their wedges are not apart (each half-width exceeds `π/2`). -/
theorem wedgesApart_iff_fails_above_A :
    ∃ p q : Point, |depthA p| < ‖p.1‖ ∧ |depthA q| < ‖q.1‖ ∧
      lform p q ≤ -(sep p * sep q) ∧ ¬ WedgesApart p q := by
  set v : Plane := EuclideanSpace.single 0 1 with hv
  have hvn : ‖v‖ = 1 := by simp [hv]
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hvn; norm_num at hvn
  refine ⟨(v, 1.9), (-v, 1.9), ?_, ?_, ?_, ?_⟩
  · simp only [depthA, hvn]; norm_num [abs_of_neg]
  · simp only [depthA, norm_neg, hvn]; norm_num [abs_of_neg]
  · have hs : sep (v, 1.9) = Real.sqrt 0.19 := by
      simp only [sep, depthA, hvn]; norm_num
    have hs' : sep (-v, 1.9) = Real.sqrt 0.19 := by
      simp only [sep, depthA, norm_neg, hvn]; norm_num
    rw [hs, hs', Real.mul_self_sqrt (by norm_num)]
    simp only [lform, depthA, inner_neg_right, real_inner_self_eq_norm_sq, hvn]
    norm_num
  · unfold WedgesApart
    have hang : angle (v, (1.9 : ℝ)).1 (-v, (1.9 : ℝ)).1 = π := angle_self_neg_of_nonzero hv0
    have hw : ∀ w : Plane, ‖w‖ = 1 → π / 2 < halfWidth (w, 1.9) := by
      intro w hw
      have hnot : ¬ ‖(w, (1.9 : ℝ)).1‖ ≤ 1 - (w, (1.9 : ℝ)).2 := by
        simp only [hw]; norm_num
      simp only [halfWidth, hnot, ↓reduceIte]
      simp only [hw]
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]
      have : Real.arcsin ((1 - 1.9) / 1) < 0 := Real.arcsin_lt_zero.2 (by norm_num)
      linarith
    have h1 := hw v hvn
    have h2 := hw (-v) (by rw [norm_neg, hvn])
    rw [hang]; linarith

end T2

/-! ## 3. T3: the trichotomy -/

section T3

variable {p q : Point}

/-- ADDED: apart, `L ≤ −σ_pσ_q`. -/
def Apart (p q : Point) : Prop := lform p q ≤ -(sep p * sep q)
/-- ADDED: crossing, `|L| < σ_pσ_q`. -/
def Crossing (p q : Point) : Prop := |lform p q| < sep p * sep q
/-- ADDED: nested, `L ≥ σ_pσ_q`. -/
def Nested (p q : Point) : Prop := sep p * sep q ≤ lform p q

/-- **T3, exhaustive and exclusive.** For strictly outside points (`σ_pσ_q > 0`) exactly one of
apart, crossing, nested holds. With a surface cell see `trichotomy'`. -/
theorem trichotomy (hp : OutBelow p) (hq : OutBelow q) :
    (Apart p q ∨ Crossing p q ∨ Nested p q) ∧ ¬ (Apart p q ∧ Crossing p q) ∧
      ¬ (Apart p q ∧ Nested p q) ∧ ¬ (Crossing p q ∧ Nested p q) := by
  have hs := mul_pos hp.sep_pos hq.sep_pos
  unfold Apart Crossing Nested
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : lform p q ≤ -(sep p * sep q)
    · exact Or.inl h1
    · by_cases h2 : sep p * sep q ≤ lform p q
      · exact Or.inr (Or.inr h2)
      · push Not at h1 h2; exact Or.inr (Or.inl (abs_lt.2 ⟨h1, h2⟩))
  · rintro ⟨h1, h2⟩; have := (abs_lt.1 h2).1; linarith
  · rintro ⟨h1, h2⟩; linarith
  · rintro ⟨h1, h2⟩; have := (abs_lt.1 h1).2; linarith

theorem apart_iff_angle (hp : OutBelow p) (hq : OutBelow q) :
    Apart p q ↔ halfWidth p + halfWidth q ≤ angle p.1 q.1 :=
  (wedgesApart_iff_lform hp hq).symm

/-- `|α_p − α_q| < π/2`. -/
lemma abs_sub_halfWidth_lt (hp : OutBelow p) (hq : OutBelow q) :
    |halfWidth p - halfWidth q| < π / 2 := by
  have ha := hp.halfWidth_mem; have hb := hq.halfWidth_mem
  rw [abs_lt]; constructor <;> linarith

/-- **T3, nested in angles.** `L ≥ σ_pσ_q ↔ Δ ≤ |α_p − α_q|`. -/
theorem nested_iff_angle (hp : OutBelow p) (hq : OutBelow q) :
    Nested p q ↔ angle p.1 q.1 ≤ |halfWidth p - halfWidth q| := by
  have hρ := mul_pos hp.rad_pos hq.rad_pos
  have e := lform_sub_sep hp hq
  rw [← Real.cos_abs (halfWidth p - halfWidth q)] at e
  have hΔ := angle_mem p q
  have h0 := abs_nonneg (halfWidth p - halfWidth q)
  have h1 := abs_sub_halfWidth_lt hp hq
  unfold Nested
  rw [← cos_le_cos_iff h0 (by linarith [Real.pi_pos]) hΔ.1 hΔ.2]
  constructor
  · intro hl
    by_contra hc; push Not at hc
    nlinarith
  · intro hc; nlinarith

/-- **T3, crossing in angles.** `|L| < σ_pσ_q ↔ |α_p − α_q| < Δ < α_p + α_q`. -/
theorem crossing_iff_angle (hp : OutBelow p) (hq : OutBelow q) :
    Crossing p q ↔ |halfWidth p - halfWidth q| < angle p.1 q.1 ∧
      angle p.1 q.1 < halfWidth p + halfWidth q := by
  have ha := apart_iff_angle hp hq
  have hn := nested_iff_angle hp hq
  unfold Apart at ha; unfold Nested at hn
  unfold Crossing
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc; have := hn.2 hc; linarith
    · by_contra hc; push Not at hc; have := ha.2 hc; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc; have := ha.1 hc; linarith
    · by_contra hc; push Not at hc; have := hn.1 hc; linarith

/-- Nested means one wedge inside the other: if `Δ ≤ α_q − α_p` then `wedge p ⊆ wedge q`. -/
theorem wedge_subset_of_nested (hp : p.2 ≤ 1) (hq : q.2 ≤ 1)
    (h : angle p.1 q.1 ≤ halfWidth q - halfWidth p) : wedge p ⊆ wedge q := by
  intro y hy
  obtain ⟨hy0, hyp⟩ := (mem_wedge_iff_angle hp).1 hy
  refine (mem_wedge_iff_angle hq).2 ⟨hy0, ?_⟩
  have := angle_le_angle_add_angle y.1 p.1 q.1
  linarith

end T3

/-! ## 4. T4 (G2): departure, separation and the half-angle -/

section T4

variable {p : Point}

/-- **T4.** `σ² = d (d + 2D)` with `d = ρ − D`, for `0 ≤ D ≤ ρ`. -/
theorem sep_sq_eq_departure (h0 : 0 ≤ depthA p) (h : depthA p ≤ ‖p.1‖) :
    sep p ^ 2 = (‖p.1‖ - depthA p) * ((‖p.1‖ - depthA p) + 2 * depthA p) := by
  rw [sep_sq_of_le h0 h]; ring

/-- **T4.** `tan(α/2) = d/σ` with `d = ρ − D`, for `0 ≤ D ≤ ρ` (on the surface both sides are 0). -/
theorem tan_half_halfWidth (h0 : 0 ≤ depthA p) (h : depthA p ≤ ‖p.1‖) :
    tan (halfWidth p / 2) = (‖p.1‖ - depthA p) / sep p := by
  rcases h.lt_or_eq with hlt | heq
  · have hp : OutBelow p := ⟨h0, hlt⟩
    have hm := hp.halfWidth_mem
    set t := halfWidth p / 2 with ht
    have h2t : halfWidth p = 2 * t := by rw [ht]; ring
    have hct : 0 < cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hs := hp.rad_mul_sin
    have hc := hp.rad_mul_cos
    rw [h2t, sin_two_mul] at hs
    rw [h2t, cos_two_mul] at hc
    have py := sin_sq_add_cos_sq t
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hct.ne' hp.sep_pos.ne']
    linear_combination (-(sin t)) * hs + (-(cos t)) * hc + 2 * ‖p.1‖ * cos t * py
  · have hw : halfWidth p = 0 := by
      have hle' : ‖p.1‖ ≤ 1 - p.2 := le_of_eq heq.symm
      simp only [halfWidth, hle', ↓reduceIte]
    rw [hw, heq]; simp

/-- **T4 for a place.** For a place outside the cone, with `d = departure` and `D = 1 − height`:
`σ² = d (d + 2D)`. -/
theorem place_sep_sq (p : Place) (hp : p.Outside) :
    sep (toPoint p) ^ 2 = p.departure * (p.departure + 2 * (1 - p.height)) := by
  have hn := toPoint_axisDist p
  have hD : depthA (toPoint p) = 1 - p.height := rfl
  have h0 : 0 ≤ depthA (toPoint p) := by rw [hD]; linarith [p.height_mem.2]
  have hle : depthA (toPoint p) ≤ ‖(toPoint p).1‖ := by
    rw [hD, hn]; exact hp.1
  rw [sep_sq_eq_departure h0 hle, hD, hn, Place.departure, coneRadius]

/-- **T4 for a place.** `tan(α/2) = d/σ`. -/
theorem place_tan_half (p : Place) (hp : p.Outside) :
    tan (halfWidth (toPoint p) / 2) = p.departure / sep (toPoint p) := by
  have hn := toPoint_axisDist p
  have hD : depthA (toPoint p) = 1 - p.height := rfl
  have h0 : 0 ≤ depthA (toPoint p) := by rw [hD]; linarith [p.height_mem.2]
  have hle : depthA (toPoint p) ≤ ‖(toPoint p).1‖ := by
    rw [hD, hn]; exact hp.1
  rw [tan_half_halfWidth h0 hle, hD, hn, Place.departure, coneRadius]

end T4

/-! ## 5. T5: Theorem C(b) and the nested corollary -/

section T5

variable {p q : Point}

/-- ADDED (UNIFIED premise P-L, round section, not adopted by Obelisk): `q` is downstream of `p`,
`p ≼ q`, when `q − p` is null or timelike and future-directed: `‖v_q − v_p‖ ≤ D_q − D_p`.
Future-directed means deeper below A, i.e. not higher in Obelisk's height. -/
def Precedes (p q : Point) : Prop := ‖q.1 - p.1‖ ≤ depthA q - depthA p

/-- `p ≼ q` gives `σ_p² + σ_q² ≤ 2 L(p,q)` (no outside hypothesis needed beyond the squares). -/
theorem precedes_two_lform (hpq : Precedes p q) :
    (‖p.1‖ ^ 2 - depthA p ^ 2) + (‖q.1‖ ^ 2 - depthA q ^ 2) ≤ 2 * lform p q := by
  have hn : ‖q.1 - p.1‖ ^ 2 ≤ (depthA q - depthA p) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hpq 2
  rw [norm_sub_sq_real, real_inner_comm] at hn
  unfold lform; nlinarith

/-- **Theorem C(b), as the source states it for the round cross-section** (other cross-sections are
not modelled). For `p ≼ q` with both strictly outside at or below A's height: `cos Δ ≥ [D_p D_q + (σ_p² + σ_q²)/2]/(ρ_p ρ_q) > 0`. -/
theorem theoremC_b (hp : OutBelow p) (hq : OutBelow q) (hpq : Precedes p q) :
    (depthA p * depthA q + (sep p ^ 2 + sep q ^ 2) / 2) / (‖p.1‖ * ‖q.1‖) ≤
        cos (angle p.1 q.1) ∧
      0 < (depthA p * depthA q + (sep p ^ 2 + sep q ^ 2) / 2) / (‖p.1‖ * ‖q.1‖) := by
  have hρ := mul_pos hp.rad_pos hq.rad_pos
  have h2 := precedes_two_lform hpq
  rw [← hp.sep_sq, ← hq.sep_sq] at h2
  have hL : lform p q = ‖p.1‖ * ‖q.1‖ * cos (angle p.1 q.1) - depthA p * depthA q := by
    rw [lform, inner_eq_cos]
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hρ]; nlinarith
  · apply div_pos _ hρ
    have := mul_nonneg hp.1 hq.1
    nlinarith [pow_pos hp.sep_pos 2, pow_pos hq.sep_pos 2]

/-- **Corollary (AUDIT §4.2, "Theorem C sharpened").** `p ≼ q`, both strictly outside at or below
A's height, makes the pair nested: `L ≥ σ_pσ_q`, i.e. `Δ ≤ |α_p − α_q|`; by `nested_iff_subset`,
one wedge then contains the other. Stronger than the source's "less than 90°", and derived from the
source's own inequality. -/
theorem precedes_nested (hp : OutBelow p) (hq : OutBelow q) (hpq : Precedes p q) :
    Nested p q ∧ angle p.1 q.1 ≤ |halfWidth p - halfWidth q| := by
  have h2 := precedes_two_lform hpq
  rw [← hp.sep_sq, ← hq.sep_sq] at h2
  have hN : Nested p q := by
    unfold Nested; nlinarith [sq_nonneg (sep p - sep q)]
  exact ⟨hN, (nested_iff_angle hp hq).1 hN⟩

/-- In particular the two directions are less than a quarter turn apart. -/
theorem precedes_angle_lt_pi_div_two (hp : OutBelow p) (hq : OutBelow q) (hpq : Precedes p q) :
    angle p.1 q.1 < π / 2 :=
  lt_of_le_of_lt (precedes_nested hp hq hpq).2 (abs_sub_halfWidth_lt hp hq)

/-! ## 6. T6: Theorem C(a), round section only -/

/-- **Theorem C(a), round section.** Points strictly outside at or below A's height in opposite
directions (`Δ = π`) are never causally related, in either order. -/
theorem precedes_not_opposite (hp : OutBelow p) (hq : OutBelow q)
    (hopp : angle p.1 q.1 = π) : ¬ Precedes p q ∧ ¬ Precedes q p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := precedes_angle_lt_pi_div_two hp hq h; linarith [Real.pi_pos]
  · have := precedes_angle_lt_pi_div_two hq hp h
    rw [angle_comm] at this; linarith [Real.pi_pos]

end T5

/-! ## 7. E1: cells on the cone's surface (`D = ρ`, half-width 0, separation 0) -/

section E1

variable {p q : Point}

/-- ADDED: at or below A's height, on or outside the cone's section there, and not A itself:
`0 ≤ D ≤ ρ`, `0 < ρ`. Every `Place` outside the cone satisfies it (`onOut_toPoint`). -/
def OnOut (p : Point) : Prop := 0 ≤ depthA p ∧ depthA p ≤ ‖p.1‖ ∧ 0 < ‖p.1‖

lemma OutBelow.onOut (h : OutBelow p) : OnOut p := ⟨h.1, h.2.le, h.rad_pos⟩

/-- Every place outside the cone (`Place.Outside`, which allows the surface) is `OnOut`. -/
theorem onOut_toPoint (p : Place) (hp : p.Outside) : OnOut (toPoint p) := by
  have hn := toPoint_axisDist p
  have hD : depthA (toPoint p) = 1 - p.height := rfl
  refine ⟨by rw [hD]; linarith [p.height_mem.2], by rw [hD, hn]; exact hp.1, ?_⟩
  rw [hn]; exact axisDist_pos_of_outside p hp

/-- A place outside the cone is strictly outside (`OutBelow`) exactly when its departure is
positive; with departure 0 it is on the surface. -/
theorem outBelow_toPoint_iff (p : Place) : OutBelow (toPoint p) ↔ 0 ≤ 1 - p.height ∧
    0 < p.departure := by
  have hn := toPoint_axisDist p
  have hD : depthA (toPoint p) = 1 - p.height := rfl
  unfold OutBelow; rw [hD, hn, Place.departure, coneRadius]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- On the surface (`D = ρ`): separation 0, half-width 0, empty wedge. -/
theorem surface_facts (h : depthA p = ‖p.1‖) :
    sep p = 0 ∧ halfWidth p = 0 ∧ wedge p = ∅ := by
  have hle : ‖p.1‖ ≤ 1 - p.2 := le_of_eq h.symm
  refine ⟨?_, ?_, wedge_eq_empty_of_le hle⟩
  · rw [sep, h]; simp
  · simp only [halfWidth, hle, ↓reduceIte]

/-- For `OnOut`, `sep p = 0` exactly on the surface. -/
theorem OnOut.sep_eq_zero_iff (h : OnOut p) : sep p = 0 ↔ depthA p = ‖p.1‖ := by
  refine ⟨fun hs => ?_, fun hs => (surface_facts hs).1⟩
  have h2 := sep_sq_of_le h.1 h.2.1
  rw [hs] at h2
  nlinarith [h.1, h.2.1]

lemma OnOut.halfWidth_mem (h : OnOut p) : 0 ≤ halfWidth p ∧ halfWidth p ≤ π / 2 := by
  rcases h.2.1.lt_or_eq with hlt | heq
  · exact ⟨(OutBelow.halfWidth_mem ⟨h.1, hlt⟩).1.le, (OutBelow.halfWidth_mem ⟨h.1, hlt⟩).2⟩
  · rw [(surface_facts heq).2.1]; exact ⟨le_refl _, by linarith [Real.pi_pos]⟩

lemma OnOut.rad_mul_cos (h : OnOut p) : ‖p.1‖ * cos (halfWidth p) = depthA p := by
  rcases h.2.1.lt_or_eq with hlt | heq
  · exact OutBelow.rad_mul_cos ⟨h.1, hlt⟩
  · rw [(surface_facts heq).2.1, cos_zero, mul_one, heq]

lemma OnOut.rad_mul_sin (h : OnOut p) : ‖p.1‖ * sin (halfWidth p) = sep p := by
  rcases h.2.1.lt_or_eq with hlt | heq
  · exact OutBelow.rad_mul_sin ⟨h.1, hlt⟩
  · rw [(surface_facts heq).2.1, sin_zero, mul_zero, (surface_facts heq).1]

/-- The two identities of T1, on or outside the surface. -/
theorem lform_add_sep' (hp : OnOut p) (hq : OnOut q) :
    lform p q + sep p * sep q =
      ‖p.1‖ * ‖q.1‖ * (cos (angle p.1 q.1) - cos (halfWidth p + halfWidth q)) := by
  rw [cos_add, lform, inner_eq_cos, ← hp.rad_mul_cos, ← hq.rad_mul_cos, ← hp.rad_mul_sin,
    ← hq.rad_mul_sin]
  ring

theorem lform_sub_sep' (hp : OnOut p) (hq : OnOut q) :
    lform p q - sep p * sep q =
      ‖p.1‖ * ‖q.1‖ * (cos (angle p.1 q.1) - cos (halfWidth p - halfWidth q)) := by
  rw [cos_sub, lform, inner_eq_cos, ← hp.rad_mul_cos, ← hq.rad_mul_cos, ← hp.rad_mul_sin,
    ← hq.rad_mul_sin]
  ring

/-- **E1, T2 on or outside the surface.** `WedgesApart p q ↔ L ≤ −σ_pσ_q` for `OnOut` points. -/
theorem wedgesApart_iff_lform' (hp : OnOut p) (hq : OnOut q) :
    WedgesApart p q ↔ Apart p q := by
  have hρ := mul_pos hp.2.2 hq.2.2
  have e := lform_add_sep' hp hq
  have ha := hp.halfWidth_mem; have hb := hq.halfWidth_mem
  have hΔ := angle_mem p q
  unfold WedgesApart Apart
  rw [← cos_le_cos_iff hΔ.1 hΔ.2 (by linarith) (by linarith)]
  constructor
  · intro hc; nlinarith
  · intro hl
    by_contra hc; push Not at hc
    nlinarith

/-- **E1, nested in angles on or outside the surface.** `L ≥ σ_pσ_q ↔ Δ ≤ |α_p − α_q|`. -/
theorem nested_iff_angle' (hp : OnOut p) (hq : OnOut q) :
    Nested p q ↔ angle p.1 q.1 ≤ |halfWidth p - halfWidth q| := by
  have hρ := mul_pos hp.2.2 hq.2.2
  have e := lform_sub_sep' hp hq
  rw [← Real.cos_abs (halfWidth p - halfWidth q)] at e
  have hΔ := angle_mem p q
  have h0 := abs_nonneg (halfWidth p - halfWidth q)
  have ha := hp.halfWidth_mem; have hb := hq.halfWidth_mem
  have h1 : |halfWidth p - halfWidth q| ≤ π := by
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  unfold Nested
  rw [← cos_le_cos_iff h0 h1 hΔ.1 hΔ.2]
  constructor
  · intro hl
    by_contra hc; push Not at hc
    nlinarith
  · intro hc; nlinarith

/-- **E1, crossing in angles on or outside the surface.** -/
theorem crossing_iff_angle' (hp : OnOut p) (hq : OnOut q) :
    Crossing p q ↔ |halfWidth p - halfWidth q| < angle p.1 q.1 ∧
      angle p.1 q.1 < halfWidth p + halfWidth q := by
  have ha := (wedgesApart_iff_lform' hp hq).symm
  have hn := nested_iff_angle' hp hq
  unfold WedgesApart at ha; unfold Apart at ha; unfold Nested at hn
  unfold Crossing
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc; have := hn.2 hc; linarith
    · by_contra hc; push Not at hc; have := ha.2 hc; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc; have := ha.1 hc; linarith
    · by_contra hc; push Not at hc; have := hn.1 hc; linarith

/-- **E1, the trichotomy with surface cells, un-normalized.** For any two points (no `OnOut`
hypothesis is needed): one of apart, crossing, nested holds; apart and crossing exclude each
other, as do crossing and nested; apart and nested hold together only when `σ_pσ_q = 0` (for
`OnOut` points, a surface cell: `OnOut.sep_eq_zero_iff`) and `L = 0`. The hypothesis
`0 ≤ σ_pσ_q` always holds (`sep_nonneg`). The content is order logic on the two real numbers `L`
and `σ_pσ_q`; the geometric content is in the angle theorems (`wedgesApart_iff_lform'`,
`nested_iff_angle'`, `crossing_iff_angle'`, `surface_left`, `surface_right`) and the set theorems
of §9. -/
theorem trichotomy' (p q : Point) :
    (Apart p q ∨ Crossing p q ∨ Nested p q) ∧ ¬ (Apart p q ∧ Crossing p q) ∧
      ¬ (Crossing p q ∧ Nested p q) ∧
      (Apart p q ∧ Nested p q → 0 ≤ sep p * sep q → sep p * sep q = 0 ∧ lform p q = 0) := by
  unfold Apart Crossing Nested
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : lform p q ≤ -(sep p * sep q)
    · exact Or.inl h1
    · by_cases h2 : sep p * sep q ≤ lform p q
      · exact Or.inr (Or.inr h2)
      · push Not at h1 h2; exact Or.inr (Or.inl (abs_lt.2 ⟨h1, h2⟩))
  · rintro ⟨h1, h2⟩; have := (abs_lt.1 h2).1; linarith
  · rintro ⟨h1, h2⟩; have := (abs_lt.1 h1).2; linarith
  · rintro ⟨h1, h2⟩ h0; constructor <;> linarith

lemma sep_nonneg (p : Point) : 0 ≤ sep p := Real.sqrt_nonneg _

/-- **E1, a surface cell never crosses.** If either point is on the surface, the pair is not
crossing; it is apart or nested, both exactly when the surface cell's direction is on the edge of
the other's window. -/
theorem surface_left (hp : OnOut p) (hq : OnOut q) (hs : depthA p = ‖p.1‖) :
    ¬ Crossing p q ∧ (Apart p q ↔ halfWidth q ≤ angle p.1 q.1) ∧
      (Nested p q ↔ angle p.1 q.1 ≤ halfWidth q) ∧
      (Apart p q ∧ Nested p q ↔ angle p.1 q.1 = halfWidth q) := by
  obtain ⟨hs0, hw0, -⟩ := surface_facts hs
  have hb := hq.halfWidth_mem
  have hA : Apart p q ↔ halfWidth q ≤ angle p.1 q.1 := by
    rw [← wedgesApart_iff_lform' hp hq, WedgesApart, hw0, zero_add]
  have hN : Nested p q ↔ angle p.1 q.1 ≤ halfWidth q := by
    rw [nested_iff_angle' hp hq, hw0, zero_sub, abs_neg, abs_of_nonneg hb.1]
  refine ⟨?_, hA, hN, ?_⟩
  · unfold Crossing; rw [hs0, zero_mul]; exact fun h => absurd (abs_nonneg _) (not_le.2 h)
  · rw [hA, hN]; constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; exact ⟨h.ge, h.le⟩

theorem surface_right (hp : OnOut p) (hq : OnOut q) (hs : depthA q = ‖q.1‖) :
    ¬ Crossing p q ∧ (Apart p q ↔ halfWidth p ≤ angle p.1 q.1) ∧
      (Nested p q ↔ angle p.1 q.1 ≤ halfWidth p) := by
  have hc : ∀ a b : Point, Apart a b ↔ Apart b a := fun a b => by
    unfold Apart; rw [lform_comm, mul_comm]
  have hn : ∀ a b : Point, Nested a b ↔ Nested b a := fun a b => by
    unfold Nested; rw [lform_comm, mul_comm]
  have hx : ∀ a b : Point, Crossing a b ↔ Crossing b a := fun a b => by
    unfold Crossing; rw [lform_comm, mul_comm]
  obtain ⟨h1, h2, h3, -⟩ := surface_left hq hp hs
  rw [angle_comm] at h2 h3
  exact ⟨fun h => h1 ((hx p q).1 h), (hc p q).trans h2, (hn p q).trans h3⟩

end E1

/-! ## 8. A unit direction at a given angle (a planar lemma used by E2, E3) -/

section Plane2

/-- In the plane: for a unit `u`, any `q`, an angle `φ` and a side `t` with `t² = 1`, a unit `y`
with `⟪y,u⟫ = cos φ` and `⟪y,q⟫ = cos φ ⟪u,q⟫ + t sin φ √(‖q‖² − ⟪u,q⟫²)`. -/
lemma exists_unit_rot (u q : Plane) (hu : ‖u‖ = 1) (φ t : ℝ) (ht : t ^ 2 = 1) :
    ∃ y : Plane, ‖y‖ = 1 ∧ inner ℝ y u = cos φ ∧
      inner ℝ y q = cos φ * inner ℝ u q + t * sin φ * Real.sqrt (‖q‖ ^ 2 - inner ℝ u q ^ 2) := by
  let w : Plane := !₂[-(u 1), u 0]
  have hn : ∀ x : Plane, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hu' : ∀ x : Plane, inner ℝ u x = u 0 * x 0 + u 1 * x 1 := fun x => by
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hw : ∀ x : Plane, inner ℝ w x = -(u 1) * x 0 + u 0 * x 1 := fun x => by
    simp [w, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← hn, hu]; norm_num
  have hwn : ‖w‖ ^ 2 = 1 := by rw [hn]; simp [w]; linarith
  have huw : inner ℝ u w = 0 := by rw [hu']; simp [w]; ring
  set s := inner ℝ w q with hsdef
  have hs : s ^ 2 = ‖q‖ ^ 2 - inner ℝ u q ^ 2 := by
    rw [hsdef, hw, hu', hn]
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * hu2
  have hsq : Real.sqrt (‖q‖ ^ 2 - inner ℝ u q ^ 2) = |s| := by rw [← hs, Real.sqrt_sq_eq_abs]
  set ε : ℝ := if 0 ≤ s then 1 else -1 with hεdef
  have hε : ε * s = |s| := by
    by_cases h : 0 ≤ s
    · simp [hεdef, h, abs_of_nonneg h]
    · simp [hεdef, h, abs_of_neg (not_le.1 h)]
  have hε2 : ε ^ 2 = 1 := by by_cases h : 0 ≤ s <;> simp [hεdef, h]
  set c := t * ε * sin φ
  refine ⟨cos φ • u + c • w, ?_, ?_, ?_⟩
  · have h2 : ‖cos φ • u + c • w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        huw, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hu, hwn]
      have := sin_sq_add_cos_sq φ
      simp only [c]
      linear_combination (sin φ ^ 2) * (t ^ 2 * hε2 + ht) + this
    have h0 := norm_nonneg (cos φ • u + c • w)
    nlinarith [sq_nonneg (‖cos φ • u + c • w‖ - 1)]
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu, real_inner_comm, huw]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hsq, ← hε]
    simp only [c]; ring

/-- On points: for `p.1 ≠ 0`, an angle `φ` and a side `t`, a unit `y` with `⟪y,p.1⟫ = ρ_p cos φ`
and `⟪y,q.1⟫ = ρ_q (cos φ cos Δ + t sin φ sin Δ)`. -/
lemma exists_dir (p q : Point) (hp : 0 < ‖p.1‖) (φ t : ℝ) (ht : t ^ 2 = 1) :
    ∃ y : Plane, ‖y‖ = 1 ∧ inner ℝ y p.1 = ‖p.1‖ * cos φ ∧
      inner ℝ y q.1 = ‖q.1‖ * (cos φ * cos (angle p.1 q.1) + t * sin φ * sin (angle p.1 q.1)) := by
  set u : Plane := ‖p.1‖⁻¹ • p.1 with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have hpu : p.1 = ‖p.1‖ • u := by
    rw [hudef, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have huq : inner ℝ u q.1 = ‖q.1‖ * cos (angle p.1 q.1) := by
    rw [hudef, real_inner_smul_left, ← cos_angle_mul_norm_mul_norm]
    field_simp
  have hsin : Real.sqrt (‖q.1‖ ^ 2 - inner ℝ u q.1 ^ 2) = ‖q.1‖ * sin (angle p.1 q.1) := by
    rw [huq]
    have h0 : 0 ≤ ‖q.1‖ * sin (angle p.1 q.1) := mul_nonneg (norm_nonneg _) (sin_angle_nonneg _ _)
    rw [← Real.sqrt_sq h0]; congr 1
    have := sin_sq_add_cos_sq (angle p.1 q.1)
    linear_combination (-(‖q.1‖ ^ 2)) * this
  obtain ⟨y, hy, hyu, hyq⟩ := exists_unit_rot u q.1 hu φ t ht
  refine ⟨y, hy, ?_, ?_⟩
  · calc inner ℝ y p.1 = inner ℝ y (‖p.1‖ • u) := by rw [← hpu]
      _ = ‖p.1‖ * cos φ := by rw [real_inner_smul_right, hyu]
  · rw [hyq, hsin, huq]; ring

end Plane2

/-! ## 9. E2, E3: nested and crossing as relations between the sets `wedge p`, `wedge q` -/

section E23

variable {p q : Point}

/-- For `y` unit: `(y, h) ∈ wedge p` iff `cos α_p < cos φ`, when `⟪y,p.1⟫ = ρ_p cos φ`. -/
lemma mem_wedge_unit (hp : OnOut p) {y : Plane} (hy : ‖y‖ = 1) {φ : ℝ}
    (hyp : inner ℝ y p.1 = ‖p.1‖ * cos φ) (h : ℝ) :
    ((y, h) : Point) ∈ wedge p ↔ cos (halfWidth p) < cos φ := by
  show (1 - p.2) * ‖y‖ < inner ℝ y p.1 ↔ _
  rw [hy, mul_one, hyp]
  have hc := hp.rad_mul_cos
  change ‖p.1‖ * cos (halfWidth p) = 1 - p.2 at hc
  rw [← hc]
  exact mul_lt_mul_iff_of_pos_left hp.2.2

/-- A strictly outside cell's wedge is not empty: it holds its own direction. -/
theorem OutBelow.wedge_nonempty (hp : OutBelow p) : (wedge p).Nonempty := by
  refine ⟨(p.1, 0), ?_⟩
  show (1 - p.2) * ‖p.1‖ < inner ℝ p.1 p.1
  rw [real_inner_self_eq_norm_sq]
  have := hp.2; change 1 - p.2 < ‖p.1‖ at this
  nlinarith [hp.rad_pos]

/-- **E2.** For `p` strictly outside and `q` on or outside (both at or below A's height):
`wedge p ⊆ wedge q ↔ Δ ≤ α_q − α_p`. For a surface `p` the wedge is empty and the inclusion holds
vacuously, so the strictness of `p` is needed. -/
theorem wedge_subset_iff (hp : OutBelow p) (hq : OnOut q) :
    wedge p ⊆ wedge q ↔ angle p.1 q.1 ≤ halfWidth q - halfWidth p := by
  refine ⟨fun hsub => ?_, wedge_subset_of_nested (by have := hp.1; unfold depthA at this; linarith)
    (by have := hq.1; unfold depthA at this; linarith)⟩
  by_contra hlt; push Not at hlt
  have ha := hp.halfWidth_mem; have hb := hq.halfWidth_mem
  have hΔ := angle_mem p q
  set φ := max 0 (halfWidth q - angle p.1 q.1) with hφ
  have hφ0 : 0 ≤ φ := le_max_left _ _
  have hφa : φ < halfWidth p := max_lt ha.1 (by linarith)
  have hφq : halfWidth q ≤ φ + angle p.1 q.1 := by
    have := le_max_right 0 (halfWidth q - angle p.1 q.1); linarith
  obtain ⟨y, hy, hyp, hyq⟩ := exists_dir p q hp.rad_pos φ (-1) (by norm_num)
  have hin : ((y, 0) : Point) ∈ wedge p := by
    rw [mem_wedge_unit hp.onOut hy hyp]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφa
  have hout := hsub hin
  have hyq' : inner ℝ y q.1 = ‖q.1‖ * cos (φ + angle p.1 q.1) := by
    rw [hyq, cos_add]; ring
  rw [mem_wedge_unit hq hy hyq'] at hout
  have hcq : 0 ≤ cos (halfWidth q) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb.2⟩
  by_cases hs : φ + angle p.1 q.1 ≤ π / 2
  · have := Real.cos_le_cos_of_nonneg_of_le_pi hb.1 (by linarith [Real.pi_pos]) hφq
    linarith
  · push Not at hs
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hs.le (by linarith)
    linarith

/-- **E3, overlap.** For both strictly outside at or below A's height: the wedges meet iff they are
not apart. For a surface cell the wedge is empty, so strictness is needed for `←`. -/
theorem wedge_inter_nonempty_iff (hp : OutBelow p) (hq : OutBelow q) :
    (wedge p ∩ wedge q).Nonempty ↔ ¬ WedgesApart p q := by
  have hp1 : p.2 ≤ 1 := by have := hp.1; unfold depthA at this; linarith
  have hq1 : q.2 ≤ 1 := by have := hq.1; unfold depthA at this; linarith
  constructor
  · rintro hne hA
    rw [wedge_inter_wedge_eq_empty hp1 hq1 hA] at hne
    exact Set.not_nonempty_empty hne
  · intro hA
    unfold WedgesApart at hA; push Not at hA
    have ha := hp.halfWidth_mem; have hb := hq.halfWidth_mem
    have hΔ := angle_mem p q
    set S := halfWidth p + halfWidth q
    have hS : 0 < S := by linarith
    set φ := angle p.1 q.1 * halfWidth p / S with hφ
    have hφ0 : 0 ≤ φ := div_nonneg (mul_nonneg hΔ.1 ha.1.le) hS.le
    have hφa : φ < halfWidth p := by
      rw [hφ, div_lt_iff₀ hS]; nlinarith
    have hψ : angle p.1 q.1 - φ = angle p.1 q.1 * halfWidth q / S := by
      rw [hφ]; field_simp; ring
    have hψ0 : 0 ≤ angle p.1 q.1 - φ := by
      rw [hψ]; exact div_nonneg (mul_nonneg hΔ.1 hb.1.le) hS.le
    have hψb : angle p.1 q.1 - φ < halfWidth q := by
      rw [hψ, div_lt_iff₀ hS]; nlinarith
    obtain ⟨y, hy, hyp, hyq⟩ := exists_dir p q hp.rad_pos φ 1 (by norm_num)
    have hyq' : inner ℝ y q.1 = ‖q.1‖ * cos (angle p.1 q.1 - φ) := by
      rw [hyq, cos_sub]; ring
    refine ⟨(y, 0), ?_, ?_⟩
    · rw [mem_wedge_unit hp.onOut hy hyp]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφa
    · rw [mem_wedge_unit hq.onOut hy hyq']
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos]) hψb

/-- **E3, apart as sets.** For both strictly outside: `Apart ↔ wedge p ∩ wedge q = ∅`. -/
theorem apart_iff_disjoint (hp : OutBelow p) (hq : OutBelow q) :
    Apart p q ↔ wedge p ∩ wedge q = ∅ := by
  unfold Apart
  rw [← wedgesApart_iff_lform hp hq, ← Set.not_nonempty_iff_eq_empty,
    wedge_inter_nonempty_iff hp hq, not_not]

/-- **E2, nested as sets.** For both strictly outside: `Nested ↔` one wedge contains the other. -/
theorem nested_iff_subset (hp : OutBelow p) (hq : OutBelow q) :
    Nested p q ↔ wedge p ⊆ wedge q ∨ wedge q ⊆ wedge p := by
  rw [nested_iff_angle hp hq, wedge_subset_iff hp hq.onOut, wedge_subset_iff hq hp.onOut,
    angle_comm q.1 p.1, le_abs]
  constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)

/-- **E3, crossing as sets.** For both strictly outside: `Crossing ↔` the wedges meet and neither
contains the other. -/
theorem crossing_iff_sets (hp : OutBelow p) (hq : OutBelow q) :
    Crossing p q ↔ (wedge p ∩ wedge q).Nonempty ∧ ¬ wedge p ⊆ wedge q ∧ ¬ wedge q ⊆ wedge p := by
  rw [crossing_iff_angle hp hq, wedge_inter_nonempty_iff hp hq, wedge_subset_iff hp hq.onOut,
    wedge_subset_iff hq hp.onOut, angle_comm q.1 p.1, WedgesApart, abs_sub_lt_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by push Not; exact h3, by push Not; linarith, by push Not; linarith⟩
  · rintro ⟨h1, h2, h3⟩
    push Not at h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, h1⟩

end E23

/-! ## 10. E4: `Precedes` is the library's `Reach`, reversed -/

/-- **E4.** `p ≼ q` (q downstream of p) is the library's `Reach q p` (Interior.lean:
`Reach q p := ‖q.1 − p.1‖ ≤ p.2 − q.2`). -/
theorem precedes_iff_reach (p q : Point) : Precedes p q ↔ Reach q p := by
  unfold Precedes Reach depthA
  rw [show (1 - q.2) - (1 - p.2) = p.2 - q.2 by ring]

end

end ObeliskV1.WedgeLorentz
