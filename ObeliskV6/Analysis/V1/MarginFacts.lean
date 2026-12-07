import ObeliskV6.Analysis.V1.CoupledMemory

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/MarginFacts.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The margin of C-049's memory example: existence threshold, ordering under attack, recovery
# (ADDED candidate encodings, adopt nothing)

Agent-written 2026-11-12 (alpha-trion, subagent of Claude Code session 58aa4fb9), **tracker #196**.
Moved 2026-11-12 (tracker #196) from the run folder `records/runs/20261112-margin-bridge/lean/`,
where a copy stays as history; results are in `lean-RESULTS.md` there. The move changed only this
paragraph and dropped the file's trailing `#print axioms` lines, which now live in
`check/MarginFactsAxioms.lean`; no statement or proof changed. Outside the build root (not
imported by `Obelisk.lean`): build with `lake build ObeliskV1.MarginFacts`; axioms in
`check/MarginFactsAxioms.lean`. No existing module is changed. **ADDED candidate encoding, adopts
nothing.** The opposing cast as an added loss rate is an agent construction, not a law of the
theory.

## Standing

Every definition here (`margin`, `RestA`, `sroot`, `eDiv`, `eLit`, `rhoDiv`, `rhoLit`) is an
**ADDED candidate encoding and adopts nothing**. The opposing cast as an added loss rate `a ≥ 0` on
the patch is an agent construction (`records/runs/20261112-margin-bridge/RESULTS.md`), not a law of
the theory. The patch law is `InteriorStore.plainRate` with loss `λ + a`; the place's resting law
is C-049's `answer γ b = γ b / (1 + b)`; both are unapproved candidates (see the header of
`Obelisk/CoupledMemory.lean`). Every theorem is a research consequence with proof status only.
No definition is motivated by Canonicle or any other application. Activation (L2) is not used.

## Before and after, in plain words

Before the attack (`a = 0`, the record's values `k = 1, λ = 3/4, γ = 3`): the patch and the place
rest at silence, at the divide `(2/5, 1/2)` and at the lit state `(2/3, 3/2)`. With a steady added
loss `a`, the divide and the lit state move toward each other along the patch's resting curve: the
divide rises, the lit state falls. They meet when `a` equals the margin `m = 1/4`, at `(1/2, 1)`,
and above it only silence is left. Geometrically, the two basins of the unattacked system do not
change; what changes is where the attacked system rests. Because the attacked lit state always
stays above the unattacked divide, stopping the attack leaves the pair in the region where both
the patch and the place are rising, and from there the unattacked run climbs back to the lit
state. The attack below the margin has bought nothing that lasts.
-/

namespace ObeliskV1.MarginFacts

open Real Set Filter Topology
open ObeliskV1.InteriorStore ObeliskV1.CoupledMemory

noncomputable section

/-! ## Definitions (ADDED candidate encodings, adopt nothing) -/

/-- ADDED candidate encoding, adopts nothing. **The margin** `m = k (γ - 1)² / 4 - λ`. -/
def margin (k lam gam : ℝ) : ℝ := k * (gam - 1) ^ 2 / 4 - lam

/-- ADDED candidate encoding, adopts nothing. **A lit resting state under an added loss `a`**:
the patch `ρ' = k (1 - ρ) e - (λ + a) ρ` is at rest, the place sends `e > 0`, and the place is at
rest on its answer, written with the denominator cleared: `e (1 + ρ e) = γ ρ e`. -/
def RestA (k lam gam a ρ e : ℝ) : Prop :=
  k * (1 - ρ) * e = (lam + a) * ρ ∧ 0 < e ∧ e * (1 + ρ * e) = gam * ρ * e

/-- ADDED candidate encoding, adopts nothing. Half the gap between the two lit-side roots in `e`. -/
def sroot (k lam gam a : ℝ) : ℝ := Real.sqrt ((margin k lam gam - a) / k)

/-- ADDED candidate encoding. What the place sends at the attacked divide. -/
def eDiv (k lam gam a : ℝ) : ℝ := (gam - 1) / 2 - sroot k lam gam a

/-- ADDED candidate encoding. What the place sends at the attacked lit state. -/
def eLit (k lam gam a : ℝ) : ℝ := (gam - 1) / 2 + sroot k lam gam a

/-- ADDED candidate encoding. The share sent back at the attacked divide. -/
def rhoDiv (k lam gam a : ℝ) : ℝ := 1 / (gam - eDiv k lam gam a)

/-- ADDED candidate encoding. The share sent back at the attacked lit state. -/
def rhoLit (k lam gam a : ℝ) : ℝ := 1 / (gam - eLit k lam gam a)

/-- The quadratic in `ρ` named in the brief. -/
def rhoQuad (k lam gam a ρ : ℝ) : ℝ := (k * gam + lam + a) * ρ ^ 2 - k * (gam + 1) * ρ + k

/-! ## Algebraic core -/

section core

variable {k lam gam a : ℝ}

/-- Every attacked lit resting state has `ρ > 0`, `ρ (γ - e) = 1` and `e` on the quadratic
`k e² - k (γ - 1) e + (λ + a) = 0`. -/
theorem restA_core (hk : 0 < k) (hl : 0 < lam) (ha : 0 ≤ a) {ρ e : ℝ}
    (h : RestA k lam gam a ρ e) :
    0 < ρ ∧ ρ * (gam - e) = 1 ∧ k * e ^ 2 - k * (gam - 1) * e + (lam + a) = 0 := by
  obtain ⟨h1, he, h2⟩ := h
  have h3 : 1 + ρ * e = gam * ρ := by
    have : e * (1 + ρ * e) = e * (gam * ρ) := by linarith
    exact mul_left_cancel₀ he.ne' this
  have h4 : ρ * (gam - e) = 1 := by linarith
  have hρ : 0 < ρ := by
    rcases lt_trichotomy ρ 0 with hn | hz | hp
    · nlinarith [mul_pos (mul_pos hk (show (0 : ℝ) < 1 - ρ by linarith)) he,
        mul_pos (show (0 : ℝ) < lam + a by linarith) (neg_pos.2 hn)]
    · subst hz; simp at h4
    · exact hp
  refine ⟨hρ, h4, ?_⟩
  linear_combination (-(gam - e)) * h1 + (-(lam + a)) * h4 + (-(k * e)) * h4

/-- On the quadratic in `e`, `0 < e < γ - 1`. -/
theorem eQuad_bounds (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) {e : ℝ}
    (hq : k * e ^ 2 - k * (gam - 1) * e + (lam + a) = 0) : 0 < e ∧ e < gam - 1 := by
  have hL : 0 < lam + a := by linarith
  have he : 0 < e := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hk.le (sq_nonneg e), mul_nonneg (mul_nonneg hk.le (by linarith : 0 ≤ gam - 1)) (by linarith : 0 ≤ -e)]
  refine ⟨he, ?_⟩
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (mul_nonneg hk.le he.le) (by linarith : 0 ≤ e - (gam - 1))]

/-- Conversely, `ρ (γ - e) = 1` and the quadratic in `e` give an attacked lit resting state. -/
theorem restA_of_eq (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) {ρ e : ℝ}
    (hρ : ρ * (gam - e) = 1) (hq : k * e ^ 2 - k * (gam - 1) * e + (lam + a) = 0) :
    RestA k lam gam a ρ e := by
  refine ⟨?_, (eQuad_bounds hk hl hg ha hq).1, ?_⟩
  · linear_combination (-ρ) * hq + (-(k * e)) * hρ
  · linear_combination (-e) * hρ

/-- `RestA` is exactly `ρ (γ - e) = 1` together with the quadratic in `e`. -/
theorem restA_iff (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) (ρ e : ℝ) :
    RestA k lam gam a ρ e ↔
      ρ * (gam - e) = 1 ∧ k * e ^ 2 - k * (gam - 1) * e + (lam + a) = 0 := by
  constructor
  · intro h; obtain ⟨-, h4, hq⟩ := restA_core hk hl ha h; exact ⟨h4, hq⟩
  · rintro ⟨h4, hq⟩; exact restA_of_eq hk hl hg ha h4 hq

/-- **Bridge to the repository's definitions.** `RestA` is the resting condition of
`InteriorStore.plainRate k e (λ + a)` (the patch with the added loss) together with C-049's
`CoupledMemory.answer γ (ρ e) = e` (the place on its answer), with `e > 0`. -/
theorem restA_iff_repo (hk : 0 < k) (hl : 0 < lam) (ha : 0 ≤ a) (ρ e : ℝ) :
    RestA k lam gam a ρ e ↔
      plainRate k e (lam + a) ρ = 0 ∧ answer gam (ρ * e) = e ∧ 0 < e := by
  constructor
  · intro h
    obtain ⟨hρ, -, -⟩ := restA_core hk hl ha h
    obtain ⟨h1, he, h2⟩ := h
    have hb : 0 < ρ * e := mul_pos hρ he
    refine ⟨by unfold plainRate; linarith, ?_, he⟩
    rw [answer_of_pos hb.le, div_eq_iff (by linarith)]
    linarith
  · rintro ⟨h1, h2, he⟩
    unfold plainRate at h1
    have hb : 0 < ρ * e := by
      by_contra hc; push Not at hc
      rw [answer_of_nonpos hc] at h2; linarith
    rw [answer_of_pos hb.le, div_eq_iff (by linarith)] at h2
    exact ⟨by linarith, he, by linarith⟩

/-- At the record's values the attacked patch is the record's patch minus `a ρ`. -/
theorem attacked_patch_record (a ρ e : ℝ) :
    plainRate 1 e (3 / 4 + a) ρ = patchE ρ e - a * ρ := by
  rw [patchE_eq]; unfold plainRate; ring

end core

/-! ## S1: the existence threshold, and the two descriptions of the resting states -/

section S1

variable {k lam gam a : ℝ}

/-- **S1, root form (forward).** Every attacked lit resting state has `ρ` a root of
`(k γ + λ + a) ρ² - k (γ + 1) ρ + k = 0` and `e = γ - 1/ρ`. -/
theorem s1_root_of_rest (hk : 0 < k) (hl : 0 < lam) (ha : 0 ≤ a) {ρ e : ℝ}
    (h : RestA k lam gam a ρ e) : rhoQuad k lam gam a ρ = 0 ∧ e = gam - 1 / ρ := by
  obtain ⟨hρ, h4, hq⟩ := restA_core hk hl ha h
  refine ⟨?_, ?_⟩
  · unfold rhoQuad
    linear_combination ρ ^ 2 * hq + k * (ρ * e + ρ - 1) * h4
  · field_simp; linarith

/-- **S1, root form (converse).** Every real root `ρ` of the quadratic, with `e = γ - 1/ρ`, is an
attacked lit resting state. No range condition is needed: every root has `ρ > 1/γ`, which is
`e > 0` (and `ρ > 0`; see `s1_root_range`). -/
theorem s1_rest_of_root (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) {ρ : ℝ}
    (hr : rhoQuad k lam gam a ρ = 0) : RestA k lam gam a ρ (gam - 1 / ρ) := by
  unfold rhoQuad at hr
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hr; linarith
  have h4 : ρ * (gam - (gam - 1 / ρ)) = 1 := by field_simp; ring
  apply restA_of_eq hk hl hg ha h4
  have hsq : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ0
  apply mul_left_cancel₀ hsq
  rw [mul_zero]
  have : ρ ^ 2 * (k * (gam - 1 / ρ) ^ 2 - k * (gam - 1) * (gam - 1 / ρ) + (lam + a)) =
      (k * gam + lam + a) * ρ ^ 2 - k * (gam + 1) * ρ + k := by
    field_simp; ring
  rw [this, hr]

/-- Every root of the quadratic satisfies `0 < ρ` and `1/γ < ρ` (so the range is automatic). -/
theorem s1_root_range (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) {ρ : ℝ}
    (hr : rhoQuad k lam gam a ρ = 0) : 0 < ρ ∧ 1 / gam < ρ := by
  have h := s1_rest_of_root hk hl hg ha hr
  obtain ⟨hρ, -, -⟩ := restA_core hk hl ha h
  refine ⟨hρ, ?_⟩
  have he := h.2.1
  have : 1 / ρ < gam := by linarith
  rw [div_lt_iff₀ hρ] at this
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < gam)]; linarith

/-- The margin minus the attack is `k` times a square at every attacked lit resting state. -/
theorem margin_sub_eq (hk : 0 < k) (hl : 0 < lam) (ha : 0 ≤ a) {ρ e : ℝ}
    (h : RestA k lam gam a ρ e) : margin k lam gam - a = k * (e - (gam - 1) / 2) ^ 2 := by
  obtain ⟨-, -, hq⟩ := restA_core hk hl ha h
  unfold margin; linear_combination (-1 : ℝ) * hq

theorem sroot_sq (hk : 0 < k) (ham : a ≤ margin k lam gam) :
    k * sroot k lam gam a ^ 2 = margin k lam gam - a := by
  unfold sroot
  rw [Real.sq_sqrt (div_nonneg (by linarith) hk.le)]
  field_simp

theorem sroot_nonneg : 0 ≤ sroot k lam gam a := Real.sqrt_nonneg _

/-- Both candidate roots in `e` are on the quadratic when `a ≤ m`. -/
theorem eDiv_eLit_quad (hk : 0 < k) (ham : a ≤ margin k lam gam) :
    k * eDiv k lam gam a ^ 2 - k * (gam - 1) * eDiv k lam gam a + (lam + a) = 0 ∧
      k * eLit k lam gam a ^ 2 - k * (gam - 1) * eLit k lam gam a + (lam + a) = 0 := by
  have hs := sroot_sq hk ham
  unfold margin at hs
  unfold eDiv eLit
  constructor <;> linear_combination hs

/-- Every point on the quadratic in `e` is `eDiv` or `eLit`. -/
theorem eQuad_cases (hk : 0 < k) (ham : a ≤ margin k lam gam) {e : ℝ}
    (hq : k * e ^ 2 - k * (gam - 1) * e + (lam + a) = 0) :
    e = eDiv k lam gam a ∨ e = eLit k lam gam a := by
  have hs := sroot_sq hk ham
  unfold margin at hs
  have : k * ((e - eDiv k lam gam a) * (e - eLit k lam gam a)) = 0 := by
    unfold eDiv eLit; linear_combination hq - hs
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hk.ne') with h | h
  · left; linarith
  · right; linarith

theorem eLit_lt (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) (ham : a ≤ margin k lam gam) :
    0 < eDiv k lam gam a ∧ eLit k lam gam a < gam - 1 :=
  ⟨(eQuad_bounds hk hl hg ha (eDiv_eLit_quad hk ham).1).1,
    (eQuad_bounds hk hl hg ha (eDiv_eLit_quad hk ham).2).2⟩

theorem eDiv_le_eLit : eDiv k lam gam a ≤ eLit k lam gam a := by
  unfold eDiv eLit; linarith [sroot_nonneg (k := k) (lam := lam) (gam := gam) (a := a)]

/-- The two candidate states are attacked lit resting states when `a ≤ m`. -/
theorem rest_div_lit (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) (ham : a ≤ margin k lam gam) :
    RestA k lam gam a (rhoDiv k lam gam a) (eDiv k lam gam a) ∧
      RestA k lam gam a (rhoLit k lam gam a) (eLit k lam gam a) := by
  obtain ⟨hD, hL⟩ := eDiv_eLit_quad hk ham
  obtain ⟨-, hDlt⟩ := eQuad_bounds hk hl hg ha hD
  obtain ⟨-, hLlt⟩ := eQuad_bounds hk hl hg ha hL
  refine ⟨restA_of_eq hk hl hg ha ?_ hD, restA_of_eq hk hl hg ha ?_ hL⟩
  · unfold rhoDiv; field_simp [show gam - eDiv k lam gam a ≠ 0 by linarith]
  · unfold rhoLit; field_simp [show gam - eLit k lam gam a ≠ 0 by linarith]

/-- **S1 (existence threshold).** For `k > 0`, `λ > 0`, `a ≥ 0`, there is an attacked lit resting
state exactly when `a ≤ m`. (`γ > 1` is used for the direction `a ≤ m → ∃`: it makes the roots
in `e` positive.) -/
theorem s1_exists_iff (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) :
    (∃ ρ e, RestA k lam gam a ρ e) ↔ a ≤ margin k lam gam := by
  constructor
  · rintro ⟨ρ, e, h⟩
    have := margin_sub_eq hk hl ha h
    nlinarith [mul_nonneg hk.le (sq_nonneg (e - (gam - 1) / 2))]
  · intro ham
    exact ⟨_, _, (rest_div_lit hk hl hg ha ham).2⟩

/-- **S1 (classification).** For `a ≤ m`, the attacked lit resting states are exactly the
attacked divide and the attacked lit state. -/
theorem s1_rest_cases (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) (ham : a ≤ margin k lam gam)
    (ρ e : ℝ) :
    RestA k lam gam a ρ e ↔
      (ρ = rhoDiv k lam gam a ∧ e = eDiv k lam gam a) ∨
        (ρ = rhoLit k lam gam a ∧ e = eLit k lam gam a) := by
  constructor
  · intro h
    obtain ⟨-, h4, hq⟩ := restA_core hk hl ha h
    have hne : gam - e ≠ 0 := by intro h0; rw [h0, mul_zero] at h4; norm_num at h4
    have hρ : ρ = 1 / (gam - e) := by field_simp; linarith
    rcases eQuad_cases hk ham hq with rfl | rfl
    · left; exact ⟨hρ, rfl⟩
    · right; exact ⟨hρ, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (rest_div_lit hk hl hg ha ham).1
    · exact (rest_div_lit hk hl hg ha ham).2

/-- **S1 (the roots in `ρ`).** For `a ≤ m`, the real roots of the quadratic in `ρ` are exactly
`rhoDiv a` and `rhoLit a`, and `rhoDiv a ≤ rhoLit a`; so these are the smaller and the larger
root. -/
theorem s1_roots (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) (ha : 0 ≤ a) (ham : a ≤ margin k lam gam) :
    (∀ ρ, rhoQuad k lam gam a ρ = 0 ↔ ρ = rhoDiv k lam gam a ∨ ρ = rhoLit k lam gam a) ∧
      rhoDiv k lam gam a ≤ rhoLit k lam gam a := by
  obtain ⟨hD, hL⟩ := rest_div_lit hk hl hg ha ham
  obtain ⟨-, hLlt⟩ := eLit_lt hk hl hg ha ham
  refine ⟨fun ρ => ⟨fun hr => ?_, ?_⟩, ?_⟩
  · rcases (s1_rest_cases hk hl hg ha ham ρ _).1 (s1_rest_of_root hk hl hg ha hr) with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact (s1_root_of_rest hk hl ha hD).1
    · exact (s1_root_of_rest hk hl ha hL).1
  · unfold rhoDiv rhoLit
    apply one_div_le_one_div_of_le (by linarith)
    linarith [eDiv_le_eLit (k := k) (lam := lam) (gam := gam) (a := a)]

end S1

/-! ## S2: the ordering under attack -/

section S2

variable {k lam gam : ℝ}

theorem sroot_anti (hk : 0 < k) {a a' : ℝ} (haa : a ≤ a') :
    sroot k lam gam a' ≤ sroot k lam gam a := by
  unfold sroot
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (by linarith) hk.le

/-- **S2 (ordering under attack).** For `0 ≤ a ≤ a' ≤ m`:
`rhoDiv a ≤ rhoDiv a' ≤ rhoLit a' ≤ rhoLit a`, and the same chain for `e = γ - 1/ρ`.
A harder attack moves the divide up and the lit state down, never past each other. -/
theorem s2_chain (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) {a a' : ℝ} (ha : 0 ≤ a)
    (haa : a ≤ a') (ham : a' ≤ margin k lam gam) :
    (rhoDiv k lam gam a ≤ rhoDiv k lam gam a' ∧ rhoDiv k lam gam a' ≤ rhoLit k lam gam a' ∧
        rhoLit k lam gam a' ≤ rhoLit k lam gam a) ∧
      (eDiv k lam gam a ≤ eDiv k lam gam a' ∧ eDiv k lam gam a' ≤ eLit k lam gam a' ∧
        eLit k lam gam a' ≤ eLit k lam gam a) := by
  have ha' : 0 ≤ a' := le_trans ha haa
  have hs := sroot_anti (lam := lam) (gam := gam) hk haa
  have e1 : eDiv k lam gam a ≤ eDiv k lam gam a' := by unfold eDiv; linarith
  have e2 : eDiv k lam gam a' ≤ eLit k lam gam a' := eDiv_le_eLit
  have e3 : eLit k lam gam a' ≤ eLit k lam gam a := by unfold eLit; linarith
  obtain ⟨-, hLlt⟩ := eLit_lt hk hl hg ha (le_trans haa ham)
  obtain ⟨-, hLlt'⟩ := eLit_lt hk hl hg ha' ham
  refine ⟨⟨?_, ?_, ?_⟩, ⟨e1, e2, e3⟩⟩
  · unfold rhoDiv; apply one_div_le_one_div_of_le (by linarith) (by linarith)
  · unfold rhoDiv rhoLit; apply one_div_le_one_div_of_le (by linarith) (by linarith)
  · unfold rhoLit; apply one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **S2 (strict).** For `0 < a ≤ m` (so `m > 0`), the attacked lit state is strictly above the
unattacked divide in both coordinates. -/
theorem s2_strict (hk : 0 < k) (hl : 0 < lam) (hg : 1 < gam) {a : ℝ} (ha : 0 < a)
    (ham : a ≤ margin k lam gam) :
    rhoDiv k lam gam 0 < rhoLit k lam gam a ∧ eDiv k lam gam 0 < eLit k lam gam a := by
  have hs0 : 0 < sroot k lam gam 0 := by
    unfold sroot; apply Real.sqrt_pos.2; apply div_pos (by linarith) hk
  have he : eDiv k lam gam 0 < eLit k lam gam a := by
    unfold eDiv eLit; linarith [sroot_nonneg (k := k) (lam := lam) (gam := gam) (a := a)]
  obtain ⟨-, hLlt⟩ := eLit_lt hk hl hg ha.le ham
  refine ⟨?_, he⟩
  unfold rhoDiv rhoLit
  apply one_div_lt_one_div_of_lt (by linarith) (by linarith)

end S2

/-! ## S3: at the record's values, the unattacked run from an attacked rest returns to lit -/

section S3

theorem margin_record : margin 1 (3 / 4) 3 = 1 / 4 := by unfold margin; norm_num

/-- At the record's values, an attacked lit resting state with `e > 1/2` is in the upper lens of
the unattacked system (patch and place both rising, the place above `1/2`). -/
theorem upperLens_of_rest {a ρ e : ℝ} (ha : 0 ≤ a) (h : RestA 1 (3 / 4) 3 a ρ e)
    (he : 1 / 2 < e) : UpperLens ρ e := by
  obtain ⟨hρ, -, -⟩ := restA_core one_pos (by norm_num) ha h
  obtain ⟨-, h2, -⟩ := (restA_iff_repo one_pos (by norm_num) ha ρ e).1 h
  obtain ⟨h1, -, -⟩ := h
  refine ⟨he, ?_, ?_⟩
  · rw [patchE_eq]; nlinarith [mul_nonneg ha hρ.le]
  · unfold placeE; rw [h2]; simp

/-- At the record's values, every attacked lit resting state under a strictly positive attack
has `e > 1/2` (it lies strictly above the unattacked divide in `e`). -/
theorem rest_e_gt_half {a ρ e : ℝ} (ha : 0 < a) (h : RestA 1 (3 / 4) 3 a ρ e) : 1 / 2 < e := by
  obtain ⟨-, -, hq⟩ := restA_core one_pos (by norm_num) ha.le h
  nlinarith [sq_nonneg (e - 1)]

/-- At the record's values, the attacked lit state has `e ≥ 1 > 1/2` (for `a > 1/4` the square
root is `0` by Mathlib's convention and `eLit` is not a resting state; S3 uses `a ≤ 1/4`). -/
theorem eLit_record_gt_half (a : ℝ) :
    1 / 2 < eLit 1 (3 / 4) 3 a := by
  unfold eLit; linarith [sroot_nonneg (k := 1) (lam := 3 / 4) (gam := 3) (a := a)]

/-- **S3.** At the record's values (`k = 1`, `λ = 3/4`, `γ = 3`, margin `1/4`): for every
`0 ≤ a ≤ 1/4` and every `τ > 0`, a run of the UNATTACKED system (`CoupledMemory.IsRun`) started at
the attacked lit state never falls in either coordinate and tends to the lit state `(2/3, 3/2)`.
Existence of runs is not proved (as in `CoupledMemory`); the statement is about any given run. -/
theorem s3_attacked_lit_returns {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) (ham : a ≤ 1 / 4)
    {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e)
    (hρ0 : ρ 0 = rhoLit 1 (3 / 4) 3 a) (he0 : e 0 = eLit 1 (3 / 4) 3 a) :
    MonotoneOn ρ (Ici 0) ∧ MonotoneOn e (Ici 0) ∧
      Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2)) := by
  have hrest := (rest_div_lit (lam := 3 / 4) (gam := 3) one_pos (by norm_num) (by norm_num) ha (by rw [margin_record]; exact ham)).2
  rw [← hρ0, ← he0] at hrest
  apply upperLens_to_lit hτ hrun
  apply upperLens_of_rest ha hrest
  rw [he0]; exact eLit_record_gt_half a

/-- **S3, beyond the brief.** For `0 < a ≤ 1/4`, the same holds from EVERY attacked lit resting
state, the attacked divide included: once the attack stops, the run climbs to the lit state. -/
theorem s3_any_attacked_rest_returns {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a)
    {ρ e : ℝ → ℝ} (hrun : IsRun τ ρ e) (h0 : RestA 1 (3 / 4) 3 a (ρ 0) (e 0)) :
    MonotoneOn ρ (Ici 0) ∧ MonotoneOn e (Ici 0) ∧
      Tendsto ρ atTop (𝓝 (2 / 3)) ∧ Tendsto e atTop (𝓝 (3 / 2)) :=
  upperLens_to_lit hτ hrun (upperLens_of_rest ha.le h0 (rest_e_gt_half ha h0))

end S3

end

end ObeliskV1.MarginFacts
