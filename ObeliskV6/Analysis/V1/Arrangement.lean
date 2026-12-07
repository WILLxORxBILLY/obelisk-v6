import ObeliskV6.Analysis.V1.RelDeparture

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Arrangement.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Relative arrangement matters: the joint interior share of two expressions

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* the carved-region and share results (`carved_union_pair`,
`carved_single_measurableSet`, `iotaE_single_mono`, `carved_subset_of_same_dir`,
`iotaE_pair_same_dir`, `interior_share_pair_same_dir`, `carved_disjoint_of_antipodal`,
`iotaE_pair_antipodal`, `interior_share_pair_antipodal`, `iotaE_single_pos`, `F_one_pos`), the
witness shares (`witness_single_*`, `witness_joint_*`), `arrangement_matters`,
`exists_pair_indistinguishable_by_singleton_share` and `no_joint_share_from_singleton_shares`. *Do
not rest on it:* `dirVec_add_pi`, the witness places `wSame` and `wOpp` with their facts
(`wSame_outside`, `wOpp_outside`, `wSame_dep`, `wOpp_dep`) and `localDir_eq_globalDir_add_pi`.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

The single-expression interior share is a function of relative departure alone
(`interior_share_relDep`: `iotaE {toPoint p} = F (d / (1 - h))`). This file proves the smallest
exact result showing that the *joint* share of two expressions is not determined by their
singleton shares: it depends on the relative direction of the two expressions.

Everything is proved directly on the carved regions `cone \ exprInterior {toPoint p}` through
`mem_carved_single` and `carved_pair`; no circle-segment, cone-over-cap or null-boundary
machinery is used. Two regimes are exact:

1. **Union reduction** (`carved_union_pair`): the carved region of a pair is the union of the two
   single carved regions.
2. **Same direction: nesting** (`carved_subset_of_same_dir`, `iotaE_pair_same_dir`,
   `interior_share_pair_same_dir`): the carved region of the expression with the smaller relative
   departure lies inside that of the larger, so the joint share is the maximum of the two
   singleton shares, `max (F ρ₁) (F ρ₂)`.
3. **Opposite directions: disjointness** (`carved_disjoint_of_antipodal`, `iotaE_pair_antipodal`,
   `interior_share_pair_antipodal`): the two carved regions are disjoint — the offsets
   `(1 - z) * (1 - h)` in the two constraints are kept and only `0 < axisDist` is used — so the
   joint share is the sum of the two singleton shares, `F ρ₁ + F ρ₂`.
4. **Witness** (`arrangement_matters`, `exists_pair_indistinguishable_by_singleton_share`): the
   places `plA` (height `0`, global direction, departure `1`), `wSame` (height `½`, global
   direction, departure `½`) and `wOpp` (height `½`, local direction, departure `½`) all have
   relative departure `1`, hence are indistinguishable by singleton interior share (each equals
   `F 1`); yet `iotaE {plA, wSame} = F 1` while `iotaE {plA, wOpp} = 2 * F 1`, and `0 < F 1`.

Obstruction (`no_joint_share_from_singleton_shares`): no function `Φ` satisfies
`iotaE {P, Q} = Φ (iotaE {P}) (iotaE {Q})` for all outside places. The general angular overlap
between the two regimes is not formalized here.

No existing file is edited.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

noncomputable section

/-! ## 1. The carved region of a pair is the union of the two single carved regions -/

/-- **Union reduction.** The carved region of two expressions is the union of the carved regions
of each. -/
theorem carved_union_pair (P Q : Point) :
    cone \ exprInterior {P, Q} = (cone \ exprInterior {P}) ∪ (cone \ exprInterior {Q}) := by
  rw [carved_eq_iUnion ({P, Q} : Set Point)]
  exact Set.biUnion_pair P Q (fun p => cone \ exprInterior {p})

lemma carved_single_measurableSet (P : Point) : MeasurableSet (cone \ exprInterior {P}) :=
  cone_isClosed.measurableSet.diff
    (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)

/-- A larger single carved region, a larger singleton share. -/
lemma iotaE_single_mono {P Q : Point}
    (h : cone \ exprInterior {P} ⊆ cone \ exprInterior {Q}) : iotaE {P} ≤ iotaE {Q} := by
  unfold iotaE irv
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (carved_finite _) (measure_mono h)) (by positivity)

/-! ## 2. Same direction: the carved regions are nested -/

/-- **Nesting.** Two expressions in the same direction: the carved region of the one with the
smaller relative departure `d / (1 - h)` lies inside the carved region of the other. -/
theorem carved_subset_of_same_dir (p q : Place) (hdir : p.direction = q.direction)
    (hhp : p.height < 1) (hhq : q.height < 1) (hrp : 0 < p.axisDist) (hrq : 0 < q.axisDist)
    (hle : p.departure / (1 - p.height) ≤ q.departure / (1 - q.height)) :
    cone \ exprInterior {toPoint p} ⊆ cone \ exprInterior {toPoint q} := by
  intro x hx
  rw [mem_carved_single] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have hx1 : 0 ≤ 1 - x.2 := sub_nonneg.mpr hx.1.2.1
  have h1p : 0 < 1 - p.height := sub_pos.mpr hhp
  have h1q : 0 < 1 - q.height := sub_pos.mpr hhq
  have hcross : p.axisDist * (1 - q.height) ≤ q.axisDist * (1 - p.height) := by
    rw [div_le_div_iff₀ h1p h1q] at hle
    unfold Place.departure coneRadius at hle
    nlinarith [hle]
  have hp := hx.2
  rw [carved_pair x p, real_inner_smul_right] at hp
  rw [carved_pair x q, real_inner_smul_right, ← hdir]
  set t := inner ℝ x.1 (dirVec p.direction) with ht
  have hA : 0 < q.axisDist * -(p.axisDist * t + (1 - x.2) * (1 - p.height)) :=
    mul_pos hrq (neg_pos.mpr hp)
  have hB : (1 - x.2) * (p.axisDist * (1 - q.height)) ≤
      (1 - x.2) * (q.axisDist * (1 - p.height)) :=
    mul_le_mul_of_nonneg_left hcross hx1
  have hC : p.axisDist * (q.axisDist * t + (1 - x.2) * (1 - q.height)) < 0 := by
    nlinarith [hA, hB]
  by_contra hcon
  have := mul_nonneg hrp.le (not_lt.mp hcon)
  linarith

/-- **Same direction: the joint share is the maximum of the singleton shares.** -/
theorem iotaE_pair_same_dir (p q : Place) (hp : p.Outside) (hq : q.Outside)
    (hhp : p.height < 1) (hhq : q.height < 1) (hdir : p.direction = q.direction) :
    iotaE {toPoint p, toPoint q} = max (iotaE {toPoint p}) (iotaE {toPoint q}) := by
  have hrp := axisDist_pos_of_outside p hp
  have hrq := axisDist_pos_of_outside q hq
  rcases le_total (p.departure / (1 - p.height)) (q.departure / (1 - q.height)) with hle | hle
  · have hsub := carved_subset_of_same_dir p q hdir hhp hhq hrp hrq hle
    have hmono : iotaE {toPoint p} ≤ iotaE {toPoint q} := iotaE_single_mono hsub
    rw [max_eq_right hmono]
    unfold iotaE irv
    rw [carved_union_pair, Set.union_eq_right.mpr hsub]
  · have hsub := carved_subset_of_same_dir q p hdir.symm hhq hhp hrq hrp hle
    have hmono : iotaE {toPoint q} ≤ iotaE {toPoint p} := iotaE_single_mono hsub
    rw [max_eq_left hmono]
    unfold iotaE irv
    rw [carved_union_pair, Set.union_eq_left.mpr hsub]

/-- Same direction, in terms of the canonical share `F` of the two relative departures. -/
theorem interior_share_pair_same_dir (p q : Place) (hp : p.Outside) (hq : q.Outside)
    (hhp : p.height < 1) (hhq : q.height < 1) (hdir : p.direction = q.direction) :
    iotaE {toPoint p, toPoint q} =
      max (F (p.departure / (1 - p.height))) (F (q.departure / (1 - q.height))) := by
  rw [iotaE_pair_same_dir p q hp hq hhp hhq hdir,
    interior_share_relDep p hp hhp (p.departure_nonneg hp),
    interior_share_relDep q hq hhq (q.departure_nonneg hq)]

/-! ## 3. Opposite directions: the carved regions are disjoint -/

/-- Turning a direction by a half-turn negates its unit vector. -/
lemma dirVec_add_pi (θ : Real.Angle) : dirVec (θ + π) = -dirVec θ := by
  ext i
  fin_cases i <;> simp [dirVec, Real.Angle.cos_add_pi, Real.Angle.sin_add_pi]

/-- **Disjointness.** Two expressions in opposite directions carve disjoint regions. The offsets
`(1 - z) * (1 - h)` of the two constraints are kept; only `0 < axisDist` is used. -/
theorem carved_disjoint_of_antipodal (p q : Place) (hdir : q.direction = p.direction + π)
    (hrp : 0 < p.axisDist) (hrq : 0 < q.axisDist) :
    Disjoint (cone \ exprInterior {toPoint p}) (cone \ exprInterior {toPoint q}) := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  rw [mem_carved_single] at hxp hxq
  have hx1 : 0 ≤ 1 - x.2 := sub_nonneg.mpr hxp.1.2.1
  have h1p : 0 ≤ 1 - p.height := sub_nonneg.mpr p.height_mem.2
  have h1q : 0 ≤ 1 - q.height := sub_nonneg.mpr q.height_mem.2
  have hp := hxp.2
  have hq := hxq.2
  rw [carved_pair x p, real_inner_smul_right] at hp
  rw [carved_pair x q, real_inner_smul_right, hdir, dirVec_add_pi, inner_neg_right] at hq
  have hoff_p : 0 ≤ (1 - x.2) * (1 - p.height) := mul_nonneg hx1 h1p
  have hoff_q : 0 ≤ (1 - x.2) * (1 - q.height) := mul_nonneg hx1 h1q
  have ht_neg : inner ℝ x.1 (dirVec p.direction) < 0 := by
    by_contra h
    have := mul_nonneg hrp.le (not_lt.mp h)
    linarith
  have ht_pos : 0 < inner ℝ x.1 (dirVec p.direction) := by
    by_contra h
    have := mul_nonneg hrq.le (neg_nonneg.mpr (not_lt.mp h))
    linarith
  linarith

/-- **Opposite directions: the joint share is the sum of the singleton shares.** -/
theorem iotaE_pair_antipodal (p q : Place) (hp : p.Outside) (hq : q.Outside)
    (hdir : q.direction = p.direction + π) :
    iotaE {toPoint p, toPoint q} = iotaE {toPoint p} + iotaE {toPoint q} := by
  have hdisj := carved_disjoint_of_antipodal p q hdir
    (axisDist_pos_of_outside p hp) (axisDist_pos_of_outside q hq)
  unfold iotaE irv
  rw [carved_union_pair, measure_union hdisj (carved_single_measurableSet _),
    ENNReal.toReal_add (carved_finite _) (carved_finite _), add_div]

/-- Opposite directions, in terms of the canonical share `F` of the two relative departures. -/
theorem interior_share_pair_antipodal (p q : Place) (hp : p.Outside) (hq : q.Outside)
    (hhp : p.height < 1) (hhq : q.height < 1) (hdir : q.direction = p.direction + π) :
    iotaE {toPoint p, toPoint q} =
      F (p.departure / (1 - p.height)) + F (q.departure / (1 - q.height)) := by
  rw [iotaE_pair_antipodal p q hp hq hdir,
    interior_share_relDep p hp hhp (p.departure_nonneg hp),
    interior_share_relDep q hq hhq (q.departure_nonneg hq)]

/-! ## 4. The witness: indistinguishable by singleton interior share, different joint shares -/

/-- A departing expression carves a region of positive volume (W6), so its share is positive.
No longer theory (W-091, 2026-11-10): it rests on the angle test from A. -/
lemma iotaE_single_pos (p : Place) (hp : p.Outside) (hd : 0 < p.departure) :
    0 < iotaE {toPoint p} := by
  have hX : ∀ x ∈ ({toPoint p} : Set Point), 0 ≤ x.2 ∧ x.2 ≤ 1 := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨p.height_mem.1, p.height_mem.2⟩
  have hne : volume (cone \ exprInterior {toPoint p}) ≠ 0 := by
    intro h0
    have hmem : toPoint p ∈ cone := (irvVol_zero_iff _ hX).mp h0 (Set.mem_singleton _)
    have := (toPoint_mem_cone_iff p hp).mp hmem
    linarith
  have hpos : 0 < irv {toPoint p} := ENNReal.toReal_pos hne (carved_finite _)
  unfold iotaE
  exact div_pos hpos (by positivity)

/-- Witness place: height `½`, global direction, distance `1` from the axis (departure `½`,
relative departure `1`); the same direction as `plA`. -/
def wSame : Place := ⟨1 / 2, globalDir, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Witness place: height `½`, local direction, distance `1` from the axis (departure `½`,
relative departure `1`); the direction opposite to `plA`. -/
def wOpp : Place := ⟨1 / 2, localDir, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

lemma wSame_outside : wSame.Outside := by
  refine ⟨?_, ?_⟩
  · show coneRadius (1 / 2) ≤ 1
    unfold coneRadius; norm_num
  · rintro ⟨h1, _⟩
    norm_num [wSame] at h1

lemma wOpp_outside : wOpp.Outside := by
  refine ⟨?_, ?_⟩
  · show coneRadius (1 / 2) ≤ 1
    unfold coneRadius; norm_num
  · rintro ⟨h1, _⟩
    norm_num [wOpp] at h1

lemma wSame_dep : wSame.departure = 1 / 2 := by norm_num [Place.departure, coneRadius, wSame]

lemma wOpp_dep : wOpp.departure = 1 / 2 := by norm_num [Place.departure, coneRadius, wOpp]

/-- The local pole is the global pole turned by a half-turn. -/
lemma localDir_eq_globalDir_add_pi : localDir = globalDir + (π : Real.Angle) := by
  unfold localDir globalDir
  rw [Real.Angle.coe_zero, zero_add]

/-- Singleton share of `plA`: relative departure `1 / (1 - 0) = 1`. -/
theorem witness_single_plA : iotaE {toPoint plA} = F 1 := by
  rw [interior_share_relDep plA plA_outside (by norm_num [plA]) (by rw [plA_dep]; norm_num),
    plA_dep]
  norm_num [plA]

/-- Singleton share of `wSame`: relative departure `(1/2) / (1 - 1/2) = 1`. -/
theorem witness_single_wSame : iotaE {toPoint wSame} = F 1 := by
  rw [interior_share_relDep wSame wSame_outside (by norm_num [wSame])
    (by rw [wSame_dep]; norm_num), wSame_dep]
  norm_num [wSame]

/-- Singleton share of `wOpp`: relative departure `(1/2) / (1 - 1/2) = 1`. -/
theorem witness_single_wOpp : iotaE {toPoint wOpp} = F 1 := by
  rw [interior_share_relDep wOpp wOpp_outside (by norm_num [wOpp])
    (by rw [wOpp_dep]; norm_num), wOpp_dep]
  norm_num [wOpp]

lemma F_one_pos : 0 < F 1 := by
  rw [← witness_single_plA]
  exact iotaE_single_pos plA plA_outside (by rw [plA_dep]; norm_num)

/-- Same direction: the joint share of `plA` and `wSame` is `F 1`. -/
theorem witness_joint_same : iotaE {toPoint plA, toPoint wSame} = F 1 := by
  rw [iotaE_pair_same_dir plA wSame plA_outside wSame_outside (by norm_num [plA])
    (by norm_num [wSame]) rfl, witness_single_plA, witness_single_wSame, max_self]

/-- Opposite directions: the joint share of `plA` and `wOpp` is `2 * F 1`. -/
theorem witness_joint_opp : iotaE {toPoint plA, toPoint wOpp} = 2 * F 1 := by
  rw [iotaE_pair_antipodal plA wOpp plA_outside wOpp_outside localDir_eq_globalDir_add_pi,
    witness_single_plA, witness_single_wOpp, two_mul]

theorem witness_joint_ne :
    iotaE {toPoint plA, toPoint wSame} ≠ iotaE {toPoint plA, toPoint wOpp} := by
  rw [witness_joint_same, witness_joint_opp]
  intro h
  linarith [F_one_pos]

/-- **Relative arrangement matters.** The places `plA`, `wSame`, `wOpp` are indistinguishable by
singleton interior share (each has share `F 1`), yet the same-direction pair `{plA, wSame}` has
joint share `F 1` and the opposite-direction pair `{plA, wOpp}` has joint share `2 * F 1`, and
these differ. -/
theorem arrangement_matters :
    (iotaE {toPoint plA} = F 1 ∧ iotaE {toPoint wSame} = F 1 ∧ iotaE {toPoint wOpp} = F 1) ∧
    iotaE {toPoint plA, toPoint wSame} = F 1 ∧
    iotaE {toPoint plA, toPoint wOpp} = 2 * F 1 ∧
    iotaE {toPoint plA, toPoint wSame} ≠ iotaE {toPoint plA, toPoint wOpp} :=
  ⟨⟨witness_single_plA, witness_single_wSame, witness_single_wOpp⟩, witness_joint_same,
    witness_joint_opp, witness_joint_ne⟩

/-- Existential form: two pairs of outside places, matched one-to-one by singleton interior
share, with different joint shares. -/
theorem exists_pair_indistinguishable_by_singleton_share :
    ∃ p₁ p₂ q₁ q₂ : Place, p₁.Outside ∧ p₂.Outside ∧ q₁.Outside ∧ q₂.Outside ∧
      iotaE {toPoint p₁} = iotaE {toPoint q₁} ∧ iotaE {toPoint p₂} = iotaE {toPoint q₂} ∧
      iotaE {toPoint p₁, toPoint p₂} ≠ iotaE {toPoint q₁, toPoint q₂} :=
  ⟨plA, wSame, plA, wOpp, plA_outside, wSame_outside, plA_outside, wOpp_outside, rfl,
    witness_single_wSame.trans witness_single_wOpp.symm, witness_joint_ne⟩

/-- **Obstruction.** The joint share is not a function of the two singleton shares. -/
theorem no_joint_share_from_singleton_shares :
    ¬ ∃ Φ : ℝ → ℝ → ℝ, ∀ p q : Place, p.Outside → q.Outside →
      iotaE {toPoint p, toPoint q} = Φ (iotaE {toPoint p}) (iotaE {toPoint q}) := by
  rintro ⟨Φ, hΦ⟩
  have h1 := hΦ plA wSame plA_outside wSame_outside
  have h2 := hΦ plA wOpp plA_outside wOpp_outside
  rw [witness_single_plA, witness_single_wSame] at h1
  rw [witness_single_plA, witness_single_wOpp] at h2
  exact witness_joint_ne (h1.trans h2.symm)

end

end ObeliskV1.Interior
