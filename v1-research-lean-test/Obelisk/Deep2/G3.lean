import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 3, finalist D01: the opposition chart and the coupling law

PROPOSED research. NOT Obelisk theory. Nothing here is a ruling.

Builds only on the RULED pairing, opposition and dual interior (CANON 3b), as encoded in
`Obelisk.Deep.Breakthrough` (`pair`, `fromA`, `exprInterior`, `irv`). No existing file is edited.

ADDED names (no new primitive): `carve` (what one place opposes inside the cone), `Couple`
(two carvings overlap), `lor` (the Lorentz length `√(r² − s²)` of a place read from A),
`InBand` (axis distance at most √2 × the cone radius at that height), `Masked`.

Main results:
* `irv_pair_add_inter`: irv{p,q} + vol(carve p ∩ carve q) = irv{p} + irv{q} (exact).
* `couple_iff_vol_pos`: two places couple (some cone place opposes both) iff the overlap has
  positive volume.
* `irv_pair_add_iff`: the pair's interior residuals add exactly iff they do not couple.
* `irv_finset_sum`: decoupled states: irv is the sum of one-place terms (closed form).
* `not_couple_of_comb` (Gordan, easy half) and `not_couple_of_lorentz` (the Lorentz test).
* `not_couple_antipodal`, `irv_add_antipodal`: opposite poles never couple; residuals add.
* `quarter_couple_iff`: a quarter-turn apart, two places couple iff a_p² + a_q² < 1
  (a = cone radius / axis distance), i.e. iff ψ_p + ψ_q > 90°.
* `quarter_couple_iff_ratio`: at equal ratio k = axisDist/(1 − h): couple iff k² > 2 (√2).
* `irv_four_poles`: states on the four pole directions inside the √2 band split into four
  independent pole terms.
* `masked_of_mem_Cdir`, `irv_masked`: masking and its invariance.
* `chart_iff`: the opposition chart, pointwise.
* Models: `model_four_poles` (non-vacuous decomposition with four positive terms) and
  `model_coupled` (strict sub-additivity beyond the band).
-/

namespace Obelisk.Deep2.G3

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

/-! ## 1. Carvings -/

/-- ADDED name. The carving of a place `p`: the part of the cone that `p` opposes. -/
def carve (p : Point) : Set Point := cone \ exprInterior {p}

theorem mem_carve {p q : Point} : q ∈ carve p ↔ q ∈ cone ∧ pair (fromA q) (fromA p) < 0 :=
  mem_carved_single

lemma carved_measurable (X : Set Point) : MeasurableSet (cone \ exprInterior X) :=
  cone_isClosed.measurableSet.diff
    (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)

lemma carve_measurable (p : Point) : MeasurableSet (carve p) := carved_measurable {p}

lemma carve_subset_cone (p : Point) : carve p ⊆ cone := Set.sdiff_subset

lemma vol_ne_top_of_subset_cone {S : Set Point} (h : S ⊆ cone) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top) (measure_mono h)

lemma exprInterior_union (X Y : Set Point) :
    exprInterior (X ∪ Y) = exprInterior X ∩ exprInterior Y := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    exact ⟨⟨hq, fun p hp => hall p (Or.inl hp)⟩, ⟨hq, fun p hp => hall p (Or.inr hp)⟩⟩
  · rintro ⟨⟨hq, h1⟩, ⟨-, h2⟩⟩
    exact ⟨hq, fun p hp => hp.elim (h1 p) (h2 p)⟩

theorem carved_union (X Y : Set Point) :
    cone \ exprInterior (X ∪ Y) = (cone \ exprInterior X) ∪ (cone \ exprInterior Y) := by
  rw [exprInterior_union, Set.sdiff_inter]

theorem carved_pair (p q : Point) : cone \ exprInterior {p, q} = carve p ∪ carve q := by
  rw [Set.insert_eq, carved_union]; rfl

/-- Nesting orders carvings (ruled antitonicity of the dual interior). -/
theorem carved_mono {X Y : Set Point} (h : X ⊆ Y) :
    cone \ exprInterior X ⊆ cone \ exprInterior Y :=
  Set.sdiff_subset_sdiff_right (exprInterior_anti h)

/-- A place on (or inside) the reference surface carves nothing. -/
theorem carve_eq_empty_of_mem_cone {p : Point} (hp : p ∈ cone) : carve p = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  rw [mem_carve] at hw
  exact absurd (cone_accepts hw.1 hp) (not_le.mpr hw.2)

/-- **Contralateral law.** A place carves only on the far side of the axis from its own
direction: every carved place makes an obtuse horizontal angle with it. -/
theorem carve_contralateral {p w : Point} (hp1 : p.2 ≤ 1) (hw : w ∈ carve p) :
    inner ℝ w.1 p.1 < 0 := by
  rw [mem_carve] at hw
  obtain ⟨⟨_, hw1, _⟩, a⟩ := hw
  change inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2) < 0 at a
  nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hp1)]

/-! ## 2. Coupling and the exact pair law -/

/-- ADDED word. `p` and `q` **couple**: some place of the cone opposes both. -/
def Couple (p q : Point) : Prop := (carve p ∩ carve q).Nonempty

theorem couple_symm (p q : Point) : Couple p q ↔ Couple q p := by
  unfold Couple; rw [Set.inter_comm]

theorem not_couple_of_mem_cone {p q : Point} (hp : p ∈ cone) : ¬ Couple p q := by
  rintro ⟨w, hw, -⟩
  rw [carve_eq_empty_of_mem_cone hp] at hw
  exact hw

/-- **Exact pair law.** `irv{p,q} + vol(carve p ∩ carve q) = irv{p} + irv{q}`. -/
theorem irv_pair_add_inter (p q : Point) :
    irv {p, q} + (volume (carve p ∩ carve q)).toReal = irv {p} + irv {q} := by
  have h := measure_union_add_inter (μ := volume) (carve p) (carve_measurable q)
  have h1 : volume (carve p ∪ carve q) ≠ ⊤ :=
    vol_ne_top_of_subset_cone (Set.union_subset (carve_subset_cone p) (carve_subset_cone q))
  have h2 : volume (carve p ∩ carve q) ≠ ⊤ :=
    vol_ne_top_of_subset_cone (Set.inter_subset_left.trans (carve_subset_cone p))
  have h3 : volume (carve p) ≠ ⊤ := vol_ne_top_of_subset_cone (carve_subset_cone p)
  have h4 : volume (carve q) ≠ ⊤ := vol_ne_top_of_subset_cone (carve_subset_cone q)
  show (volume (cone \ exprInterior {p, q})).toReal + _ =
    (volume (carve p)).toReal + (volume (carve q)).toReal
  rw [carved_pair, ← ENNReal.toReal_add h1 h2, ← ENNReal.toReal_add h3 h4, h]

theorem irv_pair_add_of_not_couple {p q : Point} (h : ¬ Couple p q) :
    irv {p, q} = irv {p} + irv {q} := by
  have h0 : carve p ∩ carve q = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have := irv_pair_add_inter p q
  rw [h0, measure_empty, ENNReal.toReal_zero, add_zero] at this
  exact this

/-- **Coupling is a volume fact.** For places of the slab, they couple iff the overlap of their
carvings has positive volume. -/
theorem couple_iff_vol_pos {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab) :
    Couple p q ↔ 0 < volume (carve p ∩ carve q) := by
  constructor
  · rintro ⟨w, hwp, hwq⟩
    rw [mem_carve] at hwp hwq
    obtain ⟨⟨hw0, hw1, hwx⟩, a⟩ := hwp
    have b := hwq.2
    change inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2) < 0 at a
    change inner ℝ w.1 q.1 + (1 - w.2) * (1 - q.2) < 0 at b
    have hwx' : ‖w.1‖ ≤ 1 - w.2 := hwx
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min (-(inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2)))
        (-(inner ℝ w.1 q.1 + (1 - w.2) * (1 - q.2)))) 1 := ⟨_, rfl⟩
    have hm0 : 0 < m := by
      rw [hm]; exact lt_min (lt_min (by linarith) (by linarith)) one_pos
    have hmA : m ≤ -(inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2)) := by
      rw [hm]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hmB : m ≤ -(inner ℝ w.1 q.1 + (1 - w.2) * (1 - q.2)) := by
      rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hm1 : m ≤ 1 := by rw [hm]; exact min_le_right _ _
    set δ : ℝ := m / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    let z : Point := ((1 / 2 : ℝ) • w.1, (w.2 + 1 - δ) / 2)
    let U : Set Point := carvedCore p ∩ {v : Point | pair (fromA v) (fromA q) < 0}
    have hUo : IsOpen U := by
      refine (carvedCore_isOpen p).inter (isOpen_lt ?_ continuous_const)
      show Continuous fun v : Point => inner ℝ v.1 q.1 + (1 - v.2) * (1 - q.2)
      exact (continuous_fst.inner continuous_const).add
        ((continuous_const.sub continuous_snd).mul continuous_const)
    have hzU : z ∈ U := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · show (0 : ℝ) < (w.2 + 1 - δ) / 2
        linarith
      · show (w.2 + 1 - δ) / 2 < 1
        linarith
      · show ‖(1 / 2 : ℝ) • w.1‖ < 1 - (w.2 + 1 - δ) / 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      · show inner ℝ ((1 / 2 : ℝ) • w.1) p.1 + (1 - (w.2 + 1 - δ) / 2) * (1 - p.2) < 0
        rw [real_inner_smul_left]
        nlinarith [mul_nonneg hδ0.le hp.1]
      · show inner ℝ ((1 / 2 : ℝ) • w.1) q.1 + (1 - (w.2 + 1 - δ) / 2) * (1 - q.2) < 0
        rw [real_inner_smul_left]
        nlinarith [mul_nonneg hδ0.le hq.1]
    have hUsub : U ⊆ carve p ∩ carve q := by
      rintro v ⟨hcore, hvq⟩
      have hv := carvedCore_subset_expr {p} p rfl hcore
      exact ⟨hv, mem_carve.2 ⟨hv.1, hvq⟩⟩
    exact lt_of_lt_of_le (hUo.measure_pos volume ⟨z, hzU⟩) (measure_mono hUsub)
  · intro h
    exact nonempty_of_measure_ne_zero h.ne'

/-- Coupled places carve strictly less together than apart. -/
theorem irv_pair_lt_of_couple {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab) (h : Couple p q) :
    irv {p, q} < irv {p} + irv {q} := by
  have h1 := irv_pair_add_inter p q
  have h2 := (couple_iff_vol_pos hp hq).1 h
  have h3 : 0 < (volume (carve p ∩ carve q)).toReal :=
    ENNReal.toReal_pos h2.ne'
      (vol_ne_top_of_subset_cone (Set.inter_subset_left.trans (carve_subset_cone p)))
  linarith

/-- **Additivity is exactly decoupling** (pair form). -/
theorem irv_pair_add_iff {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab) :
    irv {p, q} = irv {p} + irv {q} ↔ ¬ Couple p q := by
  constructor
  · intro he hc
    have := irv_pair_lt_of_couple hp hq hc
    linarith
  · exact irv_pair_add_of_not_couple

/-! ## 3. Decoupled states: the closed form -/

theorem disjoint_of_no_couple {X Y : Set Point} (h : ∀ p ∈ X, ∀ q ∈ Y, ¬ Couple p q) :
    Disjoint (cone \ exprInterior X) (cone \ exprInterior Y) := by
  rw [Set.disjoint_left]
  intro w hwX hwY
  rw [carved_eq_iUnion, Set.mem_iUnion₂] at hwX hwY
  obtain ⟨p, hp, hwp⟩ := hwX
  obtain ⟨q, hq, hwq⟩ := hwY
  exact h p hp q hq ⟨w, hwp, hwq⟩

theorem irv_union_of_disjoint {X Y : Set Point}
    (h : Disjoint (cone \ exprInterior X) (cone \ exprInterior Y)) :
    irv (X ∪ Y) = irv X + irv Y := by
  unfold irv
  rw [carved_union, measure_union h (carved_measurable Y),
    ENNReal.toReal_add (carved_finite X) (carved_finite Y)]

theorem irv_insert_of_no_couple {p : Point} {X : Set Point} (h : ∀ q ∈ X, ¬ Couple p q) :
    irv (insert p X) = irv {p} + irv X := by
  rw [Set.insert_eq]
  apply irv_union_of_disjoint
  apply disjoint_of_no_couple
  intro p' hp' q hq
  rw [Set.mem_singleton_iff] at hp'
  subst hp'
  exact h q hq

/-- **Decoupled closed form.** If no two distinct places of a finite state couple, the interior
residual is the sum of the one-place residuals. -/
theorem irv_finset_sum (X : Finset Point)
    (h : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → ¬ Couple p q) :
    irv (X : Set Point) = ∑ p ∈ X, irv {p} := by
  have hU : cone \ exprInterior (X : Set Point) = ⋃ p ∈ X, carve p := by
    rw [carved_eq_iUnion]; rfl
  unfold irv
  rw [hU, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum]
    · rfl
    · intro p _; exact carved_finite {p}
  · intro p hp q hq hpq
    show Disjoint (carve p) (carve q)
    rw [Set.disjoint_left]
    intro w hw1 hw2
    exact h p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hpq ⟨w, hw1, hw2⟩
  · intro p _; exact carve_measurable p

/-! ## 4. The coupling test -/

/-- **Separation (Gordan's easy half).** If a nonnegative nonzero combination of the two places,
read from A, lies in the reference cone (continued past the base), they do not couple. -/
theorem not_couple_of_comb {p q : Point} {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hlm : 0 < l + m)
    (hz : ‖l • p.1 + m • q.1‖ ≤ l * (1 - p.2) + m * (1 - q.2)) : ¬ Couple p q := by
  rintro ⟨w, hwp, hwq⟩
  rw [mem_carve] at hwp hwq
  obtain ⟨⟨_, hw1, hwx⟩, a⟩ := hwp
  have b := hwq.2
  change inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2) < 0 at a
  change inner ℝ w.1 q.1 + (1 - w.2) * (1 - q.2) < 0 at b
  have hwx' : ‖w.1‖ ≤ 1 - w.2 := hwx
  have hcomb : l * (inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2)) +
      m * (inner ℝ w.1 q.1 + (1 - w.2) * (1 - q.2)) =
      inner ℝ w.1 (l • p.1 + m • q.1) + (1 - w.2) * (l * (1 - p.2) + m * (1 - q.2)) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hcs : -(‖w.1‖ * ‖l • p.1 + m • q.1‖) ≤ inner ℝ w.1 (l • p.1 + m • q.1) := by
    have := abs_real_inner_le_norm w.1 (l • p.1 + m • q.1)
    linarith [neg_abs_le (inner ℝ w.1 (l • p.1 + m • q.1))]
  have hprod : ‖w.1‖ * ‖l • p.1 + m • q.1‖ ≤
      (1 - w.2) * (l * (1 - p.2) + m * (1 - q.2)) :=
    mul_le_mul hwx' hz (norm_nonneg _) (by linarith)
  have h1 : l * (inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hl a.le
  have h2 : m * (inner ℝ w.1 q.1 + (1 - w.2) * (1 - q.2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm b.le
  rcases eq_or_lt_of_le hl with hl0 | hl0
  · have hm0 : 0 < m := by linarith
    have := mul_neg_of_pos_of_neg hm0 b
    linarith
  · have := mul_neg_of_pos_of_neg hl0 a
    linarith

/-- ADDED name. The Lorentz length of a place read from A: `√(r² − s²)`, with `r` the axis
distance and `s = 1 − h` the depth below A. It is 0 exactly on the surface. -/
def lor (p : Point) : ℝ := Real.sqrt (‖p.1‖ ^ 2 - (1 - p.2) ^ 2)

lemma lor_sq {p : Point} (hp : p ∈ slab) (hpo : 1 - p.2 ≤ ‖p.1‖) :
    lor p ^ 2 = ‖p.1‖ ^ 2 - (1 - p.2) ^ 2 := by
  unfold lor
  rw [Real.sq_sqrt]
  have : 0 ≤ 1 - p.2 := by linarith [hp.2]
  nlinarith

lemma le_of_sq_le_sq' {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- **The Lorentz test (decoupling half).** For places on or beyond the surface:
if `r_p r_q cos Δθ − s_p s_q ≤ −L_p L_q`, they do not couple. -/
theorem not_couple_of_lorentz {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hpo : 1 - p.2 ≤ ‖p.1‖) (hqo : 1 - q.2 ≤ ‖q.1‖)
    (h : lor p * lor q ≤ (1 - p.2) * (1 - q.2) - inner ℝ p.1 q.1) : ¬ Couple p q := by
  have hLp := lor_sq hp hpo
  have hLq := lor_sq hq hqo
  have hlp0 : 0 ≤ lor p := Real.sqrt_nonneg _
  have hlq0 : 0 ≤ lor q := Real.sqrt_nonneg _
  have hsp : 0 ≤ 1 - p.2 := by linarith [hp.2]
  have hsq : 0 ≤ 1 - q.2 := by linarith [hq.2]
  by_cases h0 : lor p + lor q = 0
  · have hl : lor p = 0 := by linarith
    have hn : ‖p.1‖ ≤ 1 - p.2 := by
      apply le_of_sq_le_sq' (norm_nonneg _) hsp
      rw [hl] at hLp; linarith
    exact not_couple_of_mem_cone ⟨hp.1, hp.2, hn⟩
  · have hpos : 0 < lor q + lor p := by
      rcases lt_or_eq_of_le (add_nonneg hlp0 hlq0) with h' | h'
      · linarith
      · exact absurd h'.symm h0
    apply not_couple_of_comb hlq0 hlp0 hpos
    apply le_of_sq_le_sq' (norm_nonneg _) (by positivity)
    have key := mul_le_mul_of_nonneg_left h (mul_nonneg hlp0 hlq0)
    have e1 : ‖lor q • p.1 + lor p • q.1‖ ^ 2 =
        lor q ^ 2 * ‖p.1‖ ^ 2 + 2 * (lor q * lor p) * inner ℝ p.1 q.1 +
          lor p ^ 2 * ‖q.1‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlq0, abs_of_nonneg hlp0]
      ring
    rw [e1]
    have e2 : lor p * lor q * (lor p * lor q) = lor p ^ 2 * lor q ^ 2 := by ring
    rw [hLp, hLq] at e2 ⊢
    nlinarith [key, e2]

/-! ## 5. The poles -/

/-- **Opposite poles never couple.** Places on opposite rays of one horizontal line. -/
theorem not_couple_antipodal {p q : Point} {v : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpv : p.1 = a • v) (hqv : q.1 = (-b) • v) (hp1 : p.2 ≤ 1) (hq1 : q.2 ≤ 1) :
    ¬ Couple p q := by
  rintro ⟨w, hwp, hwq⟩
  have h1 := carve_contralateral hp1 hwp
  have h2 := carve_contralateral hq1 hwq
  rw [hpv, real_inner_smul_right] at h1
  rw [hqv, real_inner_smul_right] at h2
  by_cases hi : 0 ≤ inner ℝ w.1 v
  · exact absurd h1 (not_lt.mpr (mul_nonneg ha hi))
  · push Not at hi
    have : 0 ≤ -b * inner ℝ w.1 v := mul_nonneg_of_nonpos_of_nonpos (by linarith) hi.le
    linarith

/-- **Antipodal additivity.** The interior residuals of opposite-pole places add exactly. -/
theorem irv_add_antipodal {p q : Point} {v : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpv : p.1 = a • v) (hqv : q.1 = (-b) • v) (hp1 : p.2 ≤ 1) (hq1 : q.2 ≤ 1) :
    irv {p, q} = irv {p} + irv {q} :=
  irv_pair_add_of_not_couple (not_couple_antipodal ha hb hpv hqv hp1 hq1)

/-- **Antipodal agents add.** Any two sets of places on opposite rays of one line. -/
theorem irv_add_opposed {X Y : Set Point} {v : Plane}
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ∃ a : ℝ, 0 ≤ a ∧ p.1 = a • v)
    (hY : ∀ q ∈ Y, q.2 ≤ 1 ∧ ∃ b : ℝ, 0 ≤ b ∧ q.1 = (-b) • v) :
    irv (X ∪ Y) = irv X + irv Y := by
  apply irv_union_of_disjoint
  apply disjoint_of_no_couple
  intro p hp q hq
  obtain ⟨hp1, a, ha, hpa⟩ := hX p hp
  obtain ⟨hq1, b, hb, hqb⟩ := hY q hq
  exact not_couple_antipodal ha hb hpa hqb hp1 hq1

/-- **Quarter-turn law.** Two places a quarter-turn apart (on or beyond the surface, off the
axis) couple exactly when `s_p² r_q² + s_q² r_p² < r_p² r_q²`, i.e. `a_p² + a_q² < 1` with
`a = s/r = cos ψ`, i.e. `ψ_p + ψ_q > 90°`. -/
theorem quarter_couple_iff {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hpo : 1 - p.2 ≤ ‖p.1‖) (hqo : 1 - q.2 ≤ ‖q.1‖) (hp0 : 0 < ‖p.1‖) (hq0 : 0 < ‖q.1‖)
    (horth : inner ℝ p.1 q.1 = 0) :
    Couple p q ↔
      (1 - p.2) ^ 2 * ‖q.1‖ ^ 2 + (1 - q.2) ^ 2 * ‖p.1‖ ^ 2 < ‖p.1‖ ^ 2 * ‖q.1‖ ^ 2 := by
  have hsp : 0 ≤ 1 - p.2 := by linarith [hp.2]
  have hsq : 0 ≤ 1 - q.2 := by linarith [hq.2]
  constructor
  · intro hc
    by_contra hn
    push Not at hn
    apply not_couple_of_lorentz hp hq hpo hqo _ hc
    rw [horth, sub_zero]
    have hLp := lor_sq hp hpo
    have hLq := lor_sq hq hqo
    have hl0 : 0 ≤ lor p * lor q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq' hl0 (mul_nonneg hsp hsq)
    rw [mul_pow, mul_pow, hLp, hLq]
    nlinarith
  · intro h
    -- witness at the base level: y = −(c p.1 + c' q.1)
    have hrp2 : 0 < ‖p.1‖ ^ 2 := by positivity
    have hrq2 : 0 < ‖q.1‖ ^ 2 := by positivity
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ‖p.1‖ ^ 2 * ‖q.1‖ ^ 2 -
        ((1 - p.2) ^ 2 * ‖q.1‖ ^ 2 + (1 - q.2) ^ 2 * ‖p.1‖ ^ 2) := ⟨_, rfl⟩
    have hD0 : 0 < D := by rw [hD]; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 * (1 - p.2) + 1) * ‖q.1‖ ^ 2 +
        (2 * (1 - q.2) + 1) * ‖p.1‖ ^ 2 := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = D / (M + D) := ⟨_, rfl⟩
    have hη0 : 0 < η := by rw [hη]; exact div_pos hD0 (by linarith)
    have hη1 : η ≤ 1 := by rw [hη]; exact (div_le_one (by linarith)).2 (by linarith)
    have hηM : η * M ≤ D := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hD0.le hM0]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - p.2 + η) / ‖p.1‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = (1 - q.2 + η) / ‖q.1‖ ^ 2 := ⟨_, rfl⟩
    have hcr : c * ‖p.1‖ ^ 2 = 1 - p.2 + η := by rw [hc]; field_simp
    have hcr' : c' * ‖q.1‖ ^ 2 = 1 - q.2 + η := by rw [hc']; field_simp
    have hqp : inner ℝ q.1 p.1 = 0 := by rw [real_inner_comm]; exact horth
    obtain ⟨y, hy⟩ : ∃ y : Plane, y = -(c • p.1 + c' • q.1) := ⟨_, rfl⟩
    have hyp : inner ℝ y p.1 = -(1 - p.2 + η) := by
      rw [hy, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hqp, mul_zero, add_zero, hcr]
    have hyq : inner ℝ y q.1 = -(1 - q.2 + η) := by
      rw [hy, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, horth, mul_zero, zero_add, hcr']
    have hyn2 : ‖y‖ ^ 2 = c ^ 2 * ‖p.1‖ ^ 2 + c' ^ 2 * ‖q.1‖ ^ 2 := by
      rw [hy, norm_neg, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, horth, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
      ring
    have key : (1 - p.2 + η) ^ 2 * ‖q.1‖ ^ 2 + (1 - q.2 + η) ^ 2 * ‖p.1‖ ^ 2 ≤
        ‖p.1‖ ^ 2 * ‖q.1‖ ^ 2 := by
      have k1 := mul_nonneg (mul_nonneg hη0.le (sub_nonneg.mpr hη1)) hrq2.le
      have k2 := mul_nonneg (mul_nonneg hη0.le (sub_nonneg.mpr hη1)) hrp2.le
      rw [hM] at hηM
      rw [hD] at hηM
      nlinarith [k1, k2, hηM]
    have hmul : (c ^ 2 * ‖p.1‖ ^ 2 + c' ^ 2 * ‖q.1‖ ^ 2) * (‖p.1‖ ^ 2 * ‖q.1‖ ^ 2) =
        (1 - p.2 + η) ^ 2 * ‖q.1‖ ^ 2 + (1 - q.2 + η) ^ 2 * ‖p.1‖ ^ 2 := by
      rw [show (c ^ 2 * ‖p.1‖ ^ 2 + c' ^ 2 * ‖q.1‖ ^ 2) * (‖p.1‖ ^ 2 * ‖q.1‖ ^ 2) =
        (c * ‖p.1‖ ^ 2) ^ 2 * ‖q.1‖ ^ 2 + (c' * ‖q.1‖ ^ 2) ^ 2 * ‖p.1‖ ^ 2 by ring, hcr, hcr']
    have hyle : ‖y‖ ^ 2 ≤ 1 := by
      rw [hyn2]
      have hP : 0 < ‖p.1‖ ^ 2 * ‖q.1‖ ^ 2 := mul_pos hrp2 hrq2
      have : (c ^ 2 * ‖p.1‖ ^ 2 + c' ^ 2 * ‖q.1‖ ^ 2) * (‖p.1‖ ^ 2 * ‖q.1‖ ^ 2) ≤
          1 * (‖p.1‖ ^ 2 * ‖q.1‖ ^ 2) := by rw [hmul, one_mul]; exact key
      exact le_of_mul_le_mul_right this hP
    have hy1 : ‖y‖ ≤ 1 := le_of_sq_le_sq' (norm_nonneg _) zero_le_one (by rw [one_pow]; exact hyle)
    have hwc : ((y, (0 : ℝ)) : Point) ∈ cone := by
      refine ⟨le_refl _, zero_le_one, ?_⟩
      show ‖y‖ ≤ 1 - 0
      linarith
    refine ⟨(y, 0), mem_carve.2 ⟨hwc, ?_⟩, mem_carve.2 ⟨hwc, ?_⟩⟩
    · show inner ℝ y p.1 + (1 - 0) * (1 - p.2) < 0
      rw [hyp]; linarith
    · show inner ℝ y q.1 + (1 - 0) * (1 - q.2) < 0
      rw [hyq]; linarith

/-- **The √2 threshold.** At a quarter-turn, with the same ratio `k = axisDist / (1 − h)` for both
places (equal relative departure `ρ = k − 1`), they couple exactly when `k² > 2`, i.e. when the
axis distance exceeds √2 × the cone radius at that height. -/
theorem quarter_couple_iff_ratio {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hsp : 0 < 1 - p.2) (hsq : 0 < 1 - q.2) {k : ℝ} (hk : 1 ≤ k)
    (hrp : ‖p.1‖ = k * (1 - p.2)) (hrq : ‖q.1‖ = k * (1 - q.2))
    (horth : inner ℝ p.1 q.1 = 0) :
    Couple p q ↔ 2 < k ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hp0 : 0 < ‖p.1‖ := by rw [hrp]; positivity
  have hq0 : 0 < ‖q.1‖ := by rw [hrq]; positivity
  have hpo : 1 - p.2 ≤ ‖p.1‖ := by rw [hrp]; nlinarith
  have hqo : 1 - q.2 ≤ ‖q.1‖ := by rw [hrq]; nlinarith
  rw [quarter_couple_iff hp hq hpo hqo hp0 hq0 horth, hrp, hrq]
  have hP : 0 < k ^ 2 * (1 - p.2) ^ 2 * (1 - q.2) ^ 2 := by positivity
  have e1 : (1 - p.2) ^ 2 * (k * (1 - q.2)) ^ 2 + (1 - q.2) ^ 2 * (k * (1 - p.2)) ^ 2 =
      2 * (k ^ 2 * (1 - p.2) ^ 2 * (1 - q.2) ^ 2) := by ring
  have e2 : (k * (1 - p.2)) ^ 2 * (k * (1 - q.2)) ^ 2 =
      k ^ 2 * (k ^ 2 * (1 - p.2) ^ 2 * (1 - q.2) ^ 2) := by ring
  rw [e1, e2]
  exact ⟨fun h => lt_of_mul_lt_mul_right h hP.le, fun h => mul_lt_mul_of_pos_right h hP⟩

/-- ADDED name. A place lies in the √2 band: in the slab, on or beyond the surface, and with axis
distance at most √2 × the cone radius at its height. -/
def InBand (p : Point) : Prop :=
  p ∈ slab ∧ 1 - p.2 ≤ ‖p.1‖ ∧ ‖p.1‖ ^ 2 ≤ 2 * (1 - p.2) ^ 2

/-- Inside the band, places a quarter-turn apart never couple. -/
theorem not_couple_quarter_band {p q : Point} (hp : InBand p) (hq : InBand q)
    (horth : inner ℝ p.1 q.1 = 0) : ¬ Couple p q := by
  obtain ⟨hps, hpo, hpb⟩ := hp
  obtain ⟨hqs, hqo, hqb⟩ := hq
  have hsp : 0 ≤ 1 - p.2 := by linarith [hps.2]
  have hsq : 0 ≤ 1 - q.2 := by linarith [hqs.2]
  apply not_couple_of_lorentz hps hqs hpo hqo
  rw [horth, sub_zero]
  have hLp := lor_sq hps hpo
  have hLq := lor_sq hqs hqo
  have hl0 : 0 ≤ lor p * lor q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq' hl0 (mul_nonneg hsp hsq)
  rw [mul_pow, mul_pow, hLp, hLq]
  have a1 : 0 ≤ ‖p.1‖ ^ 2 - (1 - p.2) ^ 2 := by nlinarith
  have a2 : 0 ≤ ‖q.1‖ ^ 2 - (1 - q.2) ^ 2 := by nlinarith
  have b1 : ‖p.1‖ ^ 2 - (1 - p.2) ^ 2 ≤ (1 - p.2) ^ 2 := by linarith
  have b2 : ‖q.1‖ ^ 2 - (1 - q.2) ^ 2 ≤ (1 - q.2) ^ 2 := by linarith
  exact mul_le_mul b1 b2 a2 (sq_nonneg _)

/-- **Four-pole decomposition.** Places on the four pole directions (two orthogonal lines, both
rays of each), all inside the √2 band: the interior residual is the sum of the four pole terms. -/
theorem irv_four_poles {e e' : Plane} (hee : inner ℝ e e' = 0)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {pG pO pL pI : Point}
    (hG : pG.1 = a • e) (hL : pL.1 = (-b) • e) (hO : pO.1 = c • e') (hI : pI.1 = (-d) • e')
    (bG : InBand pG) (bO : InBand pO) (bL : InBand pL) (bI : InBand pI) :
    irv {pG, pO, pL, pI} = irv {pG} + irv {pO} + irv {pL} + irv {pI} := by
  have orth : ∀ {x y : Plane} {s t : ℝ}, x = s • e → y = t • e' → inner ℝ x y = 0 := by
    intro x y s t hx hy
    rw [hx, hy, real_inner_smul_left, real_inner_smul_right, hee]; ring
  have hGO : ¬ Couple pG pO := not_couple_quarter_band bG bO (orth hG hO)
  have hGI : ¬ Couple pG pI := not_couple_quarter_band bG bI (orth hG hI)
  have hLO : ¬ Couple pO pL := by
    rw [couple_symm]; exact not_couple_quarter_band bL bO (orth hL hO)
  have hLI : ¬ Couple pL pI := not_couple_quarter_band bL bI (orth hL hI)
  have hGL : ¬ Couple pG pL := not_couple_antipodal ha hb hG hL bG.1.2 bL.1.2
  have hOI : ¬ Couple pO pI := not_couple_antipodal hc hd hO hI bO.1.2 bI.1.2
  have s3 : irv {pL, pI} = irv {pL} + irv {pI} := irv_pair_add_of_not_couple hLI
  have s2 : irv {pO, pL, pI} = irv {pO} + irv {pL, pI} := by
    apply irv_insert_of_no_couple
    rintro q (rfl | rfl)
    · exact hLO
    · exact hOI
  have s1 : irv {pG, pO, pL, pI} = irv {pG} + irv {pO, pL, pI} := by
    apply irv_insert_of_no_couple
    rintro q (rfl | rfl | rfl)
    · exact hGO
    · exact hGL
    · exact hGI
  rw [s1, s2, s3]; ring

/-! ## 5b. The full coupling law (the converse half) -/

/-- Partial-overlap regime: if `B² < L_p² L_q²` (with `B = s_p s_q − ⟨x_p, x_q⟩`), the two places
couple. The witness is built from the inverse Gram matrix of the two horizontal positions. -/
lemma couple_of_partial {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hE : ((1 - p.2) * (1 - q.2) - inner ℝ p.1 q.1) ^ 2 <
      (‖p.1‖ ^ 2 - (1 - p.2) ^ 2) * (‖q.1‖ ^ 2 - (1 - q.2) ^ 2)) : Couple p q := by
  obtain ⟨r, hr⟩ : ∃ r, r = ‖p.1‖ := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = ‖q.1‖ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - p.2 := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = 1 - q.2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = inner ℝ p.1 q.1 := ⟨_, rfl⟩
  rw [← hr, ← hr', ← hs, ← hs', ← hg] at hE
  have hs0 : 0 ≤ s := by rw [hs]; linarith [hp.2]
  have hs0' : 0 ≤ s' := by rw [hs']; linarith [hq.2]
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  have hr0' : 0 ≤ r' := by rw [hr']; exact norm_nonneg _
  have hcs : |g| ≤ r * r' := by rw [hg, hr, hr']; exact abs_real_inner_le_norm _ _
  have hg1 : g ≤ r * r' := le_of_abs_le hcs
  have hg2 : -(r * r') ≤ g := neg_le_of_abs_le hcs
  obtain ⟨E, hE'⟩ : ∃ E, E = (r ^ 2 - s ^ 2) * (r' ^ 2 - s' ^ 2) - (s * s' - g) ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE']; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = r ^ 2 * r' ^ 2 - g ^ 2 := ⟨_, rfl⟩
  have hDE : E ≤ D := by
    rw [hE', hD]
    nlinarith [mul_le_mul_of_nonneg_right hg1 (mul_nonneg hs0 hs0'), sq_nonneg (r * s' - r' * s)]
  have hD0 : 0 < D := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * r' ^ 2 * s + r' ^ 2 + 2 * (r * r') * (s + s' + 1) +
      2 * r ^ 2 * s' + r ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = E / (M + E) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact div_pos hE0 (by linarith)
  have hη1 : η ≤ 1 := by rw [hη]; exact (div_le_one (by linarith)).2 (by linarith)
  have hηM : η * M ≤ E := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hE0.le hM0]
  have hN : r' ^ 2 * (s + η) ^ 2 - 2 * g * (s + η) * (s' + η) + r ^ 2 * (s' + η) ^ 2 ≤ D := by
    have k1 := mul_nonneg (mul_nonneg hη0.le (sub_nonneg.mpr hη1)) (sq_nonneg r')
    have k2 := mul_nonneg (mul_nonneg hη0.le (sub_nonneg.mpr hη1)) (sq_nonneg r)
    have k3 := mul_nonneg (mul_nonneg hη0.le (by linarith : 0 ≤ r * r' + g))
      (by linarith : 0 ≤ s + s' + η)
    have k4 := mul_nonneg (mul_nonneg hη0.le (sub_nonneg.mpr hη1)) (mul_nonneg hr0 hr0')
    rw [hM, hE'] at hηM
    rw [hD]
    nlinarith [k1, k2, k3, k4, hηM]
  obtain ⟨c, hc⟩ : ∃ c, c = (r' ^ 2 * (s + η) - g * (s' + η)) / D := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = (r ^ 2 * (s' + η) - g * (s + η)) / D := ⟨_, rfl⟩
  have hcD : c * D = r' ^ 2 * (s + η) - g * (s' + η) := by
    rw [hc]; exact div_mul_cancel₀ _ hD0.ne'
  have hcD' : c' * D = r ^ 2 * (s' + η) - g * (s + η) := by
    rw [hc']; exact div_mul_cancel₀ _ hD0.ne'
  have e1 : c * r ^ 2 + c' * g = s + η := by
    have : (c * r ^ 2 + c' * g) * D = (s + η) * D := by
      rw [show (c * r ^ 2 + c' * g) * D = (c * D) * r ^ 2 + (c' * D) * g by ring, hcD, hcD', hD]
      ring
    exact mul_right_cancel₀ hD0.ne' this
  have e2 : c * g + c' * r' ^ 2 = s' + η := by
    have : (c * g + c' * r' ^ 2) * D = (s' + η) * D := by
      rw [show (c * g + c' * r' ^ 2) * D = (c * D) * g + (c' * D) * r' ^ 2 by ring, hcD, hcD', hD]
      ring
    exact mul_right_cancel₀ hD0.ne' this
  have e3 : (c ^ 2 * r ^ 2 + 2 * (c * c') * g + c' ^ 2 * r' ^ 2) * (D * D) =
      D * (r' ^ 2 * (s + η) ^ 2 - 2 * g * (s + η) * (s' + η) + r ^ 2 * (s' + η) ^ 2) := by
    rw [show (c ^ 2 * r ^ 2 + 2 * (c * c') * g + c' ^ 2 * r' ^ 2) * (D * D) =
      (c * D) ^ 2 * r ^ 2 + 2 * ((c * D) * (c' * D)) * g + (c' * D) ^ 2 * r' ^ 2 by ring,
      hcD, hcD']
    rw [hD]; ring
  have hq1 : c ^ 2 * r ^ 2 + 2 * (c * c') * g + c' ^ 2 * r' ^ 2 ≤ 1 := by
    have hDD : 0 < D * D := mul_pos hD0 hD0
    have : (c ^ 2 * r ^ 2 + 2 * (c * c') * g + c' ^ 2 * r' ^ 2) * (D * D) ≤ 1 * (D * D) := by
      rw [e3, one_mul]
      exact mul_le_mul_of_nonneg_left hN hD0.le
    exact le_of_mul_le_mul_right this hDD
  obtain ⟨z, hz⟩ : ∃ z : Plane, z = c • p.1 + c' • q.1 := ⟨_, rfl⟩
  have hzp : inner ℝ z p.1 = s + η := by
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm, ← hr, ← hg, e1]
  have hzq : inner ℝ z q.1 = s' + η := by
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← hr', ← hg, e2]
  have hzn : ‖z‖ ^ 2 = c ^ 2 * r ^ 2 + 2 * (c * c') * g + c' ^ 2 * r' ^ 2 := by
    rw [hz, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ← hr, ← hr', ← hg]
    ring
  have hz1 : ‖-z‖ ≤ 1 := by
    rw [norm_neg]
    exact le_of_sq_le_sq' (norm_nonneg _) zero_le_one (by rw [hzn, one_pow]; exact hq1)
  have hwc : ((-z, (0 : ℝ)) : Point) ∈ cone := by
    refine ⟨le_refl _, zero_le_one, ?_⟩
    show ‖-z‖ ≤ 1 - 0
    linarith
  refine ⟨(-z, 0), mem_carve.2 ⟨hwc, ?_⟩, mem_carve.2 ⟨hwc, ?_⟩⟩
  · show inner ℝ (-z) p.1 + (1 - 0) * (1 - p.2) < 0
    rw [inner_neg_left, hzp, ← hs]; linarith
  · show inner ℝ (-z) q.1 + (1 - 0) * (1 - q.2) < 0
    rw [inner_neg_left, hzq, ← hs']; linarith

/-- Nested regime: if `B ≤ −L_p L_q` and `a_p ≤ a_q` (p's arc is the wider one), the two couple:
the place at the base opposite `q`'s direction is opposed by both. -/
lemma couple_of_nested {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hpo : 1 - p.2 < ‖p.1‖) (hqo : 1 - q.2 < ‖q.1‖)
    (hB : (1 - p.2) * (1 - q.2) - inner ℝ p.1 q.1 ≤ -(lor p * lor q))
    (hord : (1 - p.2) * ‖q.1‖ ≤ (1 - q.2) * ‖p.1‖) : Couple p q := by
  have hs : 0 ≤ 1 - p.2 := by linarith [hp.2]
  have hs' : 0 ≤ 1 - q.2 := by linarith [hq.2]
  have hr' : 0 < ‖q.1‖ := by linarith
  have hLp := lor_sq hp hpo.le
  have hLq := lor_sq hq hqo.le
  have hlp0 : 0 ≤ lor p := Real.sqrt_nonneg _
  have hlq0 : 0 ≤ lor q := Real.sqrt_nonneg _
  have hbr : 0 < ‖p.1‖ ^ 2 * ‖q.1‖ + ‖p.1‖ ^ 2 * (1 - q.2) - 2 * (1 - p.2) ^ 2 * ‖q.1‖ := by
    have h1 : (1 - p.2) ^ 2 * ‖q.1‖ < ‖p.1‖ ^ 2 * ‖q.1‖ := by
      have : (1 - p.2) ^ 2 < ‖p.1‖ ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_right this hr'
    have h2 : (1 - p.2) ^ 2 * ‖q.1‖ ≤ ‖p.1‖ ^ 2 * (1 - q.2) := by
      have a1 : (1 - p.2) * ((1 - p.2) * ‖q.1‖) ≤ (1 - p.2) * ((1 - q.2) * ‖p.1‖) :=
        mul_le_mul_of_nonneg_left hord hs
      have a2 : (1 - p.2) * ((1 - q.2) * ‖p.1‖) ≤ ‖p.1‖ * ((1 - q.2) * ‖p.1‖) :=
        mul_le_mul_of_nonneg_right hpo.le (mul_nonneg hs' (norm_nonneg _))
      nlinarith
    linarith
  have hsq : ((1 - p.2) * (‖q.1‖ - (1 - q.2))) ^ 2 < (lor p * lor q) ^ 2 := by
    rw [mul_pow (lor p), hLp, hLq]
    have hd : 0 < ‖q.1‖ - (1 - q.2) := by linarith
    have e : (‖p.1‖ ^ 2 - (1 - p.2) ^ 2) * (‖q.1‖ ^ 2 - (1 - q.2) ^ 2) -
        ((1 - p.2) * (‖q.1‖ - (1 - q.2))) ^ 2 = (‖q.1‖ - (1 - q.2)) *
          (‖p.1‖ ^ 2 * ‖q.1‖ + ‖p.1‖ ^ 2 * (1 - q.2) - 2 * (1 - p.2) ^ 2 * ‖q.1‖) := by ring
    nlinarith [mul_pos hd hbr]
  have hLL : (1 - p.2) * (‖q.1‖ - (1 - q.2)) < lor p * lor q := by
    have h0 : 0 ≤ lor p * lor q := mul_nonneg hlp0 hlq0
    nlinarith
  have hg : (1 - p.2) * ‖q.1‖ < inner ℝ p.1 q.1 := by linarith
  obtain ⟨y, hy⟩ : ∃ y : Plane, y = (-(‖q.1‖⁻¹)) • q.1 := ⟨_, rfl⟩
  have hyn : ‖y‖ = 1 := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hr'),
      inv_mul_cancel₀ hr'.ne']
  have hwc : ((y, (0 : ℝ)) : Point) ∈ cone := by
    refine ⟨le_refl _, zero_le_one, ?_⟩
    show ‖y‖ ≤ 1 - 0
    rw [hyn]; norm_num
  refine ⟨(y, 0), mem_carve.2 ⟨hwc, ?_⟩, mem_carve.2 ⟨hwc, ?_⟩⟩
  · show inner ℝ y p.1 + (1 - 0) * (1 - p.2) < 0
    rw [hy, real_inner_smul_left, real_inner_comm]
    have h1 := mul_lt_mul_of_pos_right hg (inv_pos.mpr hr')
    have h2 : (1 - p.2) * ‖q.1‖ * ‖q.1‖⁻¹ = 1 - p.2 := by field_simp
    rw [h2] at h1
    linarith
  · show inner ℝ y q.1 + (1 - 0) * (1 - q.2) < 0
    rw [hy, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h3 : ‖q.1‖⁻¹ * ‖q.1‖ ^ 2 = ‖q.1‖ := by field_simp
    have h4 : -(‖q.1‖⁻¹) * ‖q.1‖ ^ 2 = -‖q.1‖ := by rw [neg_mul, h3]
    rw [h4]; linarith

/-- **The coupling law, converse half.** Two places strictly beyond the surface couple whenever
`s_p s_q − ⟨x_p, x_q⟩ < L_p L_q`. -/
theorem couple_of_lorentz {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hpo : 1 - p.2 < ‖p.1‖) (hqo : 1 - q.2 < ‖q.1‖)
    (h : (1 - p.2) * (1 - q.2) - inner ℝ p.1 q.1 < lor p * lor q) : Couple p q := by
  have hl0 : 0 ≤ lor p * lor q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hB : -(lor p * lor q) < (1 - p.2) * (1 - q.2) - inner ℝ p.1 q.1
  · apply couple_of_partial hp hq
    rw [← lor_sq hp hpo.le, ← lor_sq hq hqo.le, ← mul_pow]
    nlinarith
  · push Not at hB
    rcases le_total ((1 - p.2) * ‖q.1‖) ((1 - q.2) * ‖p.1‖) with hord | hord
    · exact couple_of_nested hp hq hpo hqo hB hord
    · rw [couple_symm]
      apply couple_of_nested hq hp hqo hpo _ hord
      rw [real_inner_comm]
      nlinarith [hB]

/-- **The coupling law (D01).** For places strictly beyond the surface, inside the slab:
they couple exactly when `r_p r_q cos Δθ − s_p s_q > −L_p L_q`, i.e. (in angles, with
`a = s/r = cos ψ` and `L = r sin ψ`) exactly when `Δθ < ψ_p + ψ_q`. -/
theorem couple_iff_lorentz {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hpo : 1 - p.2 < ‖p.1‖) (hqo : 1 - q.2 < ‖q.1‖) :
    Couple p q ↔ (1 - p.2) * (1 - q.2) - inner ℝ p.1 q.1 < lor p * lor q := by
  constructor
  · intro hc
    by_contra hn
    push Not at hn
    exact not_couple_of_lorentz hp hq hpo.le hqo.le hn hc
  · exact couple_of_lorentz hp hq hpo hqo

/-- **Additivity law (D01), exact form.** For two places strictly beyond the surface, the
interior residuals add exactly iff `r_p r_q cos Δθ − s_p s_q ≤ −L_p L_q`. -/
theorem irv_pair_add_iff_lorentz {p q : Point} (hp : p ∈ slab) (hq : q ∈ slab)
    (hpo : 1 - p.2 < ‖p.1‖) (hqo : 1 - q.2 < ‖q.1‖) :
    irv {p, q} = irv {p} + irv {q} ↔
      lor p * lor q ≤ (1 - p.2) * (1 - q.2) - inner ℝ p.1 q.1 := by
  rw [irv_pair_add_iff hp hq, couple_iff_lorentz hp hq hpo hqo, not_lt]

/-! ## 5c. Rim reduction: joint opposition is decided on the base circle -/

/-- **Rim reduction.** A family of places (none above A) jointly opposes some place of the cone
exactly when it jointly opposes some point of the base rim `{‖u‖ = 1, h = 0}`. So every question
of joint carving (coupling, triple overlaps, the nerve of the carvings) is a question about arcs
on one circle. -/
theorem joint_carve_iff_rim (X : Set Point) (hX : ∀ p ∈ X, p.2 ≤ 1) :
    (∃ w ∈ cone, ∀ p ∈ X, pair (fromA w) (fromA p) < 0) ↔
      (∃ u : Plane, ‖u‖ = 1 ∧ ∀ p ∈ X, pair (fromA ((u, 0) : Point)) (fromA p) < 0) := by
  constructor
  · rintro ⟨w, ⟨hw0, hw1, hwx⟩, hall⟩
    have hwx' : ‖w.1‖ ≤ 1 - w.2 := hwx
    by_cases hz : w.1 = 0
    · refine ⟨e0, norm_e0, fun p hp => ?_⟩
      have h := hall p hp
      change inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2) < 0 at h
      rw [hz, inner_zero_left, zero_add] at h
      have := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr (hX p hp))
      linarith
    · have hn : 0 < ‖w.1‖ := norm_pos_iff.mpr hz
      refine ⟨‖w.1‖⁻¹ • w.1, ?_, fun p hp => ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      · have h := hall p hp
        change inner ℝ w.1 p.1 + (1 - w.2) * (1 - p.2) < 0 at h
        show inner ℝ (‖w.1‖⁻¹ • w.1) p.1 + (1 - 0) * (1 - p.2) < 0
        rw [real_inner_smul_left]
        have hsp : 0 ≤ 1 - p.2 := sub_nonneg.mpr (hX p hp)
        have h1 : inner ℝ w.1 p.1 + ‖w.1‖ * (1 - p.2) < 0 := by
          have := mul_le_mul_of_nonneg_right hwx' hsp
          linarith
        have h2 : ‖w.1‖⁻¹ * (inner ℝ w.1 p.1 + ‖w.1‖ * (1 - p.2)) < 0 :=
          mul_neg_of_pos_of_neg (inv_pos.mpr hn) h1
        have h3 : ‖w.1‖⁻¹ * (inner ℝ w.1 p.1 + ‖w.1‖ * (1 - p.2)) =
            ‖w.1‖⁻¹ * inner ℝ w.1 p.1 + (1 - 0) * (1 - p.2) := by
          field_simp
          ring
        linarith
  · rintro ⟨u, hu, hall⟩
    refine ⟨(u, 0), ⟨le_refl _, zero_le_one, ?_⟩, hall⟩
    show ‖u‖ ≤ 1 - 0
    rw [hu]; norm_num

/-- Coupling in rim form: two places couple iff some point of the base rim is opposed by both. -/
theorem couple_iff_rim {p q : Point} (hp : p.2 ≤ 1) (hq : q.2 ≤ 1) :
    Couple p q ↔ ∃ u : Plane, ‖u‖ = 1 ∧ pair (fromA ((u, 0) : Point)) (fromA p) < 0 ∧
      pair (fromA ((u, 0) : Point)) (fromA q) < 0 := by
  have key := joint_carve_iff_rim {p, q} (by
    rintro x (rfl | rfl)
    · exact hp
    · exact hq)
  constructor
  · rintro ⟨w, hwp, hwq⟩
    rw [mem_carve] at hwp hwq
    obtain ⟨u, hu, hall⟩ := key.1 ⟨w, hwp.1, by
      rintro x (rfl | rfl)
      · exact hwp.2
      · exact hwq.2⟩
    exact ⟨u, hu, hall p (Or.inl rfl), hall q (Or.inr rfl)⟩
  · rintro ⟨u, hu, h1, h2⟩
    have hc : ((u, 0) : Point) ∈ cone := ⟨le_refl _, zero_le_one, by
      show ‖u‖ ≤ 1 - 0
      rw [hu]; norm_num⟩
    exact ⟨(u, 0), mem_carve.2 ⟨hc, h1⟩, mem_carve.2 ⟨hc, h2⟩⟩

/-! ## 6. Masking -/

/-- ADDED word. `p` is masked by `q`: everything `p` carves, `q` carves. -/
def Masked (p q : Point) : Prop := carve p ⊆ carve q

/-- The ruled certificate gives masking: a place whose direction at A lies in the closed cone of
directions spanned by `q` and the cone is masked by `q`. -/
theorem masked_of_mem_Cdir {p q : Point} (h : p ∈ Cdir {q}) : Masked p q := by
  intro w hw
  have hI : exprInterior {q} ⊆ exprInterior {p} :=
    interior_certificate (Set.singleton_subset_iff.mpr h)
  exact ⟨hw.1, fun hwq => hw.2 (hI hwq)⟩

/-- A masked place changes nothing in the interior residual. -/
theorem irv_masked {p q : Point} (h : Masked p q) : irv {p, q} = irv {q} := by
  unfold irv
  rw [carved_pair, Set.union_eq_right.mpr h]
  rfl

/-- **Masked motion is invisible to the interior.** Any two positions inside one mask give the
same interior residual. -/
theorem irv_masked_motion {p p' q : Point} (h : Masked p q) (h' : Masked p' q) :
    irv {p, q} = irv {p', q} := by
  rw [irv_masked h, irv_masked h']

/-! ## 7. The opposition chart, pointwise -/

/-- **The chart.** For a cone place below A and an off-axis place `p`: `q` is not opposed by `p`
exactly when its flat reading `x_q / s_q` satisfies `⟨u, n_p⟩ ≥ −a_p` (`a_p = s_p / r_p`). -/
theorem chart_iff {q p : Point} (hq1 : q.2 < 1) (hp0 : 0 < ‖p.1‖) :
    0 ≤ pair (fromA q) (fromA p) ↔
      -((1 - p.2) / ‖p.1‖) ≤ inner ℝ ((1 - q.2)⁻¹ • q.1) (‖p.1‖⁻¹ • p.1) := by
  have hs : 0 < 1 - q.2 := by linarith
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) ↔ _
  rw [real_inner_smul_left, real_inner_smul_right]
  have key : (1 - p.2) / ‖p.1‖ + (1 - q.2)⁻¹ * (‖p.1‖⁻¹ * inner ℝ q.1 p.1) =
      (inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)) / ((1 - q.2) * ‖p.1‖) := by
    field_simp
    try ring
  rw [neg_le_iff_add_nonneg', key, le_div_iff₀ (by positivity), zero_mul]

/-! ## 8. Models (non-vacuity) -/

/-- The second unit vector of the plane (the output pole's direction, as a label only). -/
def e1 : Plane := EuclideanSpace.single 1 1

lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]

lemma inner_e0_e1 : inner ℝ e0 e1 = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]

def mG : Point := ((6 / 5 : ℝ) • e0, 0)
def mL : Point := ((-(6 / 5 : ℝ)) • e0, 0)
def mO : Point := ((6 / 5 : ℝ) • e1, 0)
def mI : Point := ((-(6 / 5 : ℝ)) • e1, 0)

lemma inBand_of {p : Point} (h2 : p.2 = 0) (hn : ‖p.1‖ = 6 / 5) : InBand p := by
  refine ⟨⟨by rw [h2], by rw [h2]; norm_num⟩, by rw [h2, hn]; norm_num, by rw [h2, hn]; norm_num⟩

lemma irv_pos_of_out {p : Point} (hp : p ∈ slab) (hout : 1 - p.2 < ‖p.1‖) : 0 < irv {p} := by
  apply ENNReal.toReal_pos _ (carved_finite {p})
  rw [Ne, irvVol_zero_iff {p} (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact hp)]
  intro h
  have hc := h (Set.mem_singleton p)
  exact absurd hc.2.2 (not_le.mpr hout)

/-- **Model (non-vacuous four-pole decomposition).** Four places at the base level, axis distance
6/5 (inside the √2 band), on the four pole directions: each carves a positive volume and the
interior residual is exactly the sum of the four. -/
theorem model_four_poles :
    irv {mG, mO, mL, mI} = irv {mG} + irv {mO} + irv {mL} + irv {mI} ∧
      0 < irv {mG} ∧ 0 < irv {mO} ∧ 0 < irv {mL} ∧ 0 < irv {mI} := by
  have nG : ‖mG.1‖ = 6 / 5 := by
    show ‖(6 / 5 : ℝ) • e0‖ = 6 / 5
    rw [norm_smul, norm_e0, Real.norm_eq_abs]; norm_num
  have nL : ‖mL.1‖ = 6 / 5 := by
    show ‖(-(6 / 5 : ℝ)) • e0‖ = 6 / 5
    rw [norm_smul, norm_e0, Real.norm_eq_abs]; norm_num
  have nO : ‖mO.1‖ = 6 / 5 := by
    show ‖(6 / 5 : ℝ) • e1‖ = 6 / 5
    rw [norm_smul, norm_e1, Real.norm_eq_abs]; norm_num
  have nI : ‖mI.1‖ = 6 / 5 := by
    show ‖(-(6 / 5 : ℝ)) • e1‖ = 6 / 5
    rw [norm_smul, norm_e1, Real.norm_eq_abs]; norm_num
  have bG := inBand_of (p := mG) rfl nG
  have bL := inBand_of (p := mL) rfl nL
  have bO := inBand_of (p := mO) rfl nO
  have bI := inBand_of (p := mI) rfl nI
  refine ⟨irv_four_poles inner_e0_e1 (a := 6 / 5) (b := 6 / 5) (c := 6 / 5) (d := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl bG bO bL bI,
    ?_, ?_, ?_, ?_⟩
  · exact irv_pos_of_out bG.1 (by rw [nG]; show (1 : ℝ) - 0 < 6 / 5; norm_num)
  · exact irv_pos_of_out bO.1 (by rw [nO]; show (1 : ℝ) - 0 < 6 / 5; norm_num)
  · exact irv_pos_of_out bL.1 (by rw [nL]; show (1 : ℝ) - 0 < 6 / 5; norm_num)
  · exact irv_pos_of_out bI.1 (by rw [nI]; show (1 : ℝ) - 0 < 6 / 5; norm_num)

def nG : Point := ((2 : ℝ) • e0, 0)
def nO : Point := ((2 : ℝ) • e1, 0)

/-- **Model (beyond the band).** Two base-level places a quarter-turn apart at axis distance 2
(ratio 2 > √2) couple, and their interior residuals are strictly sub-additive. -/
theorem model_coupled : Couple nG nO ∧ irv {nG, nO} < irv {nG} + irv {nO} := by
  have hs : nG ∈ slab := ⟨le_refl (0 : ℝ), zero_le_one⟩
  have hs' : nO ∈ slab := ⟨le_refl (0 : ℝ), zero_le_one⟩
  have hc : Couple nG nO := by
    rw [quarter_couple_iff_ratio hs hs' (by show (0 : ℝ) < 1 - 0; norm_num)
      (by show (0 : ℝ) < 1 - 0; norm_num) (k := 2) (by norm_num)]
    · norm_num
    · show ‖(2 : ℝ) • e0‖ = 2 * (1 - 0)
      rw [norm_smul, norm_e0, Real.norm_eq_abs]; norm_num
    · show ‖(2 : ℝ) • e1‖ = 2 * (1 - 0)
      rw [norm_smul, norm_e1, Real.norm_eq_abs]; norm_num
    · show inner ℝ ((2 : ℝ) • e0) ((2 : ℝ) • e1) = 0
      rw [real_inner_smul_left, real_inner_smul_right, inner_e0_e1]; ring
  exact ⟨hc, irv_pair_lt_of_couple hs hs' hc⟩

end

end Obelisk.Deep2.G3

#print axioms Obelisk.Deep2.G3.irv_pair_add_inter
#print axioms Obelisk.Deep2.G3.couple_iff_vol_pos
#print axioms Obelisk.Deep2.G3.irv_pair_add_iff
#print axioms Obelisk.Deep2.G3.irv_finset_sum
#print axioms Obelisk.Deep2.G3.not_couple_of_comb
#print axioms Obelisk.Deep2.G3.not_couple_of_lorentz
#print axioms Obelisk.Deep2.G3.carve_contralateral
#print axioms Obelisk.Deep2.G3.not_couple_antipodal
#print axioms Obelisk.Deep2.G3.irv_add_antipodal
#print axioms Obelisk.Deep2.G3.irv_add_opposed
#print axioms Obelisk.Deep2.G3.quarter_couple_iff
#print axioms Obelisk.Deep2.G3.quarter_couple_iff_ratio
#print axioms Obelisk.Deep2.G3.not_couple_quarter_band
#print axioms Obelisk.Deep2.G3.irv_four_poles
#print axioms Obelisk.Deep2.G3.couple_of_lorentz
#print axioms Obelisk.Deep2.G3.couple_iff_lorentz
#print axioms Obelisk.Deep2.G3.irv_pair_add_iff_lorentz
#print axioms Obelisk.Deep2.G3.joint_carve_iff_rim
#print axioms Obelisk.Deep2.G3.couple_iff_rim
#print axioms Obelisk.Deep2.G3.masked_of_mem_Cdir
#print axioms Obelisk.Deep2.G3.irv_masked
#print axioms Obelisk.Deep2.G3.irv_masked_motion
#print axioms Obelisk.Deep2.G3.chart_iff
#print axioms Obelisk.Deep2.G3.carved_mono
#print axioms Obelisk.Deep2.G3.model_four_poles
#print axioms Obelisk.Deep2.G3.model_coupled
