import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 3, cluster D10: the polar state space and the exchange law.
# PROPOSED, NOT Obelisk theory.

Dossier: `deep-pass-2/W3/D10.md`. Every definition below is a research candidate. Nothing here is
a ruling, selects a drawing rule (§12, S50), a normalization (S45), a driving law (S27) or a
measurement method, and nothing computes A (S41).

ADDED items, as they appear:
* ADDED candidate drawing rule: `polarDrawn X := dualIn (exprInterior X)` (the polar state space
  S#), and its closure-operator form `polarCl` (so pass-1's `drawn`/`gapOf` apply to it).
* ADDED (admissibility): finitely many expressions, every one strictly below A's level (`p.2 < 1`).
* ADDED names: `polarDrawn`, `polarFun`, `polarCl`, `gapPolar`, `polarSpace`, `probe`.
* The exchange law `irv_le_two_gapPolar` and the sharp reverse law `gapPolar_le_sq_mul_irv` are
  STATED and NOT PROVED here (`sorry`); their paper proofs are in the dossier. Every consequence
  below takes them as explicit hypotheses, so no consequence depends on `sorry`.
-/

namespace Obelisk.Deep2.G1

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

variable {Ct Ex : Type*}

/-! ## 1. The polar drawing and its basic shape -/

/-- **ADDED candidate drawing rule (not selected; §12, S50).** The polar state space S#: every
place between the base and A's level that no place of the ruled interior I(σ) opposes. -/
def polarDrawn (X : Set Point) : Set Point := dualIn (exprInterior X)

theorem polarDrawn_subset_slab (X : Set Point) : polarDrawn X ⊆ slab :=
  fun _ hq => ⟨hq.1, hq.2.1⟩

theorem polarDrawn_isClosed (X : Set Point) : IsClosed (polarDrawn X) := dualIn_isClosed _

theorem mem_polarDrawn {X : Set Point} {q : Point} :
    q ∈ polarDrawn X ↔ q ∈ slab ∧ ∀ r ∈ exprInterior X, 0 ≤ pair (fromA r) (fromA q) := by
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨⟨h0, h1⟩, fun r hr => by rw [pair_comm]; exact h r hr⟩
  · rintro ⟨⟨h0, h1⟩, h⟩
    exact ⟨h0, h1, fun r hr => by rw [pair_comm]; exact h r hr⟩

/-- The dual interior of any region is convex (an intersection of the slab with half-spaces). -/
theorem convex_dualIn (C : Set Point) : Convex ℝ (dualIn C) := by
  intro x hx y hy a b ha hb hab
  have hs := convex_slab (show x ∈ slab from ⟨hx.1, hx.2.1⟩) (show y ∈ slab from ⟨hy.1, hy.2.1⟩)
    ha hb hab
  refine ⟨hs.1, hs.2, fun p hp => ?_⟩
  rw [pair_comm, pair_fromA_comb p x y a b hab, pair_comm (fromA p) (fromA x),
    pair_comm (fromA p) (fromA y)]
  exact add_nonneg (mul_nonneg ha (hx.2.2 p hp)) (mul_nonneg hb (hy.2.2 p hp))

theorem polarDrawn_convex (X : Set Point) : Convex ℝ (polarDrawn X) := convex_dualIn _

/-! ## 2. The Galois pair: the polar drawing is the widest drawing that carves no more -/

/-- **Galois connection.** A region of the slab lies inside the polar drawing exactly when no place
of it opposes the ruled interior. -/
theorem subset_polarDrawn_iff {X S : Set Point} (hS : S ⊆ slab) :
    S ⊆ polarDrawn X ↔ exprInterior X ⊆ dualIn S := by
  constructor
  · intro h r hr
    exact ⟨hr.1.1, hr.1.2.1, fun p hp => (mem_polarDrawn.1 (h hp)).2 r hr⟩
  · intro h p hp
    exact mem_polarDrawn.2 ⟨hS hp, fun r hr => (h hr).2.2 p hp⟩

/-- The polar drawing contains the cone and every expression place (A5, A6). -/
theorem cone_union_subset_polarDrawn {X : Set Point} (hX : X ⊆ slab) :
    cone ∪ X ⊆ polarDrawn X :=
  (subset_polarDrawn_iff (Set.union_subset (fun _ hp => ⟨hp.1, hp.2.1⟩) hX)).2
    (exprInterior_eq_dualIn X).subset

/-- **The two layers determine each other.** The dual interior of the polar drawing is exactly the
ruled interior I(σ): `I = dualIn S#` and `S# = dualIn I`. -/
theorem dualIn_polarDrawn {X : Set Point} (hX : X ⊆ slab) :
    dualIn (polarDrawn X) = exprInterior X :=
  le_antisymm (dualIn_le_exprInterior X _ (cone_union_subset_polarDrawn hX))
    ((subset_polarDrawn_iff (polarDrawn_subset_slab X)).1 le_rfl)

/-- **Maximality.** Every region of the slab that leaves the ruled interior unopposed lies inside
the polar drawing. -/
theorem polarDrawn_maximal {X S : Set Point} (hS : S ⊆ slab) (hI : exprInterior X ⊆ dualIn S) :
    S ⊆ polarDrawn X :=
  (subset_polarDrawn_iff hS).2 hI

/-- **Characterization.** Among regions of the slab containing the cone and the expressions, those
whose dual interior is exactly the ruled interior are exactly those inside the polar drawing. -/
theorem faithful_iff {X S : Set Point} (hS : S ⊆ slab) (hc : cone ∪ X ⊆ S) :
    dualIn S = exprInterior X ↔ S ⊆ polarDrawn X := by
  rw [subset_polarDrawn_iff hS]
  constructor
  · intro h; exact h.symm.le
  · intro h; exact le_antisymm (dualIn_le_exprInterior X S hc) h

/-- The hull drawing lies inside the polar drawing. -/
theorem hull_subset_polarDrawn {X : Set Point} (hX : X ⊆ slab) :
    drawn (convexHull ℝ) X ⊆ polarDrawn X := by
  apply polarDrawn_maximal
  · show convexHull ℝ (X ∪ cone) ⊆ slab
    exact convexHull_min (Set.union_subset hX (fun q hq => ⟨hq.1, hq.2.1⟩)) convex_slab
  · exact (dualIn_drawn_hull X).symm.le

/-- shadow ⊆ hull ⊆ polar. -/
theorem shadow_subset_polarDrawn {X : Set Point} (hX : X ⊆ slab) :
    drawn shadowCl X ⊆ polarDrawn X :=
  (shadow_sub_hull X).trans (hull_subset_polarDrawn hX)

/-! ## 3. The polar drawing is pass-1's direction closure cut at the slab -/

/-- **S# = Cdir(σ) ∩ slab.** The polar drawing is the closed cone of directions at A spanned by
the cone and the expressions (pass-1 W5), cut between the base and A's level. -/
theorem polarDrawn_eq_Cdir (X : Set Point) : polarDrawn X = Cdir X ∩ slab := by
  ext q
  rw [mem_polarDrawn, Set.mem_inter_iff, mem_Cdir]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨fun r hr => ?_, hs⟩
    have hd : fromA r ∈ dual (trunc 1) := by
      intro t ht
      have hp : ((t.1, 1 - t.2) : Point) ∈ cone := by
        have t2 := nonneg_of_mem_roundCone one_pos ht.1
        rw [mem_cone_iff_roundCone]
        refine ⟨?_, by linarith [ht.2], by linarith⟩
        have : (1 : ℝ) - (1 - t.2) = t.2 := by ring
        simp only [this]; exact ht.1
      have := hr _ (Or.inl hp)
      have e : fromA ((t.1, 1 - t.2) : Point) = t := by
        simp only [fromA]; ext <;> simp
      rwa [e] at this
    rw [dual_trunc 1 one_pos, div_one] at hd
    have hn : ‖r.1‖ ≤ 1 - r.2 := by
      have := hd; simp only [roundCone, Set.mem_ofPred_eq, fromA, one_mul] at this; exact this
    rcases eq_or_lt_of_le (le_trans (norm_nonneg _) hn) with h0 | hpos
    · have hr1 : r.1 = 0 := norm_le_zero_iff.mp (by linarith)
      show 0 ≤ inner ℝ r.1 q.1 + (1 - r.2) * (1 - q.2)
      rw [hr1, inner_zero_left, ← h0]; simp
    · let r' : Point := ((1 / (1 - r.2)) • r.1, 0)
      have hfr : fromA r' = (1 / (1 - r.2)) • fromA r := by
        refine Prod.ext ?_ ?_
        · simp [r', fromA]
        · simp only [r', fromA, Prod.smul_snd, smul_eq_mul, sub_zero]
          field_simp
      have hr'c : r' ∈ cone := by
        refine ⟨le_refl 0, zero_le_one, ?_⟩
        show ‖(1 / (1 - r.2)) • r.1‖ ≤ 1 - 0
        rw [norm_smul, Real.norm_of_nonneg (by positivity), sub_zero]
        rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]
        exact hn
      have hr'I : r' ∈ exprInterior X := by
        refine ⟨hr'c, fun p hp => ?_⟩
        rw [hfr, pair_smul_left]
        exact mul_nonneg (by positivity) (hr p (Or.inr hp))
      have key := h r' hr'I
      rw [hfr, pair_smul_left] at key
      exact le_of_mul_le_mul_left (by rw [mul_zero]; exact key) (by positivity)
  · rintro ⟨hC, hs⟩
    refine ⟨hs, fun r hr => hC r ?_⟩
    rintro x (hx | hx)
    · exact cone_accepts hr.1 hx
    · exact hr.2 x hx

/-! ## 4. The polar drawing as a closure-type drawing rule (so pass-1's machinery applies) -/

/-- ADDED. The polar closure of a set of places: the set itself, plus its direction closure cut at
the slab. -/
def polarFun (Y : Set Point) : Set Point := Y ∪ (Cdir Y ∩ slab)

/-- ADDED. `polarCl` is a closure operator. -/
def polarCl : ClosureOperator (Set Point) :=
  ClosureOperator.mk₂ polarFun
    (fun _ => Set.subset_union_left)
    (by
      intro X Y hXY
      have hC : Cdir X ⊆ Cdir Y := by
        apply (Cdir.le_closure_iff).1
        intro p hp
        rcases hXY hp with h | h
        · exact Cdir.le_closure Y h
        · exact h.1
      exact Set.union_subset hXY (fun p hp => Or.inr ⟨hC hp.1, hp.2⟩))

theorem polarCl_apply (Y : Set Point) : polarCl Y = polarFun Y := rfl

/-- The state space drawn by `polarCl` around places of the slab is the polar drawing. -/
theorem drawn_polarCl {X : Set Point} (hX : X ⊆ slab) : drawn polarCl X = polarDrawn X := by
  show (X ∪ cone) ∪ (Cdir (X ∪ cone) ∩ slab) = polarDrawn X
  rw [Cdir_union_cone, ← polarDrawn_eq_Cdir]
  apply Set.union_eq_right.mpr
  intro p hp
  have hps : p ∈ slab := by
    rcases hp with h | h
    · exact hX h
    · exact ⟨h.1, h.2.1⟩
  rw [polarDrawn_eq_Cdir]
  refine ⟨?_, hps⟩
  have := Cdir.le_closure (X ∪ cone) hp
  rwa [Cdir_union_cone] at this

/-- **The polar drawing respects dominance along rays** (it is in pass-1's class `DomResp`), so
every conditional pass-1 theorem stated for that class holds for it. -/
theorem polarCl_domResp : DomResp polarCl := by
  intro p q h0 h1 h
  have hc := cdir_domResp p q h0 h1 h
  show p ∈ ({q} ∪ cone) ∪ (Cdir ({q} ∪ cone) ∩ slab)
  exact Or.inr ⟨hc, h0, h1⟩

/-- ADDED name. The gap under the polar drawing. -/
def gapPolar (X : Set Point) : ℝ := gapOf polarCl X

theorem gapPolar_eq {X : Set Point} (hX : X ⊆ slab) :
    gapPolar X = (volume (polarDrawn X)).toReal - π / 3 := by
  unfold gapPolar gapOf; rw [drawn_polarCl hX]

/-- **The polar drawing reads only directions at A.** Two states with the same ruled interior have the
same polar drawing; in particular sliding one expression along its line through A changes nothing. -/
theorem polarDrawn_congr {X Y : Set Point} (h : exprInterior X = exprInterior Y) :
    polarDrawn X = polarDrawn Y := by unfold polarDrawn; rw [h]

theorem polarDrawn_ray (p p' : Point) {c : ℝ} (hc : 0 < c) (h : fromA p' = c • fromA p) :
    polarDrawn {p'} = polarDrawn {p} :=
  polarDrawn_congr (exprInterior_ray p p' hc h)

/-! ## 5. Admissibility (A5-A8): exactly when no expression sits at A's level -/

/-- ADDED name. A probe place on the base: horizontal offset `c • v`, height 0. -/
def probe (c : ℝ) (v : Plane) : Point := (c • v, 0)

lemma pair_probe (c : ℝ) (v : Plane) (p : Point) :
    pair (fromA (probe c v)) (fromA p) = c * inner ℝ v p.1 + (1 - p.2) := by
  simp only [pair, fromA, probe, real_inner_smul_left]; ring

/-- **Below A's level the polar drawing is bounded.** With finitely many places, each strictly
below A's level, the polar drawing lies in a vertical tube. -/
theorem polarDrawn_subset_tube {X : Set Point} (hX : X.Finite) (hbelow : ∀ p ∈ X, p.2 < 1) :
    ∃ R, 0 ≤ R ∧ polarDrawn X ⊆ tube R := by
  obtain ⟨M, hM⟩ := (hX.image (fun p : Point => ‖p.1‖ / (1 - p.2))).bddAbove
  have hK1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  have hKpos : (0 : ℝ) < max M 1 := by linarith
  refine ⟨max M 1, hKpos.le, fun q hq => ?_⟩
  have hqs := polarDrawn_subset_slab X hq
  refine ⟨hqs.1, hqs.2, ?_⟩
  by_contra hlt
  push_neg at hlt
  have hq0 : 0 < ‖q.1‖ := lt_trans hKpos hlt
  set K := max M 1 with hKdef
  set c : ℝ := -(1 / (K * ‖q.1‖)) with hcdef
  have hcneg : c ≤ 0 := by rw [hcdef]; have : 0 < K * ‖q.1‖ := by positivity
                           exact neg_nonpos.mpr (by positivity)
  have hcabs : |c| * ‖q.1‖ = 1 / K := by
    rw [hcdef, abs_neg, abs_of_pos (by positivity)]; field_simp
  have hrc : probe c q.1 ∈ cone := by
    refine ⟨le_refl 0, zero_le_one, ?_⟩
    show ‖c • q.1‖ ≤ 1 - 0
    rw [norm_smul, Real.norm_eq_abs, hcabs, sub_zero, div_le_one hKpos]; exact hK1
  have hrI : probe c q.1 ∈ exprInterior X := by
    refine ⟨hrc, fun p hp => ?_⟩
    rw [pair_probe]
    have hp1 := hbelow p hp
    have hratio : ‖p.1‖ / (1 - p.2) ≤ K := le_trans (hM ⟨p, hp, rfl⟩) (le_max_left _ _)
    have hpn : ‖p.1‖ ≤ K * (1 - p.2) := by
      rw [div_le_iff₀ (by linarith)] at hratio; linarith
    have hin : inner ℝ q.1 p.1 ≤ ‖q.1‖ * ‖p.1‖ := real_inner_le_norm _ _
    have h1 : c * (‖q.1‖ * ‖p.1‖) ≤ c * inner ℝ q.1 p.1 := mul_le_mul_of_nonpos_left hin hcneg
    have h2 : c * (‖q.1‖ * ‖p.1‖) = -(‖p.1‖ / K) := by
      rw [hcdef]; field_simp
    have h3 : ‖p.1‖ / K ≤ 1 - p.2 := by rw [div_le_iff₀ hKpos]; linarith
    linarith
  have key := (mem_polarDrawn.1 hq).2 _ hrI
  rw [pair_probe, real_inner_self_eq_norm_sq] at key
  have h2 : c * ‖q.1‖ ^ 2 = -(‖q.1‖ / K) := by rw [hcdef]; field_simp
  rw [h2] at key
  have h3 : ‖q.1‖ ≤ K * (1 - q.2) := by
    have : ‖q.1‖ / K ≤ 1 - q.2 := by linarith
    rwa [div_le_iff₀ hKpos, mul_comm] at this
  have h4 : K * (1 - q.2) ≤ K := by nlinarith [hqs.1]
  linarith

theorem polarDrawn_volume_ne_top {X : Set Point} (hX : X.Finite) (hbelow : ∀ p ∈ X, p.2 < 1) :
    volume (polarDrawn X) ≠ ⊤ := by
  obtain ⟨R, hR, hsub⟩ := polarDrawn_subset_tube hX hbelow
  exact ne_top_of_le_ne_top (volume_tube_ne_top R hR) (measure_mono hsub)

/-- **The polar drawing is an admissible state space (A5-A8)** for finitely many places in the slab,
each strictly below A's level. -/
def polarSpace (X : Set Point) (hX : X.Finite) (hpl : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 < 1) :
    StateSpace where
  carrier := polarDrawn X
  measurable := (polarDrawn_isClosed X).measurableSet
  cone_subset := fun _ hp =>
    cone_union_subset_polarDrawn (fun p hp => ⟨(hpl p hp).1, (hpl p hp).2.le⟩) (Or.inl hp)
  slab := fun _ hp => polarDrawn_subset_slab X hp
  finite := polarDrawn_volume_ne_top hX (fun p hp => (hpl p hp).2)

theorem polarSpace_gap (X : Set Point) (hX : X.Finite) (hpl : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 < 1) :
    (polarSpace X hX hpl).residualVolume = gapPolar X := by
  rw [gapPolar_eq (fun p hp => ⟨(hpl p hp).1, (hpl p hp).2.le⟩)]; rfl

/-- **At A's level the polar drawing is unbounded.** One expression at A's level with positive axis
distance makes the polar drawing contain infinitely many disjoint translates of the cone, so its
volume is infinite and A8 fails. -/
theorem polarDrawn_volume_top_of_level {X : Set Point} {p : Point} (hp : p ∈ X) (hp1 : p.2 = 1)
    (hpx : p.1 ≠ 0) : volume (polarDrawn X) = ⊤ := by
  set u : Plane := (1 / ‖p.1‖) • p.1 with hudef
  have hpn : 0 < ‖p.1‖ := norm_pos_iff.mpr hpx
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  let w : ℕ → Plane := fun k => -(((3 : ℝ) * k) • u)
  let f : ℕ → Point → Point := fun k => Prod.map (fun x : Plane => w k + x) id
  let T : ℕ → Set Point := fun k => f k ⁻¹' cone
  have hmp : ∀ k, MeasurePreserving (f k) volume volume := fun k =>
    (measurePreserving_add_left (volume : Measure Plane) (w k)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have memT : ∀ k q, q ∈ T k ↔
      (0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ‖q.1 - ((3 : ℝ) * k) • u‖ ≤ 1 - q.2) := by
    intro k q
    show (0 ≤ q.2 ∧ q.2 ≤ 1 ∧ ‖w k + q.1‖ ≤ 1 - q.2) ↔ _
    rw [show w k + q.1 = q.1 - ((3 : ℝ) * k) • u from neg_add_eq_sub _ _]
  have hT : ∀ k, T k ⊆ polarDrawn X := by
    intro k q hq
    obtain ⟨h0, h1, hx⟩ := (memT k q).1 hq
    refine mem_polarDrawn.2 ⟨⟨h0, h1⟩, fun r hr => ?_⟩
    obtain ⟨⟨_, hr1, hrx⟩, hall⟩ := hr
    have hpr : 0 ≤ inner ℝ r.1 p.1 := by
      have := hall p hp
      change 0 ≤ inner ℝ r.1 p.1 + (1 - r.2) * (1 - p.2) at this
      rw [hp1] at this; simpa using this
    have hru : 0 ≤ inner ℝ r.1 u := by
      rw [hudef, real_inner_smul_right]; exact mul_nonneg (by positivity) hpr
    show 0 ≤ inner ℝ r.1 q.1 + (1 - r.2) * (1 - q.2)
    have split : inner ℝ r.1 q.1 =
        inner ℝ r.1 (q.1 - ((3 : ℝ) * k) • u) + ((3 : ℝ) * k) * inner ℝ r.1 u := by
      rw [inner_sub_right, real_inner_smul_right]; ring
    have hcs := neg_abs_le (inner ℝ r.1 (q.1 - ((3 : ℝ) * k) • u))
    have hcs2 := abs_real_inner_le_norm r.1 (q.1 - ((3 : ℝ) * k) • u)
    have hprod : ‖r.1‖ * ‖q.1 - ((3 : ℝ) * k) • u‖ ≤ (1 - r.2) * (1 - q.2) :=
      mul_le_mul hrx hx (norm_nonneg _) (by linarith [norm_nonneg r.1])
    have hk : 0 ≤ ((3 : ℝ) * k) * inner ℝ r.1 u := mul_nonneg (by positivity) hru
    linarith
  have hmeas : ∀ k, MeasurableSet (T k) := fun k =>
    (hmp k).measurable cone_isClosed.measurableSet
  have hvol : ∀ k, volume (T k) = volume cone := fun k =>
    (hmp k).measure_preimage cone_isClosed.measurableSet.nullMeasurableSet
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro q hqj hqk
    obtain ⟨hj0, _, hjx⟩ := (memT j q).1 hqj
    obtain ⟨hk0, _, hkx⟩ := (memT k q).1 hqk
    have a1 : ‖q.1 - ((3 : ℝ) * j) • u‖ ≤ 1 := by linarith
    have a2 : ‖q.1 - ((3 : ℝ) * k) • u‖ ≤ 1 := by linarith
    have hdiff : ((3 : ℝ) * k - (3 : ℝ) * j) • u =
        (q.1 - ((3 : ℝ) * j) • u) - (q.1 - ((3 : ℝ) * k) • u) := by
      rw [sub_smul]; abel
    have hn : ‖((3 : ℝ) * k - (3 : ℝ) * j) • u‖ ≤ 2 := by
      rw [hdiff]; linarith [norm_sub_le (q.1 - ((3 : ℝ) * j) • u) (q.1 - ((3 : ℝ) * k) • u)]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hn
    have : (1 : ℝ) ≤ |(k : ℝ) - j| := by
      rcases lt_or_gt_of_ne hjk with h | h
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
    have e : |(3 : ℝ) * k - 3 * j| = 3 * |(k : ℝ) - j| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [e] at hn
    linarith
  have hU : volume (⋃ k, T k) = ⊤ := by
    rw [measure_iUnion hdisj hmeas]
    simp only [hvol, volume_cone]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp [Real.pi_pos])
  exact top_le_iff.mp (hU ▸ measure_mono (Set.iUnion_subset hT))

/-! ## 6. Zero sets under the polar drawing -/

/-- P3 for the polar drawing: no gap beyond the cone exactly when every place is in the cone. -/
theorem polar_P3 {X : Set Point} (hX : X ⊆ slab) :
    volume (polarDrawn X \ cone) = 0 ↔ X ⊆ cone := by
  constructor
  · intro h
    apply (hull_P3 X).1
    exact measure_mono_null (Set.sdiff_subset_sdiff_left (hull_subset_polarDrawn hX)) h
  · intro h
    have e : polarDrawn X = cone := by
      unfold polarDrawn; rw [exprInterior_eq_cone_of_subset h, dualIn_cone]
    rw [e, Set.sdiff_self, measure_empty]

theorem polarDrawn_eq_cone {X : Set Point} (h : X ⊆ cone) : polarDrawn X = cone := by
  unfold polarDrawn; rw [exprInterior_eq_cone_of_subset h, dualIn_cone]

lemma placesOf_below (P : Placement Ct Ex) (S : Set Ex) (hb : ∀ e ∈ S, (P.place e).height < 1) :
    ∀ p ∈ placesOf P S, p.2 < 1 := by
  rintro _ ⟨e, he, rfl⟩; exact hb e he

theorem polar_volume_placesOf (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite)
    (hb : ∀ e ∈ S, (P.place e).height < 1) :
    volume (drawn polarCl (placesOf P S)) ≠ ⊤ := by
  rw [drawn_polarCl (fun p hp => slab_placesOf P S p hp)]
  exact polarDrawn_volume_ne_top (placesOf_finite P hS) (placesOf_below P S hb)

/-- **Zero sets agree under the polar drawing** (finitely many expressions below A's level):
gap# = 0 ⇔ IRV = 0 ⇔ every departure is 0. -/
theorem zero_sets_agree_polar (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite)
    (hb : ∀ e ∈ S, (P.place e).height < 1) :
    (gapPolar (placesOf P S) = 0 ↔ irv (placesOf P S) = 0) ∧
    (irv (placesOf P S) = 0 ↔ ∀ e ∈ S, (P.place e).departure = 0) := by
  have hsl : placesOf P S ⊆ slab := fun p hp => slab_placesOf P S p hp
  have hP3 : volume (drawn polarCl (placesOf P S) \ cone) = 0 ↔ placesOf P S ⊆ cone := by
    rw [drawn_polarCl hsl]; exact polar_P3 hsl
  refine ⟨?_, irv_eq_zero_iff P S⟩
  exact (gap_eq_zero_iff_of_P3 polarCl P S (polar_volume_placesOf P S hS hb) hP3).trans
    (irv_eq_zero_iff P S).symm

/-! ## 7. Pass-1's conditional laws hold for the polar drawing (it is dominance-respecting) -/

/-- The gap under the polar drawing obeys the two routes (falling). -/
theorem polar_two_routes (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (hS₁ : S₁.Finite)
    (hb₁ : ∀ e ∈ S₁, (P.place e).height < 1)
    (h : gapPolar (placesOf P S₁) < gapPolar (placesOf P S₀)) :
    (∃ c, Ceased P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Inward P S₀ S₁ c) :=
  two_routes polarCl polarCl_domResp P S₀ S₁ (polar_volume_placesOf P S₁ hS₁ hb₁) h

/-! ## 8. The exchange law and the sharp reverse law: STATED, NOT PROVED IN LEAN -/

/-- **The exchange law (paper proof in D10.md §4.2; NOT proved in Lean).** Under the polar drawing,
with finitely many places each below A's level, the interior residual is at most twice the gap. -/
theorem irv_le_two_gapPolar (X : Set Point) (hX : X.Finite)
    (hpl : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 < 1) : irv X ≤ 2 * gapPolar X := by
  sorry

/-- **The sharp reverse law (paper proof in D10.md §4.3; NOT proved in Lean).** If every place's
axis distance is at most `H` times the cone radius at its height (`H = 1 + ρ_max`), then
gap# ≤ H² · IRV, with equality for the uniformly dilated front. -/
theorem gapPolar_le_sq_mul_irv (X : Set Point) (hX : X.Finite)
    (hpl : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 < 1) {H : ℝ} (hH : 1 ≤ H)
    (hreach : ∀ p ∈ X, ‖p.1‖ ≤ H * (1 - p.2)) : gapPolar X ≤ H ^ 2 * irv X := by
  sorry

/-! ## 9. What records certify, given the two laws as hypotheses (no `sorry` used) -/

/-- **Record bracket.** A sample of the state's places carves no more than the state, and the state
carves at most twice the (polar) gap. -/
theorem record_bracket {Y X : Set Point} (hY : Y ⊆ X) (hE : irv X ≤ 2 * gapPolar X) :
    irv Y ≤ irv X ∧ irv X ≤ 2 * gapPolar X :=
  ⟨irv_le_of_subset (exprInterior_anti hY), hE⟩

/-- **A self-contradicting record.** If the sampled places carve more than twice the recorded gap,
the recorded gap is not the polar gap of the state (or the exchange law's premises fail). -/
theorem record_inconsistent {Y X : Set Point} (hY : Y ⊆ X) (hE : irv X ≤ 2 * gapPolar X)
    {g : ℝ} (hbad : 2 * g < irv Y) : g ≠ gapPolar X := by
  rintro rfl
  have := record_bracket hY hE
  linarith [this.1, this.2]

/-- **Gap ratio certifies the interior's direction.** -/
theorem irv_lt_of_gap_ratio {X₀ X₁ : Set Point} {k : ℝ}
    (hE₀ : irv X₀ ≤ 2 * gapPolar X₀) (hR₁ : k * gapPolar X₁ ≤ irv X₁)
    (h : 2 * gapPolar X₀ < k * gapPolar X₁) : irv X₀ < irv X₁ := by linarith

/-- **Gap ratio certifies a content event.** If the end gap exceeds `2/k` times the start gap
(`k = 1/H²` from the reverse law at the end record), some content appeared or moved out. -/
theorem growth_of_gap_ratio (P : Placement Ct Ex) (S₀ S₁ : Set Ex) {k : ℝ}
    (hE₀ : irv (placesOf P S₀) ≤ 2 * gapPolar (placesOf P S₀))
    (hR₁ : k * gapPolar (placesOf P S₁) ≤ irv (placesOf P S₁))
    (h : 2 * gapPolar (placesOf P S₀) < k * gapPolar (placesOf P S₁)) : GrowthEvent P S₀ S₁ :=
  interior_growth_routes P S₀ S₁ (irv_lt_of_gap_ratio hE₀ hR₁ h)

/-- **A start sample and an end gap certify a shrink event**, possibly among unsampled contents. -/
theorem shrink_of_sample (P : Placement Ct Ex) {S₀ S₁ T₀ : Set Ex} (hT : T₀ ⊆ S₀)
    (hE₁ : irv (placesOf P S₁) ≤ 2 * gapPolar (placesOf P S₁))
    (h : 2 * gapPolar (placesOf P S₁) < irv (placesOf P T₀)) : ShrinkEvent P S₀ S₁ := by
  have hmono : irv (placesOf P T₀) ≤ irv (placesOf P S₀) :=
    irv_le_of_subset (exprInterior_anti (Set.image_mono hT))
  exact interior_two_routes P S₀ S₁ (by linarith)

/-- **Opposite movement is mixed and size-limited.** Under the polar drawing, if the gap rises while
the interior residual falls, the window has a growth event and a shrink event (pass-1 W13, now for
S#), and the end gap is at most `2/k` times the start gap. -/
theorem opposite_needs_mixed_and_near_ratio (P : Placement Ct Ex) (S₀ S₁ : Set Ex)
    (hS₀ : S₀.Finite) (hS₁ : S₁.Finite)
    (hb₀ : ∀ e ∈ S₀, (P.place e).height < 1) (hb₁ : ∀ e ∈ S₁, (P.place e).height < 1) {k : ℝ}
    (hE₀ : irv (placesOf P S₀) ≤ 2 * gapPolar (placesOf P S₀))
    (hR₁ : k * gapPolar (placesOf P S₁) ≤ irv (placesOf P S₁))
    (hopp : gapPolar (placesOf P S₀) < gapPolar (placesOf P S₁) ∧
      irv (placesOf P S₁) < irv (placesOf P S₀)) :
    GrowthEvent P S₀ S₁ ∧ ShrinkEvent P S₀ S₁ ∧
      k * gapPolar (placesOf P S₁) ≤ 2 * gapPolar (placesOf P S₀) := by
  have hm := residuals_oppose_needs_mixed polarCl polarCl_domResp P S₀ S₁
    (polar_volume_placesOf P S₀ hS₀ hb₀) (polar_volume_placesOf P S₁ hS₁ hb₁) (Or.inl hopp)
  exact ⟨hm.1, hm.2, by linarith [hopp.2]⟩

/-! ## 10. Satisfiability models (non-vacuity) -/

/-- **Model S (surface).** Places in the cone: the polar drawing is the cone; both residuals are 0. -/
theorem model_polar_surface {X : Set Point} (h : X ⊆ cone) :
    polarDrawn X = cone ∧ gapPolar X = 0 ∧ irv X = 0 := by
  have hsl : X ⊆ slab := fun p hp => ⟨(h hp).1, (h hp).2.1⟩
  refine ⟨polarDrawn_eq_cone h, ?_, ?_⟩
  · rw [gapPolar_eq hsl, polarDrawn_eq_cone h, volume_cone,
      ENNReal.toReal_ofReal (by positivity)]; ring
  · unfold irv; rw [exprInterior_eq_cone_of_subset h, Set.sdiff_self, measure_empty]; rfl

/-- **Model D (one departing expression at the base, pass-1's place A: height 0, axis distance 2,
departure 1).** The polar drawing is an admissible state space; the polar gap and the interior
residual are both strictly positive; the hull gap is no larger than the polar gap. -/
theorem model_polar_departing :
    volume (polarDrawn (placesOf MA Set.univ)) ≠ ⊤ ∧
    0 < gapPolar (placesOf MA Set.univ) ∧ 0 < irv (placesOf MA Set.univ) ∧
    gapOf (convexHull ℝ) (placesOf MA Set.univ) ≤ gapPolar (placesOf MA Set.univ) := by
  have hb : ∀ e ∈ (Set.univ : Set Unit), (MA.place e).height < 1 := fun _ _ => by
    show plA.height < 1; norm_num [plA]
  have hsl : placesOf MA Set.univ ⊆ slab := fun p hp => slab_placesOf MA _ p hp
  have hfin := polarDrawn_volume_ne_top (placesOf_finite MA Set.finite_univ)
    (placesOf_below MA _ hb)
  have hdep : ∃ e ∈ (Set.univ : Set Unit), 0 < (MA.place e).departure :=
    ⟨(), Set.mem_univ _, by show (0 : ℝ) < plA.departure; rw [plA_dep]; norm_num⟩
  have hgap : 0 < gapPolar (placesOf MA Set.univ) := by
    have hP3 : volume (drawn polarCl (placesOf MA Set.univ) \ cone) = 0 ↔
        placesOf MA Set.univ ⊆ cone := by rw [drawn_polarCl hsl]; exact polar_P3 hsl
    exact (gap_pos_iff_of_P3 polarCl MA _ (polar_volume_placesOf MA _ Set.finite_univ hb)
      hP3).2 hdep
  refine ⟨hfin, hgap, (irv_pos_iff MA _).2 hdep, ?_⟩
  unfold gapPolar gapOf
  rw [drawn_polarCl hsl]
  have := ENNReal.toReal_mono hfin (measure_mono (hull_subset_polarDrawn hsl))
  linarith

/-- **Model L (one expression at A's level).** The place at height 1, axis distance 1: the polar
drawing has infinite volume, so it is not an admissible state space there (A8). -/
theorem model_polar_level :
    volume (polarDrawn ({((EuclideanSpace.single 0 1 : Plane), (1 : ℝ))} : Set Point)) = ⊤ :=
  polarDrawn_volume_top_of_level (Set.mem_singleton _) rfl (by
    intro h
    have := congrArg (fun v : Plane => v 0) h
    simp at this)

end

end Obelisk.Deep2.G1

#print axioms Obelisk.Deep2.G1.polarDrawn_eq_Cdir
#print axioms Obelisk.Deep2.G1.dualIn_polarDrawn
#print axioms Obelisk.Deep2.G1.polarDrawn_maximal
#print axioms Obelisk.Deep2.G1.faithful_iff
#print axioms Obelisk.Deep2.G1.hull_subset_polarDrawn
#print axioms Obelisk.Deep2.G1.polarCl_domResp
#print axioms Obelisk.Deep2.G1.polarDrawn_ray
#print axioms Obelisk.Deep2.G1.polarDrawn_subset_tube
#print axioms Obelisk.Deep2.G1.polarSpace_gap
#print axioms Obelisk.Deep2.G1.polarDrawn_volume_top_of_level
#print axioms Obelisk.Deep2.G1.zero_sets_agree_polar
#print axioms Obelisk.Deep2.G1.polar_two_routes
#print axioms Obelisk.Deep2.G1.irv_le_two_gapPolar
#print axioms Obelisk.Deep2.G1.gapPolar_le_sq_mul_irv
#print axioms Obelisk.Deep2.G1.record_bracket
#print axioms Obelisk.Deep2.G1.record_inconsistent
#print axioms Obelisk.Deep2.G1.growth_of_gap_ratio
#print axioms Obelisk.Deep2.G1.shrink_of_sample
#print axioms Obelisk.Deep2.G1.opposite_needs_mixed_and_near_ratio
#print axioms Obelisk.Deep2.G1.model_polar_surface
#print axioms Obelisk.Deep2.G1.model_polar_departing
#print axioms Obelisk.Deep2.G1.model_polar_level
