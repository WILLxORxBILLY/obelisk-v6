import Obelisk.Deep.Breakthrough

/-!
# Deep pass 2, wave 5: Breakthrough2. PROPOSED research, NOT Obelisk theory.

Status: PROPOSED — not Obelisk theory until Will says yes.
Part A: verbatim copy of Deep2/G1.lean (finalist D10), minus its two `sorry` statements (their
        section-8 heading is replaced by a note) and its `#print axioms` lines.
Part B: verbatim copy of Deep2/G4.lean (finalist D04), minus its `#print axioms` lines.
Part C: verbatim copy of Deep2/G8.lean (finalist D03, the full-carving leg), minus its
        `#print axioms` lines.
Part D: the wave-5 composite ("A's level is the one switch").
The three files are copied because they have no built `.olean` and `lake build` is not allowed; no
existing file is edited. This file contains no `sorry`.
-/

/-! # PART A (copy of G1.lean) -/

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

/-! ## 8. (Breakthrough2 note, replacing G1's section 8: G1's two `sorry` statements are not
restated in Part A. The sharp reverse law is PROVED in Part D as
`Breakthrough2.gapPolar_le_sq_mul_irv` (same hypotheses). The exchange law `irv ≤ 2·gapPolar` is not
proved in Lean and is not stated in this file. Section 9 below takes the laws as explicit
hypotheses, as in G1.) -/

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

/-! # PART B (copy of G4.lean) -/

/-!
# Deep pass 2, wave 3, finalist D04 (file G4). PROPOSED research, NOT Obelisk theory.

"Relative departure is the interior's unit of closeness": contraction toward A, the radial
ceiling, the explicit rate under the proposed rule R-a, the gap's control by plain departure, the
single-content reduction of the interior's change, and the exact dichotomy at A's level for the
limit forms of H1's encodings (inside versus outside). Nothing here is a ruling; every assumption
no ruling supplies is marked ADDED. The approved modules and the ruled interior (pass 1,
`Obelisk.Deep.Breakthrough`) are imported unchanged; no existing file is edited.

ADDED, as they appear below:
* ADDED name `depP` (D2's departure read on a point of the ambient space).
* ADDED names `innerCone` (protected core; copied verbatim from Deep2/P02DynamicsClass.lean,
  which has no built `.olean`), `tubeD`, `carvedBy`, `NestedCarve`.
* ADDED (gap lines only): the hull candidate drawing `convexHull ℝ`, never selected.
* ADDED model of a run (`Rays`): a fixed finite content set, each content with its ray fixed
  across moments (A10 across moments, ruled), every expression on its ray; a state is given by a
  departure profile `d : C → ℝ`, `d c ≥ 0`; by pass-1 W9 only the outermost expression of each
  content matters, and an absent content is recorded as departure 0 (ADDED convention: its place
  then lies in the cone and changes neither residual).
* ADDED encodings `LimZero`, `LiminfZero` of the pending H1 question (none is chosen).
* ADDED rule R-a (as a hypothesis only): every content ray has height `< 1`.
No driving law, drawing rule, normalization, measurement or work law is selected. Nothing computes
or sets A (A appears only as the origin of `fromA` and the centre of `towardA`). `iotaE` is never a
reading and never enters L3, V or the State Law.
-/

namespace Obelisk.Deep2.G4

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough Filter Topology

noncomputable section

/-! ## 1. Departure of a point, and the contraction toward A -/

/-- D2's departure, read on a point: distance from the axis minus the cone's radius there. -/
def depP (p : Point) : ℝ := ‖p.1‖ - (1 - p.2)

/-- Pulling toward A by the factor `t` scales departure by `t`. -/
theorem depP_towardA {t : ℝ} (ht : 0 ≤ t) (p : Point) : depP (towardA t p) = t * depP p := by
  simp only [depP, towardA, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]; ring

/-- **Contraction invariance.** Pulling every expression toward A along its line through A leaves
the ruled interior unchanged (degree-0 homogeneity of the ruled pairing). -/
theorem exprInterior_towardA_image (X : Set Point) {t : ℝ} (ht : 0 < t) :
    exprInterior (towardA t '' X) = exprInterior X := by
  ext q
  constructor
  · rintro ⟨hq, hall⟩
    refine ⟨hq, fun p hp => ?_⟩
    have h := hall _ ⟨p, hp, rfl⟩
    rw [fromA_towardA, pair_smul_right] at h
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg ht hneg
    linarith
  · rintro ⟨hq, hall⟩
    refine ⟨hq, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [fromA_towardA, pair_smul_right]
    exact mul_nonneg ht.le (hall p hp)

theorem iotaE_towardA_image (X : Set Point) {t : ℝ} (ht : 0 < t) :
    iotaE (towardA t '' X) = iotaE X := by
  unfold iotaE irv; rw [exprInterior_towardA_image X ht]

/-! ## 2. The protected core and the radial ceiling (core lemmas copied from P02DynamicsClass) -/

/-- The inner cone of slope `k` under A (verbatim from Deep2/P02DynamicsClass.lean). -/
def innerCone (k : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ k * (1 - p.2)}

lemma innerCone_isClosed (k : ℝ) : IsClosed (innerCone k) :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_fst)
        (continuous_const.mul (continuous_const.sub continuous_snd))))

lemma innerCone_subset_cone {k : ℝ} (hk1 : k ≤ 1) : innerCone k ⊆ cone := by
  rintro q ⟨h0, h1, hq⟩
  refine ⟨h0, h1, ?_⟩
  have : k * (1 - q.2) ≤ 1 * (1 - q.2) := mul_le_mul_of_nonneg_right hk1 (by linarith)
  show ‖q.1‖ ≤ 1 - q.2
  linarith

theorem innerCone_subset_interior {k : ℝ} (hk1 : k ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ k * ‖p.1‖ ≤ 1 - p.2) : innerCone k ⊆ exprInterior X := by
  intro q hqI
  have hq := innerCone_subset_cone hk1 hqI
  obtain ⟨_, _, hqr⟩ := hqI
  refine ⟨hq, fun p hp => ?_⟩
  obtain ⟨_, hpr⟩ := hX p hp
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  have hcs := abs_real_inner_le_norm q.1 p.1
  have hn := neg_abs_le (inner ℝ q.1 p.1)
  have hq1 : 0 ≤ 1 - q.2 := by linarith [hq.2.1]
  have hkey : ‖q.1‖ * ‖p.1‖ ≤ (1 - q.2) * (1 - p.2) :=
    calc ‖q.1‖ * ‖p.1‖ ≤ k * (1 - q.2) * ‖p.1‖ := mul_le_mul_of_nonneg_right hqr (norm_nonneg _)
      _ = (1 - q.2) * (k * ‖p.1‖) := by ring
      _ ≤ (1 - q.2) * (1 - p.2) := mul_le_mul_of_nonneg_left hpr hq1
  linarith

theorem volume_innerCone {k : ℝ} (hk0 : 0 ≤ k) :
    volume (innerCone k) = ENNReal.ofReal (k ^ 2 * (π / 3)) := by
  have := volume_slices (fun z => k * (1 - z)) (continuous_const.mul (continuous_const.sub
    continuous_id)) (fun z hz => mul_nonneg hk0 (by linarith [hz.2]))
  rw [show innerCone k = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => k * (1 - z)) p.2}
    from rfl, this]
  congr 1
  have hI : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π = π / 3 := by
    simp only [intervalIntegral.integral_mul_const]
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
    simp only [sub_zero, sub_self] at h
    rw [h, integral_pow]; ring
  have hf : (fun z : ℝ => (k * (1 - z)) ^ 2 * π) = fun z => k ^ 2 * ((1 - z) ^ 2 * π) := by
    funext z; ring
  rw [hf, intervalIntegral.integral_const_mul, hI]

theorem irv_le_never_full {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ k * ‖p.1‖ ≤ 1 - p.2) : irv X ≤ (1 - k ^ 2) * (π / 3) := by
  have hsub := innerCone_subset_cone hk1
  have hmeas := (innerCone_isClosed k).measurableSet
  have hsplit : volume (cone \ innerCone k) + volume (innerCone k) = volume cone := by
    rw [← measure_union Set.disjoint_sdiff_left hmeas, Set.diff_union_of_subset hsub]
  have hfin1 : volume (cone \ innerCone k) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.diff_subset)
  have hfin2 : volume (innerCone k) ≠ ⊤ := by
    rw [volume_innerCone hk0]; exact ENNReal.ofReal_ne_top
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add hfin1 hfin2, volume_innerCone hk0, volume_cone,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  have hle : irv X ≤ (volume (cone \ innerCone k)).toReal :=
    ENNReal.toReal_mono hfin1 (measure_mono (Set.diff_subset_diff_right
      (innerCone_subset_interior hk1 X hX)))
  nlinarith

/-- **Radial ceiling, as a share.** If every place's slope from A is at most `1/k`, then
`ι ≤ 1 − k²`. -/
theorem iotaE_le_ceiling {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ k * ‖p.1‖ ≤ 1 - p.2) : iotaE X ≤ 1 - k ^ 2 := by
  have h := irv_le_never_full hk0 hk1 X hX
  unfold iotaE
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem one_sub_inv_sq_le {ρ : ℝ} (hρ : 0 ≤ ρ) : 1 - (1 / (1 + ρ)) ^ 2 ≤ 2 * ρ := by
  have hpos : 0 < (1 + ρ) ^ 2 := by positivity
  have key : 1 - 2 * ρ ≤ 1 / (1 + ρ) ^ 2 := by
    rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg ρ, mul_nonneg hρ (sq_nonneg ρ)]
  rw [div_pow, one_pow]; linarith

/-- **The rate under R-a (pointwise form).** If every place lies at height at most `hTop < 1` and
has departure at most `D`, then `ι ≤ 2·D/(1 − hTop)`. -/
theorem iotaE_le_rate {X : Set Point} {hTop D : ℝ} (hT : hTop < 1) (hD : 0 ≤ D)
    (hX : ∀ p ∈ X, p.2 ≤ hTop ∧ depP p ≤ D) : iotaE X ≤ 2 * D / (1 - hTop) := by
  have hs : 0 < 1 - hTop := by linarith
  set ρ := D / (1 - hTop) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hD hs.le
  have hDρ : D = ρ * (1 - hTop) := by rw [hρ]; field_simp
  have h1ρ : 0 < 1 + ρ := by linarith
  have hk0 : 0 ≤ 1 / (1 + ρ) := by positivity
  have hk1 : 1 / (1 + ρ) ≤ 1 := by rw [div_le_one h1ρ]; linarith
  have hXk : ∀ p ∈ X, p.2 ≤ 1 ∧ 1 / (1 + ρ) * ‖p.1‖ ≤ 1 - p.2 := by
    intro p hp
    obtain ⟨hh, hd⟩ := hX p hp
    refine ⟨by linarith, ?_⟩
    have hsp : 1 - hTop ≤ 1 - p.2 := by linarith
    have h2 : D ≤ ρ * (1 - p.2) := by rw [hDρ]; exact mul_le_mul_of_nonneg_left hsp hρ0
    have h3 : ‖p.1‖ ≤ (1 + ρ) * (1 - p.2) := by unfold depP at hd; nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h1ρ]
    nlinarith
  have hc := iotaE_le_ceiling hk0 hk1 X hXk
  have hb := one_sub_inv_sq_le hρ0
  have : 2 * D / (1 - hTop) = 2 * ρ := by rw [hρ]; ring
  rw [this]; linarith

/-! ## 3. The gap is controlled by plain departure (hull candidate only) -/

/-- The truncated cone pushed out by `D`: every place of the slab with departure at most `D`. -/
def tubeD (D : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 + D - p.2}

theorem convex_tubeD (D : ℝ) : Convex ℝ (tubeD D) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp0, hp1, hpx⟩ := hp
  obtain ⟨hq0, hq1, hqx⟩ := hq
  have e2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  have e1 : (a • p + b • q).1 = a • p.1 + b • q.1 := by simp
  have hn : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
    calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
      _ = a * ‖p.1‖ + b * ‖q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : a * ‖p.1‖ ≤ a * (1 + D - p.2) := mul_le_mul_of_nonneg_left hpx ha
  have h2 : b * ‖q.1‖ ≤ b * (1 + D - q.2) := mul_le_mul_of_nonneg_left hqx hb
  have hR : a * (1 + D) + b * (1 + D) = 1 + D := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; positivity
  · rw [e2]; nlinarith
  · show ‖(a • p + b • q).1‖ ≤ 1 + D - (a • p + b • q).2
    rw [e1, e2]
    nlinarith

theorem volume_tubeD {D : ℝ} (hD : 0 ≤ D) :
    volume (tubeD D) = ENNReal.ofReal (π * ((1 + D) ^ 3 - D ^ 3) / 3) := by
  have := volume_slices (fun z => 1 + D - z) (continuous_const.sub continuous_id)
    (fun z hz => by linarith [hz.2])
  rw [show tubeD D = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => 1 + D - z) p.2}
    from rfl, this]
  congr 1
  simp only [intervalIntegral.integral_mul_const]
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1)
    (1 + D)
  simp only [sub_zero] at h
  rw [h, show (1 + D - 1 : ℝ) = D by ring, integral_pow]; ring

/-- **The gap is controlled by plain departure.** Under the hull candidate, if every place has
departure at most `D`, the gap is at most `π·D·(1 + D)`, at every height (A's level included). -/
theorem gap_hull_le {X : Set Point} {D : ℝ} (hD : 0 ≤ D)
    (hX : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ depP p ≤ D) :
    gapOf (convexHull ℝ) X ≤ π * D * (1 + D) := by
  have hsub : X ∪ cone ⊆ tubeD D := by
    rintro p (hp | ⟨h0, h1, hx⟩)
    · obtain ⟨h0, h1, hd⟩ := hX p hp
      refine ⟨h0, h1, ?_⟩
      show ‖p.1‖ ≤ 1 + D - p.2
      unfold depP at hd; linarith
    · refine ⟨h0, h1, ?_⟩
      show ‖p.1‖ ≤ 1 + D - p.2
      have : ‖p.1‖ ≤ 1 - p.2 := hx
      linarith
  have hhull : drawn (convexHull ℝ) X ⊆ tubeD D := convexHull_min hsub (convex_tubeD D)
  have hfin : volume (tubeD D) ≠ ⊤ := by rw [volume_tubeD hD]; exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin (measure_mono hhull)
  have hnn : 0 ≤ π * ((1 + D) ^ 3 - D ^ 3) / 3 := by
    have : 0 ≤ (1 + D) ^ 3 - D ^ 3 := by nlinarith [sq_nonneg D]
    exact div_nonneg (mul_nonneg pi_pos.le this) (by norm_num)
  rw [volume_tubeD hD, ENNReal.toReal_ofReal hnn] at hle
  have key : π * ((1 + D) ^ 3 - D ^ 3) / 3 - π / 3 = π * D * (1 + D) := by ring
  unfold gapOf
  linarith

/-! ## 4. Single-content reduction of the interior's change (no drawing rule) -/

/-- ADDED name: the part of the cone that the place `p` alone carves. -/
def carvedBy (p : Point) : Set Point := cone \ exprInterior {p}

lemma carvedBy_measurable (p : Point) : MeasurableSet (carvedBy p) :=
  cone_isClosed.measurableSet.diff
    (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)

lemma carvedBy_ne_top (p : Point) : volume (carvedBy p) ≠ ⊤ := carved_finite {p}

lemma irv_single (p : Point) : irv {p} = (volume (carvedBy p)).toReal := rfl

/-- ADDED word: two places carve nested regions (one carving contains the other). By ray
dominance this holds for two places of one content (A10) and when one place lies in the cone. -/
def NestedCarve (p p' : Point) : Prop := carvedBy p ⊆ carvedBy p' ∨ carvedBy p' ⊆ carvedBy p

theorem nestedCarve_of_rayDom {p p' : Point} (hp : p.2 ≤ 1) (h : RayDom p p') :
    NestedCarve p p' :=
  Or.inl (Set.diff_subset_diff_right (exprInterior_rayDom hp h))

theorem carvedBy_eq_empty {p : Point} (hp : p ∈ cone) : carvedBy p = ∅ := by
  unfold carvedBy
  rw [exprInterior_eq_cone_of_subset (Set.singleton_subset_iff.2 hp), Set.diff_self]

theorem nestedCarve_of_mem_cone_left {p p' : Point} (hp : p ∈ cone) : NestedCarve p p' :=
  Or.inl (by rw [carvedBy_eq_empty hp]; exact Set.empty_subset _)

theorem carved_range {C : Type*} (p : C → Point) :
    cone \ exprInterior (Set.range p) = ⋃ c, carvedBy (p c) := by
  rw [carved_eq_iUnion, Set.biUnion_range]; rfl

lemma abs_toReal_sub_le (A B : Set Point) (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    |(volume A).toReal - (volume B).toReal| ≤ (volume (symmDiff A B)).toReal := by
  have hS : volume (symmDiff A B) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA, hB⟩)
      ((measure_mono (symmDiff_le_sup (a := A) (b := B))).trans (measure_union_le A B))
  have h1 : volume A ≤ volume B + volume (symmDiff A B) := by
    refine (measure_mono (fun x hx => ?_)).trans (measure_union_le B (symmDiff A B))
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inl ⟨hx, hb⟩))
  have h2 : volume B ≤ volume A + volume (symmDiff A B) := by
    refine (measure_mono (fun x hx => ?_)).trans (measure_union_le A (symmDiff A B))
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inr ⟨hx, ha⟩))
  have r1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hB, hS⟩) h1
  have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hS⟩) h2
  rw [ENNReal.toReal_add hB hS] at r1
  rw [ENNReal.toReal_add hA hS] at r2
  rw [abs_sub_le_iff]; constructor <;> linarith

lemma symmDiff_iUnion_subset {C : Type*} (A B : C → Set Point) :
    symmDiff (⋃ c, A c) (⋃ c, B c) ⊆ ⋃ c, symmDiff (A c) (B c) := by
  intro x hx
  rcases Set.mem_symmDiff.1 hx with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
    exact Set.mem_iUnion.2 ⟨c, Set.mem_symmDiff.2 (Or.inl ⟨hc, fun h => hb (Set.mem_iUnion.2 ⟨c, h⟩)⟩)⟩
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hb
    exact Set.mem_iUnion.2 ⟨c, Set.mem_symmDiff.2 (Or.inr ⟨hc, fun h => ha (Set.mem_iUnion.2 ⟨c, h⟩)⟩)⟩

lemma symmDiff_nested_toReal {p p' : Point} (h : NestedCarve p p') :
    (volume (symmDiff (carvedBy p) (carvedBy p'))).toReal = |irv {p'} - irv {p}| := by
  rcases h with h | h
  · rw [symmDiff_of_le h, measure_diff h (carvedBy_measurable p).nullMeasurableSet
      (carvedBy_ne_top p), ENNReal.toReal_sub_of_le (measure_mono h) (carvedBy_ne_top p'),
      irv_single, irv_single]
    have := ENNReal.toReal_mono (carvedBy_ne_top p') (measure_mono h)
    rw [abs_of_nonneg (by linarith)]
  · rw [symmDiff_of_ge h, measure_diff h (carvedBy_measurable p').nullMeasurableSet
      (carvedBy_ne_top p'), ENNReal.toReal_sub_of_le (measure_mono h) (carvedBy_ne_top p),
      irv_single, irv_single]
    have := ENNReal.toReal_mono (carvedBy_ne_top p) (measure_mono h)
    rw [abs_of_nonpos (by linarith)]; ring

/-- **Turnover is at most the sum of single-content changes.** For a finite content set whose
places move along their own rays (or start or end in the cone), the volume carved in one record
but not the other is at most the sum over contents of each one's single-place change. -/
theorem turnover_le_sum {C : Type*} [Fintype C] (p p' : C → Point)
    (hN : ∀ c, NestedCarve (p c) (p' c)) :
    ENNReal.toReal (volume (symmDiff (cone \ exprInterior (Set.range p))
      (cone \ exprInterior (Set.range p')))) ≤ ∑ c, |irv {p' c} - irv {p c}| := by
  rw [carved_range, carved_range]
  have hfin : ∀ c, volume (symmDiff (carvedBy (p c)) (carvedBy (p' c))) ≠ ⊤ := fun c =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨carvedBy_ne_top (p c), carvedBy_ne_top (p' c)⟩)
      ((measure_mono symmDiff_le_sup).trans (measure_union_le _ _))
  have h1 := measure_mono (μ := volume) (symmDiff_iUnion_subset (fun c => carvedBy (p c))
    (fun c => carvedBy (p' c)))
  have h2 := measure_iUnion_fintype_le volume
    (fun c => symmDiff (carvedBy (p c)) (carvedBy (p' c)))
  have hsum : (∑ c, volume (symmDiff (carvedBy (p c)) (carvedBy (p' c)))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun c _ => hfin c)
  have h3 := ENNReal.toReal_mono hsum (h1.trans h2)
  rw [ENNReal.toReal_sum (fun c _ => hfin c)] at h3
  refine h3.trans (le_of_eq (Finset.sum_congr rfl fun c _ => symmDiff_nested_toReal (hN c)))

/-- **Single-content reduction.** The interior residual changes by at most the sum over contents of
each one's single-place change. Multi-content regularity of ι is thus exactly the one-content law
(pass-1 W7, the segment law F(ρ), not formalized) summed. -/
theorem irv_change_le_sum {C : Type*} [Fintype C] (p p' : C → Point)
    (hN : ∀ c, NestedCarve (p c) (p' c)) :
    |irv (Set.range p') - irv (Set.range p)| ≤ ∑ c, |irv {p' c} - irv {p c}| := by
  have hA := carved_finite (Set.range p')
  have hB := carved_finite (Set.range p)
  refine (abs_toReal_sub_le _ _ hA hB).trans ?_
  rw [symmDiff_comm]
  exact turnover_le_sum p p' hN

lemma diff_nested_toReal {p p' : Point} (h : NestedCarve p p') :
    (volume (carvedBy p' \ carvedBy p)).toReal = max 0 (irv {p'} - irv {p}) := by
  rcases h with h | h
  · rw [measure_diff h (carvedBy_measurable p).nullMeasurableSet (carvedBy_ne_top p),
      ENNReal.toReal_sub_of_le (measure_mono h) (carvedBy_ne_top p'), irv_single, irv_single]
    have := ENNReal.toReal_mono (carvedBy_ne_top p') (measure_mono h)
    rw [max_eq_right (by linarith)]
  · rw [Set.diff_eq_empty.2 h, measure_empty, ENNReal.toReal_zero, irv_single, irv_single]
    have := ENNReal.toReal_mono (carvedBy_ne_top p) (measure_mono h)
    rw [max_eq_left (by linarith)]

/-- **Quantitative two routes (ℓ¹ form, no drawing rule).** Between two records, the interior
residual rises by at most the sum, over contents, of each one's own single-place rise (an outward
move, or an appearance counted from departure 0). With all those rises zero this is the ruled sign
law; the fall form is the same theorem with the records swapped. -/
theorem irv_rise_le_sum {C : Type*} [Fintype C] (p p' : C → Point)
    (hN : ∀ c, NestedCarve (p c) (p' c)) :
    irv (Set.range p') - irv (Set.range p) ≤ ∑ c, max 0 (irv {p' c} - irv {p c}) := by
  set A := ⋃ c, carvedBy (p c) with hAdef
  set B := ⋃ c, carvedBy (p' c) with hBdef
  have eA : irv (Set.range p) = (volume A).toReal := by
    show (volume (cone \ exprInterior (Set.range p))).toReal = _
    rw [carved_range]
  have eB : irv (Set.range p') = (volume B).toReal := by
    show (volume (cone \ exprInterior (Set.range p'))).toReal = _
    rw [carved_range]
  rw [eA, eB]
  have hA : volume A ≠ ⊤ := by
    have := carved_finite (Set.range p); rwa [carved_range] at this
  have hfin : ∀ c, volume (carvedBy (p' c) \ carvedBy (p c)) ≠ ⊤ := fun c =>
    ne_top_of_le_ne_top (carvedBy_ne_top (p' c)) (measure_mono Set.diff_subset)
  have hsub : B ⊆ A ∪ ⋃ c, (carvedBy (p' c) \ carvedBy (p c)) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hx
      exact Or.inr (Set.mem_iUnion.2 ⟨c, hc, fun h => ha (Set.mem_iUnion.2 ⟨c, h⟩)⟩)
  have h1 : volume B ≤ volume A + ∑ c, volume (carvedBy (p' c) \ carvedBy (p c)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_iUnion_fintype_le volume _)))
  have hsum : (∑ c, volume (carvedBy (p' c) \ carvedBy (p c))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun c _ => hfin c)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hsum⟩) h1
  rw [ENNReal.toReal_add hA hsum, ENNReal.toReal_sum (fun c _ => hfin c)] at h2
  have h3 : ∑ c, (volume (carvedBy (p' c) \ carvedBy (p c))).toReal =
      ∑ c, max 0 (irv {p' c} - irv {p c}) :=
    Finset.sum_congr rfl fun c _ => diff_nested_toReal (hN c)
  linarith

/-- **Summed Lipschitz law, conditional on the one-content law.** If each content's single-place
share obeys `|Δι| ≤ K·|Δρ|` along its ray, the whole state obeys `|Δι| ≤ K·Σ|Δρ_c|`. (With pass-1
W7's `F`, the best `K` is `4/(3√3π)`, see `segment_rate_max` below.) -/
theorem iota_lipschitz_of_single {C : Type*} [Fintype C] (p p' : C → Point) (ρ ρ' : C → ℝ)
    {K : ℝ} (hN : ∀ c, NestedCarve (p c) (p' c))
    (hS : ∀ c, |iotaE {p' c} - iotaE {p c}| ≤ K * |ρ' c - ρ c|) :
    |iotaE (Set.range p') - iotaE (Set.range p)| ≤ K * ∑ c, |ρ' c - ρ c| := by
  have hπ : 0 < π / 3 := by positivity
  have h := irv_change_le_sum p p' hN
  have e : ∀ X Y : Set Point, iotaE X - iotaE Y = (irv X - irv Y) / (π / 3) := by
    intro X Y; unfold iotaE; ring
  rw [e, abs_div, abs_of_pos hπ, div_le_iff₀ hπ, Finset.mul_sum, Finset.sum_mul]
  refine h.trans (Finset.sum_le_sum fun c _ => ?_)
  have := hS c
  rw [e, abs_div, abs_of_pos hπ, div_le_iff₀ hπ] at this
  exact this

/-- The calculus behind the sharp constant: `a²·√(1 − a²) ≤ 2/(3√3)` on `[0,1]`, with equality at
`a² = 2/3`; so `(2/π)·a²·√(1 − a²) ≤ 4/(3√3π) = K`. -/
theorem segment_rate_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a ^ 2 * Real.sqrt (1 - a ^ 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hs
  have hq0 := Real.sqrt_nonneg (1 - a ^ 2)
  rw [le_div_iff₀ (by positivity)]
  -- square both sides: (a²√(1−a²)·3√3)² = 27·a⁴(1−a²) ≤ 4
  have hx : 27 * (a ^ 2) ^ 2 * (1 - a ^ 2) ≤ 4 := by
    nlinarith [sq_nonneg (a ^ 2 - 2 / 3), sq_nonneg a]
  have hlhs : 0 ≤ a ^ 2 * Real.sqrt (1 - a ^ 2) * (3 * Real.sqrt 3) := by positivity
  have hsq : (a ^ 2 * Real.sqrt (1 - a ^ 2) * (3 * Real.sqrt 3)) ^ 2 ≤ 2 ^ 2 := by
    have : (a ^ 2 * Real.sqrt (1 - a ^ 2) * (3 * Real.sqrt 3)) ^ 2
        = 9 * 3 * (a ^ 2) ^ 2 * (1 - a ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, hq, h33]; ring
    rw [this]; nlinarith
  nlinarith [sq_nonneg (a ^ 2 * Real.sqrt (1 - a ^ 2) * (3 * Real.sqrt 3) - 2)]

theorem segment_rate_attained :
    (Real.sqrt (2 / 3)) ^ 2 * Real.sqrt (1 - (Real.sqrt (2 / 3)) ^ 2) =
      2 / (3 * Real.sqrt 3) := by
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  rw [h23, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_one]
  field_simp

/-! ## 5. A fixed finite content set, departure profiles, and runs -/

/-- ADDED model (A10 across moments): a fixed finite content set, each content with its ray
(height `ht c`, unit direction `dir c`). -/
structure Rays (C : Type*) where
  ht : C → ℝ
  dir : C → Plane
  ht_mem : ∀ c, 0 ≤ ht c ∧ ht c ≤ 1
  dir_unit : ∀ c, ‖dir c‖ = 1

variable {C : Type*} [Fintype C]

/-- The place of content `c` at departure `d` on its ray. -/
def Rays.place (R : Rays C) (c : C) (d : ℝ) : Point := ((1 - R.ht c + d) • R.dir c, R.ht c)

/-- The places of a departure profile (one outermost place per content; departure 0 for absent). -/
def Rays.state (R : Rays C) (d : C → ℝ) : Set Point := Set.range fun c => R.place c (d c)

/-- ADDED: admissible profiles (departure is nonnegative, S49/A13). -/
def Adm (d : C → ℝ) : Prop := ∀ c, 0 ≤ d c

/-- The largest departure of a profile. -/
def dmax [Nonempty C] (d : C → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty d

/-- The interior share of a profile. -/
def Rays.iota (R : Rays C) (d : C → ℝ) : ℝ := iotaE (R.state d)

/-- The gap of a profile under the hull candidate (ADDED; never selected). -/
def Rays.gap (R : Rays C) (d : C → ℝ) : ℝ := gapOf (convexHull ℝ) (R.state d)

lemma Rays.place_snd (R : Rays C) (c : C) (d : ℝ) : (R.place c d).2 = R.ht c := rfl

lemma Rays.norm_place (R : Rays C) (c : C) {d : ℝ} (hd : 0 ≤ d) :
    ‖(R.place c d).1‖ = 1 - R.ht c + d := by
  simp only [Rays.place, norm_smul, R.dir_unit c, mul_one, Real.norm_eq_abs]
  exact abs_of_nonneg (by linarith [(R.ht_mem c).2])

lemma Rays.depP_place (R : Rays C) (c : C) {d : ℝ} (hd : 0 ≤ d) : depP (R.place c d) = d := by
  unfold depP; rw [R.norm_place c hd, R.place_snd]; ring

lemma Rays.place_zero_mem_cone (R : Rays C) (c : C) : R.place c 0 ∈ cone := by
  refine ⟨(R.ht_mem c).1, (R.ht_mem c).2, ?_⟩
  show ‖(R.place c 0).1‖ ≤ 1 - (R.place c 0).2
  rw [R.norm_place c le_rfl, R.place_snd]; linarith

lemma Rays.place_not_mem_cone (R : Rays C) (c : C) {d : ℝ} (hd : 0 < d) : R.place c d ∉ cone := by
  rintro ⟨-, -, h⟩
  have h' : ‖(R.place c d).1‖ ≤ 1 - (R.place c d).2 := h
  rw [R.norm_place c hd.le, R.place_snd] at h'
  linarith

lemma Rays.rayDom (R : Rays C) (c : C) {d d' : ℝ} (hd : 0 < 1 - R.ht c + d) (hdd : d ≤ d') :
    RayDom (R.place c d) (R.place c d') := by
  refine ⟨rfl, (1 - R.ht c + d') / (1 - R.ht c + d), (one_le_div hd).2 (by linarith), ?_⟩
  simp only [Rays.place]
  rw [smul_smul, div_mul_cancel₀ _ hd.ne']

lemma Rays.state_slab (R : Rays C) (d : C → ℝ) : ∀ p ∈ R.state d, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rintro _ ⟨c, rfl⟩; exact R.ht_mem c

lemma le_dmax [Nonempty C] (d : C → ℝ) (c : C) : d c ≤ dmax d :=
  Finset.le_sup' d (Finset.mem_univ c)

lemma dmax_nonneg [Nonempty C] {d : C → ℝ} (hd : Adm d) : 0 ≤ dmax d := by
  obtain ⟨c⟩ := ‹Nonempty C›
  exact (hd c).trans (le_dmax d c)

lemma exists_eq_dmax [Nonempty C] (d : C → ℝ) : ∃ c, dmax d = d c := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  exact ⟨c, hc⟩

lemma Rays.iota_nonneg (R : Rays C) (d : C → ℝ) : 0 ≤ R.iota d := (iotaE_mem _).1

lemma Rays.gap_nonneg (R : Rays C) (d : C → ℝ) : 0 ≤ R.gap d := by
  have hfin : volume (drawn (convexHull ℝ) (R.state d)) ≠ ⊤ :=
    hull_volume_ne_top (Set.finite_range _) (R.state_slab d)
  unfold Rays.gap; rw [gapOf_eq _ _ hfin]; exact ENNReal.toReal_nonneg

/-! ### Upper controls -/

/-- **The rate under R-a, for profiles.** -/
theorem Rays.iota_le_rate [Nonempty C] (R : Rays C) {hTop : ℝ} (hT : hTop < 1)
    (hR : ∀ c, R.ht c ≤ hTop) {d : C → ℝ} (hd : Adm d) :
    R.iota d ≤ 2 * dmax d / (1 - hTop) := by
  apply iotaE_le_rate hT (dmax_nonneg hd)
  rintro _ ⟨c, rfl⟩
  exact ⟨hR c, by rw [R.depP_place c (hd c)]; exact le_dmax d c⟩

theorem Rays.gap_le [Nonempty C] (R : Rays C) {d : C → ℝ} (hd : Adm d) :
    R.gap d ≤ π * dmax d * (1 + dmax d) := by
  apply gap_hull_le (dmax_nonneg hd)
  rintro _ ⟨c, rfl⟩
  exact ⟨(R.ht_mem c).1, (R.ht_mem c).2, by rw [R.depP_place c (hd c)]; exact le_dmax d c⟩

/-! ### Lower controls (one content alone already forces a positive residual) -/

lemma iotaE_single_pos {p : Point} (hp : p ∉ cone) (hs : 0 ≤ p.2 ∧ p.2 ≤ 1) : 0 < iotaE {p} := by
  have h0 : volume (cone \ exprInterior {p}) ≠ 0 := by
    intro h
    have := (irvVol_zero_iff {p} (by
      intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq; exact hs)).1 h
    exact hp (this (Set.mem_singleton p))
  have : 0 < irv {p} := ENNReal.toReal_pos h0 (carved_finite _)
  unfold iotaE; positivity

lemma iotaE_le_of_interior {X Y : Set Point} (h : exprInterior Y ⊆ exprInterior X) :
    iotaE X ≤ iotaE Y := by
  unfold iotaE
  exact div_le_div_of_nonneg_right (irv_le_of_subset h) (by positivity)

theorem Rays.iota_ge_single (R : Rays C) {d : C → ℝ} (c : C) {η : ℝ} (hη : 0 < η)
    (hc : η ≤ d c) : iotaE {R.place c η} ≤ R.iota d := by
  apply iotaE_le_of_interior
  have h1 : exprInterior (R.state d) ⊆ exprInterior {R.place c (d c)} :=
    exprInterior_anti (Set.singleton_subset_iff.2 ⟨c, rfl⟩)
  have h2 : exprInterior {R.place c (d c)} ⊆ exprInterior {R.place c η} :=
    exprInterior_rayDom (R.ht_mem c).2 (R.rayDom c (by linarith [(R.ht_mem c).2]) hc)
  exact h1.trans h2

theorem Rays.iota_lower [Nonempty C] (R : Rays C) {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∀ d, Adm d → η ≤ dmax d → κ ≤ R.iota d := by
  obtain ⟨c0, hc0⟩ := Finite.exists_min (fun c => iotaE {R.place c η})
  refine ⟨iotaE {R.place c0 η}, iotaE_single_pos (R.place_not_mem_cone c0 hη) (R.ht_mem c0), ?_⟩
  intro d _ hdm
  obtain ⟨c, hc⟩ := exists_eq_dmax d
  rw [hc] at hdm
  exact (hc0 c).trans (R.iota_ge_single c hη hdm)

lemma Rays.shadow_sub_drawn (R : Rays C) {d : C → ℝ} (c : C) {η : ℝ} (hη : 0 < η)
    (hc : η ≤ d c) : shadowOf (R.place c η) ⊆ drawn (convexHull ℝ) (R.state d) := by
  show convexHull ℝ ({R.place c η} ∪ cone) ⊆ convexHull ℝ (R.state d ∪ cone)
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro q (hq | hq)
  · rw [Set.mem_singleton_iff] at hq
    subst hq
    have hm := mem_hull_of_rayDom (R.ht_mem c).1 (R.ht_mem c).2
      (R.rayDom c (d' := d c) (by linarith [(R.ht_mem c).2]) hc)
    exact convexHull_mono (Set.union_subset_union_left cone
      (Set.singleton_subset_iff.2 (show R.place c (d c) ∈ R.state d from ⟨c, rfl⟩))) hm
  · exact subset_convexHull ℝ _ (Or.inr hq)

theorem Rays.gap_lower [Nonempty C] (R : Rays C) {η : ℝ} (hη : 0 < η) :
    ∃ γ > 0, ∀ d, Adm d → η ≤ dmax d → γ ≤ R.gap d := by
  have hpos : ∀ c, 0 < (volume (shadowOf (R.place c η) \ cone)).toReal := by
    intro c
    refine ENNReal.toReal_pos (vol_shadowOf_diff_pos (R.place_not_mem_cone c hη)).ne' ?_
    have hfin := hull_volume_ne_top (X := {R.place c η}) (Set.finite_singleton _)
      (by intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq; exact R.ht_mem c)
    exact ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset)
  obtain ⟨c0, hc0⟩ := Finite.exists_min (fun c => (volume (shadowOf (R.place c η) \ cone)).toReal)
  refine ⟨_, hpos c0, ?_⟩
  intro d _ hdm
  obtain ⟨c, hc⟩ := exists_eq_dmax d
  rw [hc] at hdm
  have hfinX : volume (drawn (convexHull ℝ) (R.state d)) ≠ ⊤ :=
    hull_volume_ne_top (Set.finite_range _) (R.state_slab d)
  unfold Rays.gap
  rw [gapOf_eq _ _ hfinX]
  refine (hc0 c).trans (ENNReal.toReal_mono (ne_top_of_le_ne_top hfinX
    (measure_mono Set.diff_subset)) (measure_mono (Set.diff_subset_diff_left
      (R.shadow_sub_drawn c hη hdm))))

/-! ### A's level: the interior is blind to departure there -/

lemma Rays.fromA_place_top (R : Rays C) (c : C) (h1 : R.ht c = 1) {t : ℝ} :
    fromA (R.place c t) = t • fromA (R.place c 1) := by
  simp only [fromA, Rays.place, h1, sub_self, zero_add, one_smul, Prod.smul_mk, smul_zero]

/-- **At A's level a content carves the same region at every departure.** -/
theorem Rays.interior_top_const (R : Rays C) (c : C) (h1 : R.ht c = 1) {t : ℝ} (ht : 0 < t) :
    exprInterior {R.place c t} = exprInterior {R.place c 1} :=
  exprInterior_ray (R.place c 1) (R.place c t) ht (R.fromA_place_top c h1)

/-- The profile with only content `c` departing, by `t`. -/
def single [DecidableEq C] (c : C) (t : ℝ) : C → ℝ := fun c' => if c' = c then t else 0

lemma single_adm [DecidableEq C] (c : C) {t : ℝ} (ht : 0 ≤ t) : Adm (single c t) := by
  intro c'; unfold single; split_ifs <;> linarith

lemma dmax_single [Nonempty C] [DecidableEq C] (c : C) {t : ℝ} (ht : 0 ≤ t) :
    dmax (single c t) = t := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun c' _ => by unfold single; split_ifs <;> linarith
  · have := le_dmax (single c t) c
    simpa [single] using this

theorem Rays.interior_single [DecidableEq C] (R : Rays C) (c : C) (t : ℝ) :
    exprInterior (R.state (single c t)) = exprInterior {R.place c t} := by
  apply le_antisymm
  · exact exprInterior_anti (Set.singleton_subset_iff.2 ⟨c, by simp [single]⟩)
  · have hsub : R.state (single c t) ⊆ {R.place c t} ∪ cone := by
      rintro _ ⟨c', rfl⟩
      by_cases h : c' = c
      · subst h; left; simp [single]
      · right; simp only [single, h, if_false]; exact R.place_zero_mem_cone c'
    calc exprInterior {R.place c t} = exprInterior ({R.place c t} ∪ cone) :=
          (exprInterior_union_cone _).symm
      _ ⊆ exprInterior (R.state (single c t)) := exprInterior_anti hsub

/-- **A content at A's level holds the interior share fixed and positive at every departure.** -/
theorem Rays.iota_top_const [DecidableEq C] (R : Rays C) (c : C) (h1 : R.ht c = 1) {t : ℝ}
    (ht : 0 < t) : R.iota (single c t) = R.iota (single c 1) := by
  unfold Rays.iota iotaE irv
  rw [R.interior_single, R.interior_single, R.interior_top_const c h1 ht]

theorem Rays.iota_top_pos [DecidableEq C] (R : Rays C) (c : C) : 0 < R.iota (single c 1) := by
  have : iotaE {R.place c 1} ≤ R.iota (single c 1) :=
    R.iota_ge_single c one_pos (by simp [single])
  exact lt_of_lt_of_le (iotaE_single_pos (R.place_not_mem_cone c one_pos) (R.ht_mem c)) this

/-! ## 6. Controls, the dichotomy at A's level, and H1's limit encodings -/

/-- ADDED: `Φ` controls `Ψ` on admissible profiles: `Ψ` is uniformly small wherever `Φ` is. -/
def Ctrl (Φ Ψ : (C → ℝ) → ℝ) : Prop := ∀ ε > 0, ∃ η > 0, ∀ d, Adm d → Φ d < η → Ψ d < ε

theorem Rays.ctrl_gap_dmax [Nonempty C] (R : Rays C) : Ctrl R.gap (dmax (C := C)) := by
  intro ε hε
  obtain ⟨γ, hγ, hk⟩ := R.gap_lower hε
  exact ⟨γ, hγ, fun d hd hg => by by_contra h; push_neg at h; linarith [hk d hd h]⟩

theorem Rays.ctrl_iota_dmax [Nonempty C] (R : Rays C) : Ctrl R.iota (dmax (C := C)) := by
  intro ε hε
  obtain ⟨κ, hκ, hk⟩ := R.iota_lower hε
  exact ⟨κ, hκ, fun d hd hg => by by_contra h; push_neg at h; linarith [hk d hd h]⟩

theorem Rays.ctrl_dmax_gap [Nonempty C] (R : Rays C) : Ctrl (dmax (C := C)) R.gap := by
  intro ε hε
  refine ⟨min 1 (ε / (2 * π)), lt_min one_pos (by positivity), fun d hd hlt => ?_⟩
  have h0 := dmax_nonneg hd
  have h1 : dmax d < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : dmax d < ε / (2 * π) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hg := R.gap_le hd
  have h3 : π * dmax d * (1 + dmax d) ≤ 2 * π * dmax d := by
    nlinarith [mul_nonneg (mul_nonneg pi_pos.le h0) (sub_nonneg.2 h1.le)]
  have h4 : 2 * π * dmax d < ε := by
    rw [lt_div_iff₀ (by positivity)] at h2; linarith
  linarith

theorem Rays.ctrl_dmax_iota_of_Ra [Nonempty C] (R : Rays C) (hRa : ∀ c, R.ht c < 1) :
    Ctrl (dmax (C := C)) R.iota := by
  set hTop := Finset.univ.sup' Finset.univ_nonempty R.ht with hTdef
  have hT : hTop < 1 := (Finset.sup'_lt_iff _).2 fun c _ => hRa c
  have hR : ∀ c, R.ht c ≤ hTop := fun c => Finset.le_sup' R.ht (Finset.mem_univ c)
  have hs : 0 < 1 - hTop := by linarith
  intro ε hε
  refine ⟨ε * (1 - hTop) / 2, by positivity, fun d hd hlt => ?_⟩
  have hb := R.iota_le_rate hT hR hd
  have : 2 * dmax d / (1 - hTop) < ε := by
    rw [div_lt_iff₀ hs]; linarith
  linarith

theorem Rays.not_ctrl_dmax_iota [Nonempty C] (R : Rays C) {c : C} (h1 : R.ht c = 1) :
    ¬ Ctrl (dmax (C := C)) R.iota := by
  classical
  intro h
  obtain ⟨η, hη, hk⟩ := h _ (R.iota_top_pos c)
  have ht : 0 < η / 2 := by positivity
  have := hk (single c (η / 2)) (single_adm c ht.le) (by rw [dmax_single c ht.le]; linarith)
  rw [R.iota_top_const c h1 ht] at this
  exact lt_irrefl _ this

/-- **The dichotomy at A's level.** For a fixed finite content set, the interior share is uniformly
controlled by the largest departure exactly when no content ray lies at A's level (rule R-a for
this content set). The gap (hull candidate) is controlled by it in both directions at every
height, and the interior always controls it. -/
theorem Rays.ctrl_iff [Nonempty C] (R : Rays C) :
    Ctrl (dmax (C := C)) R.iota ↔ ∀ c, R.ht c < 1 := by
  constructor
  · intro h c
    by_contra hc
    exact R.not_ctrl_dmax_iota (le_antisymm (R.ht_mem c).2 (not_lt.1 hc)) h
  · exact R.ctrl_dmax_iota_of_Ra

/-- ADDED encodings of the pending H1 question (none is chosen): a quantity tends to zero along a
run, or comes arbitrarily close to zero infinitely often. -/
def LimZero (g : ℕ → ℝ) : Prop := Tendsto g atTop (𝓝 0)
def LiminfZero (g : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ᶠ s in atTop, g s < ε

theorem limZero_of_ctrl {Φ Ψ : (C → ℝ) → ℝ} (h : Ctrl Φ Ψ) (hΨ : ∀ d, Adm d → 0 ≤ Ψ d)
    (run : ℕ → C → ℝ) (hrun : ∀ s, Adm (run s)) (hΦ : LimZero fun s => Φ (run s)) :
    LimZero fun s => Ψ (run s) := by
  unfold LimZero at *
  rw [tendsto_order] at hΦ ⊢
  refine ⟨fun a ha => Eventually.of_forall fun s => lt_of_lt_of_le ha (hΨ _ (hrun s)),
    fun ε hε => ?_⟩
  obtain ⟨η, hη, hk⟩ := h ε hε
  filter_upwards [hΦ.2 η hη] with s hs
  exact hk _ (hrun s) hs

theorem liminfZero_of_ctrl {Φ Ψ : (C → ℝ) → ℝ} (h : Ctrl Φ Ψ)
    (run : ℕ → C → ℝ) (hrun : ∀ s, Adm (run s)) (hΦ : LiminfZero fun s => Φ (run s)) :
    LiminfZero fun s => Ψ (run s) := by
  intro ε hε
  obtain ⟨η, hη, hk⟩ := h ε hε
  exact (hΦ η hη).mono fun s hs => hk _ (hrun s) hs

/-- **Inside forms always imply outside forms** (any heights, hull candidate). -/
theorem Rays.inside_imp_outside [Nonempty C] (R : Rays C) (run : ℕ → C → ℝ)
    (hrun : ∀ s, Adm (run s)) :
    ((LimZero fun s => R.iota (run s)) → LimZero fun s => R.gap (run s)) ∧
    ((LiminfZero fun s => R.iota (run s)) → LiminfZero fun s => R.gap (run s)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact limZero_of_ctrl R.ctrl_dmax_gap (fun d _ => R.gap_nonneg d) run hrun
      (limZero_of_ctrl R.ctrl_iota_dmax (fun d hd => dmax_nonneg hd) run hrun h)
  · exact liminfZero_of_ctrl R.ctrl_dmax_gap run hrun
      (liminfZero_of_ctrl R.ctrl_iota_dmax run hrun h)

/-- The run that witnesses the split: content `c` alone, departure `1/(s+1)`. -/
def splitRun [DecidableEq C] (c : C) : ℕ → C → ℝ := fun s => single c (1 / ((s : ℝ) + 1))

lemma splitRun_adm [DecidableEq C] (c : C) : ∀ s, Adm (splitRun c s) := fun s =>
  single_adm c (by positivity)

lemma splitRun_dmax [Nonempty C] [DecidableEq C] (c : C) :
    LimZero fun s => dmax (splitRun c s) := by
  unfold LimZero splitRun
  have e : (fun s : ℕ => dmax (single c (1 / ((s : ℝ) + 1)))) = fun s : ℕ => 1 / ((s : ℝ) + 1) := by
    funext s; exact dmax_single c (by positivity)
  rw [e]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Without R-a the outside limit form does not give the inside one.** If some content ray lies
at A's level, there is a run whose gap and whose largest departure tend to zero while the interior
share stays fixed and positive (so it neither tends to zero nor comes near it). -/
theorem Rays.split_at_top [Nonempty C] [DecidableEq C] (R : Rays C) {c : C} (h1 : R.ht c = 1) :
    (LimZero fun s => R.gap (splitRun c s)) ∧ (LimZero fun s => dmax (splitRun c s)) ∧
    (∀ s, R.iota (splitRun c s) = R.iota (single c 1)) ∧ 0 < R.iota (single c 1) ∧
    ¬ (LiminfZero fun s => R.iota (splitRun c s)) := by
  have hconst : ∀ s, R.iota (splitRun c s) = R.iota (single c 1) := fun s =>
    R.iota_top_const c h1 (by positivity)
  refine ⟨limZero_of_ctrl R.ctrl_dmax_gap (fun d _ => R.gap_nonneg d) _ (splitRun_adm c)
    (splitRun_dmax c), splitRun_dmax c, hconst, R.iota_top_pos c, fun h => ?_⟩
  have hp := R.iota_top_pos c
  obtain ⟨s, hs⟩ := (h _ hp).exists
  have hs' : R.iota (splitRun c s) < R.iota (single c 1) := hs
  rw [hconst] at hs'
  exact lt_irrefl _ hs'

lemma liminfZero_of_limZero {g : ℕ → ℝ} (h : LimZero g) : LiminfZero g := by
  intro ε hε
  exact ((tendsto_order.1 h).2 ε hε).frequently

/-- **H1's limit encodings: inside and outside agree for every run iff R-a holds for the content
set.** (`limit zero` form.) -/
theorem Rays.limit_forms_agree_iff [Nonempty C] (R : Rays C) :
    (∀ run : ℕ → C → ℝ, (∀ s, Adm (run s)) →
      ((LimZero fun s => R.gap (run s)) ↔ (LimZero fun s => R.iota (run s)))) ↔
    ∀ c, R.ht c < 1 := by
  classical
  constructor
  · intro H c
    by_contra hc
    have h1 : R.ht c = 1 := le_antisymm (R.ht_mem c).2 (not_lt.1 hc)
    obtain ⟨hg, -, -, -, hno⟩ := R.split_at_top h1
    exact hno (liminfZero_of_limZero ((H _ (splitRun_adm c)).1 hg))
  · intro hRa run hrun
    refine ⟨fun h => ?_, fun h => (R.inside_imp_outside run hrun).1 h⟩
    exact limZero_of_ctrl (R.ctrl_dmax_iota_of_Ra hRa) (fun d _ => R.iota_nonneg d) run hrun
      (limZero_of_ctrl R.ctrl_gap_dmax (fun d hd => dmax_nonneg hd) run hrun h)

/-- The same for the `liminf zero` form. -/
theorem Rays.liminf_forms_agree_iff [Nonempty C] (R : Rays C) :
    (∀ run : ℕ → C → ℝ, (∀ s, Adm (run s)) →
      ((LiminfZero fun s => R.gap (run s)) ↔ (LiminfZero fun s => R.iota (run s)))) ↔
    ∀ c, R.ht c < 1 := by
  classical
  constructor
  · intro H c
    by_contra hc
    have h1 : R.ht c = 1 := le_antisymm (R.ht_mem c).2 (not_lt.1 hc)
    obtain ⟨hg, -, -, -, hno⟩ := R.split_at_top h1
    exact hno ((H _ (splitRun_adm c)).1 (liminfZero_of_limZero hg))
  · intro hRa run hrun
    refine ⟨fun h => ?_, fun h => (R.inside_imp_outside run hrun).2 h⟩
    exact liminfZero_of_ctrl (R.ctrl_dmax_iota_of_Ra hRa) run hrun
      (liminfZero_of_ctrl R.ctrl_gap_dmax run hrun h)

/-! ## 7. Satisfiability models (non-vacuity) -/

/-- Two contents: one below A's level (height ½, global pole), one at A's level (height 1,
output pole). -/
def modelRays : Rays (Fin 2) where
  ht := ![1 / 2, 1]
  dir := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  ht_mem := by intro c; fin_cases c <;> norm_num
  dir_unit := by intro c; fin_cases c <;> simp

/-- The R-a model: only the content below A's level. -/
def modelRa : Rays (Fin 1) where
  ht := fun _ => 1 / 2
  dir := fun _ => EuclideanSpace.single 0 1
  ht_mem := fun _ => by norm_num
  dir_unit := fun _ => by simp

theorem modelRa_agree :
    ∀ run : ℕ → Fin 1 → ℝ, (∀ s, Adm (run s)) →
      ((LimZero fun s => modelRa.gap (run s)) ↔ (LimZero fun s => modelRa.iota (run s))) :=
  (modelRa.limit_forms_agree_iff).2 fun _ => by norm_num [modelRa]

theorem modelRa_rate (d : Fin 1 → ℝ) (hd : Adm d) : modelRa.iota d ≤ 4 * dmax d := by
  have h := modelRa.iota_le_rate (hTop := 1 / 2) (by norm_num) (fun _ => le_rfl) hd
  have e : 2 * dmax d / (1 - 1 / 2) = 4 * dmax d := by ring
  linarith

theorem modelRays_split :
    (LimZero fun s => modelRays.gap (splitRun 1 s)) ∧
    0 < modelRays.iota (single 1 1) ∧
    (∀ s, modelRays.iota (splitRun 1 s) = modelRays.iota (single 1 1)) := by
  obtain ⟨hg, -, hc, hp, -⟩ := modelRays.split_at_top (c := 1) (by simp [modelRays])
  exact ⟨hg, hp, hc⟩

theorem modelRays_no_ctrl : ¬ Ctrl (dmax (C := Fin 2)) modelRays.iota := by
  rw [modelRays.ctrl_iff]
  intro h
  have := h 1
  norm_num [modelRays] at this

/-! ## 8. A's level exactly: one content carves exactly half, an opposite pair carves all -/

lemma plane_null {n : Plane} (hn : n ≠ 0) : volume {q : Point | inner ℝ q.1 n = 0} = 0 := by
  set S : Submodule ℝ Plane := LinearMap.ker (innerₛₗ ℝ n) with hS
  have hne : S ≠ ⊤ := by
    intro h
    have hmem : n ∈ S := by rw [h]; exact Submodule.mem_top
    rw [hS, LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq] at hmem
    have := norm_pos_iff.2 hn
    nlinarith
  have h0 : volume (S : Set Plane) = 0 := Measure.addHaar_submodule volume S hne
  have hsub : {q : Point | inner ℝ q.1 n = 0} ⊆ (S : Set Plane) ×ˢ (Set.univ : Set ℝ) := by
    intro q hq
    refine ⟨?_, Set.mem_univ _⟩
    show q.1 ∈ S
    rw [hS, LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_comm]
    exact hq
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]

theorem carved_top_eq {p : Point} (hp : p.2 = 1) :
    cone \ exprInterior {p} = {q | q ∈ cone ∧ inner ℝ q.1 p.1 < 0} := by
  ext q
  rw [mem_carved_single]
  have e : pair (fromA q) (fromA p) = inner ℝ q.1 p.1 := by
    change inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) = inner ℝ q.1 p.1
    rw [hp]; ring
  rw [e]; rfl

/-- **At A's level one expression carves exactly half of the interior, at every departure.** -/
theorem iotaE_top_half {p : Point} (hp : p.2 = 1) (hr : p.1 ≠ 0) : iotaE {p} = 1 / 2 := by
  have hK : MeasurableSet (cone \ exprInterior {p}) := carvedBy_measurable p
  have hpre : volume (mirror ⁻¹' (cone \ exprInterior {p})) = volume (cone \ exprInterior {p}) :=
    mirror_measurePreserving.measure_preimage hK.nullMeasurableSet
  have hcover : cone ⊆ (cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p})) ∪
      {q : Point | inner ℝ q.1 p.1 = 0} := by
    intro q hq
    rcases lt_trichotomy (inner ℝ q.1 p.1) 0 with h | h | h
    · left; left; rw [carved_top_eq hp]; exact ⟨hq, h⟩
    · right; exact h
    · left; right
      rw [Set.mem_preimage, carved_top_eq hp]
      refine ⟨?_, ?_⟩
      · obtain ⟨a, b, c⟩ := hq
        refine ⟨a, b, ?_⟩
        show ‖-q.1‖ ≤ 1 - q.2
        rw [norm_neg]; exact c
      · show inner ℝ (-q.1) p.1 < 0
        rw [inner_neg_left]; linarith
  have hle : volume cone ≤ 2 * volume (cone \ exprInterior {p}) := by
    calc volume cone ≤ volume ((cone \ exprInterior {p}) ∪ (mirror ⁻¹' (cone \ exprInterior {p}))
          ∪ {q : Point | inner ℝ q.1 p.1 = 0}) := measure_mono hcover
      _ ≤ volume (cone \ exprInterior {p}) + volume (mirror ⁻¹' (cone \ exprInterior {p})) +
          volume {q : Point | inner ℝ q.1 p.1 = 0} :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = 2 * volume (cone \ exprInterior {p}) := by rw [hpre, plane_null hr, add_zero, two_mul]
  have hge := carved_single_le_half p (show p ∈ slab from ⟨by rw [hp]; norm_num, le_of_eq hp⟩)
  have heq : 2 * volume (cone \ exprInterior {p}) = volume cone := le_antisymm hge hle
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, volume_cone, ENNReal.toReal_ofReal (by positivity)] at hreal
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at hreal
  unfold iotaE irv
  rw [div_eq_iff (by positivity)]
  linarith

/-- **Two opposite expressions at A's level carve the whole interior, at any departures.** -/
theorem iotaE_top_pair {p p' : Point} (hp : p.2 = 1) (hp' : p'.2 = 1) (hr : p.1 ≠ 0) {c : ℝ}
    (hc : 0 < c) (hopp : p'.1 = (-c) • p.1) : iotaE {p, p'} = 1 := by
  apply le_antisymm (iotaE_mem _).2
  have hcover : cone ⊆ (cone \ exprInterior {p, p'}) ∪ {q : Point | inner ℝ q.1 p.1 = 0} := by
    intro q hq
    by_cases h0 : inner ℝ q.1 p.1 = 0
    · right; exact h0
    · left
      refine ⟨hq, fun hI => ?_⟩
      have h1 := hI.2 p (Set.mem_insert p _)
      have h2 := hI.2 p' (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) at h1
      change 0 ≤ inner ℝ q.1 p'.1 + (1 - q.2) * (1 - p'.2) at h2
      rw [hp, sub_self, mul_zero, add_zero] at h1
      rw [hp', sub_self, mul_zero, add_zero, hopp, real_inner_smul_right] at h2
      have h3 : inner ℝ q.1 p.1 ≤ 0 := by
        by_contra hneg
        push_neg at hneg
        have := mul_pos hc hneg
        linarith
      exact h0 (le_antisymm h3 h1)
  have hle : volume cone ≤ volume (cone \ exprInterior {p, p'}) :=
    calc volume cone ≤ volume ((cone \ exprInterior {p, p'}) ∪ {q : Point | inner ℝ q.1 p.1 = 0}) :=
          measure_mono hcover
      _ ≤ volume (cone \ exprInterior {p, p'}) + volume {q : Point | inner ℝ q.1 p.1 = 0} :=
          measure_union_le _ _
      _ = volume (cone \ exprInterior {p, p'}) := by rw [plane_null hr, add_zero]
  have h := ENNReal.toReal_mono (carved_finite _) hle
  rw [volume_cone, ENNReal.toReal_ofReal (by positivity)] at h
  unfold iotaE irv
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **For the content model: a content at A's level holds ι at exactly ½, whatever its
departure** (all other contents absent). -/
theorem Rays.iota_top_half [DecidableEq C] (R : Rays C) (c : C) (h1 : R.ht c = 1) {t : ℝ}
    (ht : 0 < t) : R.iota (single c t) = 1 / 2 := by
  have e : R.iota (single c t) = iotaE {R.place c t} := by
    unfold Rays.iota iotaE irv; rw [R.interior_single]
  rw [e]
  apply iotaE_top_half (R.place_snd c t ▸ h1)
  intro h0
  have hn := R.norm_place c ht.le
  rw [h0, norm_zero, h1] at hn
  linarith

end

end Obelisk.Deep2.G4

/-! # PART C (copy of G8.lean) -/

/-!
# Deep pass 2, wave 3, finalist D03 (file G8). PROPOSED research, NOT Obelisk theory.

"Ceilings of the interior": what part of the ruled interior residual (CANON 3b) can never be carved,
and exactly when all of it can. Dossier: `deep-pass-2/W3/D03.md`.

ADDED names (no ruling supplies them): `protectedSet`, `innerCone`, `quadrantCone`, `e1` (the
output pole's unit vector, a label only, like Breakthrough's `e0`), `Ra`, `Rb` (the two coordinate
reflections), `topDirs`, `InOpenHalfPlane`. Nothing selects a driving law, drawing rule,
normalization, measurement method or work law. Nothing computes or sets A. `iotaE` is never a
reading and enters no L3, V or State Law.

Copied verbatim (no `.olean` exists for the pass-2 wave-1 files): `innerCone`, `innerCone_isClosed`,
`innerCone_subset_cone`, `innerCone_subset_interior`, `volume_innerCone`, `irv_le_never_full`
(P02DynamicsClass.lean, P02-c), `exprInterior_isClosed` (P07Stigmergy.lean).

New here:
* `protectedSet_subset_interior`: one lemma that contains the protected core and the protected wedge.
* `iotaE_eq`: ι = 1 − vol(I)/vol(cone); `iotaE_le_of_subset`: every protected set gives a ceiling.
* `iotaE_le_radial`, `iotaE_le_relDeparture`: the radial ceiling ι ≤ 1 − 1/(1 + ρ_max)², real form,
  and on the approved `Placement` in relative departure.
* `volume_cone_le_four`, `iotaE_le_three_quarters`, `iotaE_le_three_quarters_poles`: the
  quarter-turn ceiling ¾ (the S49 pole grid supplies the reflections).
* `volume_exprInterior_eq_zero`, `iotaE_eq_one_of_not_halfPlane`, `iotaE_lt_one_of_halfPlane`,
  `iotaE_eq_one_iff`: the exact exhaustion criterion (ι = 1 iff the A-level directions lie in no
  open half-plane), with `iotaE_lt_one_below_A` and `iotaE_eq_one_of_opposed` as corollaries, and
  `pole_exhaustion` (ADDED names `IsPole`, `PoleAt`): with A-level places on poles only, ι = 1 iff
  an opposed pole pair is present at A's level.
* `silenced_of_mem_Cdir`: silencing as a corollary of the ruled certificate (not new).
* Models: `model_full`, `model_quarter`, `model_radial`.
-/

namespace Obelisk.Deep2.G8

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough Filter Topology

noncomputable section

variable {Ct Ex : Type*}

/-! ## 0. Shared facts about the interior -/

lemma exprInterior_isClosed (X : Set Point) : IsClosed (exprInterior X) := by
  rw [exprInterior_eq_dualIn]; exact dualIn_isClosed _

lemma exprInterior_subset_cone (X : Set Point) : exprInterior X ⊆ cone := fun _ hq => hq.1

/-- The interior is convex (an intersection of the cone with half-spaces). -/
theorem convex_exprInterior (X : Set Point) : Convex ℝ (exprInterior X) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨convex_cone hq₁.1 hq₂.1 ha hb hab, fun p hp => ?_⟩
  have h1 := hq₁.2 p hp
  have h2 := hq₂.2 p hp
  rw [pair_comm] at h1 h2 ⊢
  rw [pair_fromA_comb p q₁ q₂ a b hab]
  exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

lemma volume_exprInterior_ne_top (X : Set Point) : volume (exprInterior X) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
    (measure_mono (exprInterior_subset_cone X))

lemma volume_cone_toReal : (volume cone).toReal = π / 3 := by
  rw [volume_cone, ENNReal.toReal_ofReal (by positivity)]

lemma vol_carved_add (X : Set Point) :
    volume (cone \ exprInterior X) + volume (exprInterior X) = volume cone := by
  rw [← measure_union Set.disjoint_sdiff_left (exprInterior_isClosed X).measurableSet,
    Set.sdiff_union_of_subset (exprInterior_subset_cone X)]

lemma irv_add (X : Set Point) : irv X + (volume (exprInterior X)).toReal = π / 3 := by
  have h := congrArg ENNReal.toReal (vol_carved_add X)
  rwa [ENNReal.toReal_add (carved_finite X) (volume_exprInterior_ne_top X),
    volume_cone_toReal] at h

/-- ι is one minus the uncarved share: `ι = 1 − vol(I)/vol(cone)`. -/
theorem iotaE_eq (X : Set Point) :
    iotaE X = 1 - (volume (exprInterior X)).toReal / (π / 3) := by
  have hpi : (π / 3) ≠ 0 := by positivity
  unfold iotaE
  rw [eq_sub_iff_add_eq, ← add_div, irv_add, div_self hpi]

/-- Every protected set (a set of places no expression of `X` opposes) gives a ceiling. -/
theorem iotaE_le_of_subset {S X : Set Point} (hS : S ⊆ exprInterior X) :
    iotaE X ≤ 1 - (volume S).toReal / (π / 3) := by
  have hpi : 0 < π / 3 := by positivity
  have key : (volume S).toReal ≤ (volume (exprInterior X)).toReal :=
    ENNReal.toReal_mono (volume_exprInterior_ne_top X) (measure_mono hS)
  rw [iotaE_eq]
  have := div_le_div_of_nonneg_right key hpi.le
  linarith

/-! ## 1. The joint protected set: one lemma for the core and the wedge -/

/-- ADDED name. For a set `U` of horizontal directions and a level `a`: the places `q` of the cone
with `⟨x_q, u⟩ ≥ −a·(1 − h_q)` for every `u ∈ U`. (`a = 0`: the protected wedge of `U`; `U` = the
unit circle: the inner cone of slope `a`.) -/
def protectedSet (U : Set Plane) (a : ℝ) : Set Point :=
  {q | q ∈ cone ∧ ∀ u ∈ U, -(a * (1 - q.2)) ≤ inner ℝ q.1 u}

/-- **Joint protection.** If every place of `X` is either on/inside the surface, or departs along
a direction `u ∈ U` with `a · axisDist ≤ 1 − h` (relative departure at most `1/a − 1` when
`‖u‖ = 1`), then the protected set of `(U, a)` is never carved. -/
theorem protectedSet_subset_interior {U : Set Plane} {a : ℝ} (X : Set Point)
    (hX : ∀ p ∈ X, p ∈ cone ∨
      (p.2 ≤ 1 ∧ ∃ r : ℝ, ∃ u ∈ U, 0 ≤ r ∧ p.1 = r • u ∧ a * r ≤ 1 - p.2)) :
    protectedSet U a ⊆ exprInterior X := by
  rintro q ⟨hq, hU⟩
  refine ⟨hq, fun p hp => ?_⟩
  rcases hX p hp with hpc | ⟨_, r, u, hu, hr, hpu, har⟩
  · exact cone_accepts hq hpc
  · change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
    rw [hpu, real_inner_smul_right]
    have h1 := hU u hu
    have hs : 0 ≤ 1 - q.2 := by linarith [hq.2.1]
    nlinarith [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left har hs]

/-! ## 2. The radial ceiling (P02-c / P07-c core, assembled) -/

/-- ADDED name (P02, verbatim): the inner cone of slope `ρ` about the axis, apex at A. -/
def innerCone (ρ : ℝ) : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ ρ * (1 - p.2)}

lemma innerCone_isClosed (ρ : ℝ) : IsClosed (innerCone ρ) :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_fst)
        (continuous_const.mul (continuous_const.sub continuous_snd))))

lemma innerCone_subset_cone {ρ : ℝ} (hρ1 : ρ ≤ 1) : innerCone ρ ⊆ cone := by
  rintro q ⟨h0, h1, hq⟩
  refine ⟨h0, h1, ?_⟩
  have : ρ * (1 - q.2) ≤ 1 * (1 - q.2) := mul_le_mul_of_nonneg_right hρ1 (by linarith)
  show ‖q.1‖ ≤ 1 - q.2
  linarith

/-- Protected core (P02-c, verbatim). -/
theorem innerCone_subset_interior {ρ : ℝ} (hρ1 : ρ ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ρ * ‖p.1‖ ≤ 1 - p.2) : innerCone ρ ⊆ exprInterior X := by
  intro q hqI
  have hq := innerCone_subset_cone hρ1 hqI
  obtain ⟨_, _, hqr⟩ := hqI
  refine ⟨hq, fun p hp => ?_⟩
  obtain ⟨_, hpr⟩ := hX p hp
  change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  have hcs := abs_real_inner_le_norm q.1 p.1
  have hn := neg_abs_le (inner ℝ q.1 p.1)
  have hq1 : 0 ≤ 1 - q.2 := by linarith [hq.2.1]
  have hkey : ‖q.1‖ * ‖p.1‖ ≤ (1 - q.2) * (1 - p.2) :=
    calc ‖q.1‖ * ‖p.1‖ ≤ ρ * (1 - q.2) * ‖p.1‖ := mul_le_mul_of_nonneg_right hqr (norm_nonneg _)
      _ = (1 - q.2) * (ρ * ‖p.1‖) := by ring
      _ ≤ (1 - q.2) * (1 - p.2) := mul_le_mul_of_nonneg_left hpr hq1
  linarith

theorem volume_innerCone {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    volume (innerCone ρ) = ENNReal.ofReal (ρ ^ 2 * (π / 3)) := by
  have := volume_slices (fun z => ρ * (1 - z)) (continuous_const.mul (continuous_const.sub
    continuous_id)) (fun z hz => mul_nonneg hρ0 (by linarith [hz.2]))
  rw [show innerCone ρ = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => ρ * (1 - z)) p.2}
    from rfl, this]
  congr 1
  have hI : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π = π / 3 := by
    simp only [intervalIntegral.integral_mul_const]
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
    simp only [sub_zero, sub_self] at h
    rw [h, integral_pow]; ring
  have hf : (fun z : ℝ => (ρ * (1 - z)) ^ 2 * π) = fun z => ρ ^ 2 * ((1 - z) ^ 2 * π) := by
    funext z; ring
  rw [hf, intervalIntegral.integral_const_mul, hI]

/-- **Radial ceiling, real form** (the assembly P07 left open as `iotaE_le_ceiling`): if every
place's ray from A is at least as steep as slope `ρ ∈ [0,1]`, then `ι ≤ 1 − ρ²`. -/
theorem iotaE_le_radial {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (X : Set Point)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ ρ * ‖p.1‖ ≤ 1 - p.2) : iotaE X ≤ 1 - ρ ^ 2 := by
  have h := iotaE_le_of_subset (innerCone_subset_interior hρ1 X hX)
  have hpi : (π / 3) ≠ 0 := by positivity
  rwa [volume_innerCone hρ0, ENNReal.toReal_ofReal (by positivity), mul_div_assoc,
    div_self hpi, mul_one] at h

/-- **Radial ceiling on the approved `Placement`, in relative departure.** If every expression's
departure is at most `m` times the cone's radius at its height (relative departure ≤ `m`), then
`ι ≤ 1 − 1/(1 + m)²`. -/
theorem iotaE_le_relDeparture (P : Placement Ct Ex) (S : Set Ex) {m : ℝ} (hm : 0 ≤ m)
    (hS : ∀ e ∈ S, (P.place e).departure ≤ m * coneRadius (P.place e).height) :
    iotaE (placesOf P S) ≤ 1 - 1 / (1 + m) ^ 2 := by
  have hpos : 0 < 1 + m := by linarith
  have hρ0 : 0 ≤ 1 / (1 + m) := by positivity
  have hρ1 : 1 / (1 + m) ≤ 1 := by rw [div_le_one hpos]; linarith
  have h := iotaE_le_radial hρ0 hρ1 (placesOf P S) ?_
  · rwa [div_pow, one_pow] at h
  · rintro _ ⟨e, he, rfl⟩
    have hd := hS e he
    have hm1 := (P.place e).height_mem
    refine ⟨hm1.2, ?_⟩
    have hn : ‖(pt P e).1‖ = (P.place e).axisDist := toPoint_axisDist _
    have h2 : (pt P e).2 = (P.place e).height := rfl
    rw [hn, h2, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
    unfold Place.departure coneRadius at hd
    nlinarith

/-! ## 3. The quarter-turn ceiling: contents between adjacent poles carve at most ¾ -/

/-- ADDED label: the output pole's unit vector (90°). Breakthrough's `e0` is the global pole (0°).
Which pole sits at 0° is labelling only (G29/S49). -/
def e1 : Plane := EuclideanSpace.single 1 1

lemma inner_e0 (y : Plane) : inner ℝ y e0 = y 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

lemma inner_e1 (y : Plane) : inner ℝ y e1 = y 1 := by
  simp [e1, EuclideanSpace.inner_single_right]

lemma inner_coords (y z : Plane) : inner ℝ y z = y 0 * z 0 + y 1 * z 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Reflection in the global axis (flips the output coordinate). -/
def Ra : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ e0).reflection

/-- Reflection in the output axis (flips the global coordinate). -/
def Rb : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ e1).reflection

lemma Ra_apply0 (y : Plane) : (Ra y) 0 = y 0 := by
  simp [Ra, Submodule.reflection_singleton_apply, e0, EuclideanSpace.inner_single_left]; ring

lemma Ra_apply1 (y : Plane) : (Ra y) 1 = -(y 1) := by
  simp [Ra, Submodule.reflection_singleton_apply, e0, EuclideanSpace.inner_single_left]

lemma Rb_apply0 (y : Plane) : (Rb y) 0 = -(y 0) := by
  simp [Rb, Submodule.reflection_singleton_apply, e1, EuclideanSpace.inner_single_left]

lemma Rb_apply1 (y : Plane) : (Rb y) 1 = y 1 := by
  simp [Rb, Submodule.reflection_singleton_apply, e1, EuclideanSpace.inner_single_left]; ring

/-- ADDED name. The quarter of the cone between the global and output poles. -/
def quadrantCone : Set Point := {q | q ∈ cone ∧ 0 ≤ inner ℝ q.1 e0 ∧ 0 ≤ inner ℝ q.1 e1}

lemma quadrantCone_isClosed : IsClosed quadrantCone := by
  show IsClosed (cone ∩ ({q : Point | 0 ≤ inner ℝ q.1 e0} ∩ {q : Point | 0 ≤ inner ℝ q.1 e1}))
  exact cone_isClosed.inter ((isClosed_le continuous_const (continuous_fst.inner continuous_const)).inter
    (isClosed_le continuous_const (continuous_fst.inner continuous_const)))

lemma quadrantCone_subset_cone : quadrantCone ⊆ cone := fun _ hq => hq.1

lemma mp_Ra : MeasurePreserving (Prod.map Ra (id : ℝ → ℝ)) volume volume :=
  (Ra.measurePreserving).prod (MeasurePreserving.id (volume : Measure ℝ))

lemma mp_Rb : MeasurePreserving (Prod.map Rb (id : ℝ → ℝ)) volume volume :=
  (Rb.measurePreserving).prod (MeasurePreserving.id (volume : Measure ℝ))

/-- The four reflected copies of the quarter cover the cone. -/
lemma cone_subset_cover : cone ⊆ ((quadrantCone ∪ (Prod.map Ra id ⁻¹' quadrantCone)) ∪
    (Prod.map Rb id ⁻¹' quadrantCone)) ∪ (mirror ⁻¹' quadrantCone) := by
  intro q hq
  obtain ⟨h0, h1, hn⟩ := hq
  rcases le_or_gt 0 (q.1 0) with ha | ha <;> rcases le_or_gt 0 (q.1 1) with hb | hb
  · refine Or.inl (Or.inl (Or.inl ⟨⟨h0, h1, hn⟩, ?_, ?_⟩))
    · rw [inner_e0]; exact ha
    · rw [inner_e1]; exact hb
  · refine Or.inl (Or.inl (Or.inr ⟨⟨h0, h1, ?_⟩, ?_, ?_⟩))
    · show ‖Ra q.1‖ ≤ 1 - q.2
      rw [LinearIsometryEquiv.norm_map]; exact hn
    · show 0 ≤ inner ℝ (Ra q.1) e0
      rw [inner_e0, Ra_apply0]; exact ha
    · show 0 ≤ inner ℝ (Ra q.1) e1
      rw [inner_e1, Ra_apply1]; linarith
  · refine Or.inl (Or.inr ⟨⟨h0, h1, ?_⟩, ?_, ?_⟩)
    · show ‖Rb q.1‖ ≤ 1 - q.2
      rw [LinearIsometryEquiv.norm_map]; exact hn
    · show 0 ≤ inner ℝ (Rb q.1) e0
      rw [inner_e0, Rb_apply0]; linarith
    · show 0 ≤ inner ℝ (Rb q.1) e1
      rw [inner_e1, Rb_apply1]; exact hb
  · refine Or.inr ⟨⟨h0, h1, ?_⟩, ?_, ?_⟩
    · show ‖-q.1‖ ≤ 1 - q.2
      rw [norm_neg]; exact hn
    · show 0 ≤ inner ℝ (-q.1) e0
      rw [inner_neg_left, inner_e0]; linarith
    · show 0 ≤ inner ℝ (-q.1) e1
      rw [inner_neg_left, inner_e1]; linarith

/-- The quarter holds at least a quarter of the cone's volume. -/
theorem volume_cone_le_four : volume cone ≤ 4 * volume quadrantCone := by
  have hm := quadrantCone_isClosed.measurableSet
  have hA : volume (Prod.map Ra id ⁻¹' quadrantCone) = volume quadrantCone :=
    mp_Ra.measure_preimage hm.nullMeasurableSet
  have hB : volume (Prod.map Rb id ⁻¹' quadrantCone) = volume quadrantCone :=
    mp_Rb.measure_preimage hm.nullMeasurableSet
  have hC : volume (mirror ⁻¹' quadrantCone) = volume quadrantCone :=
    mirror_measurePreserving.measure_preimage hm.nullMeasurableSet
  calc volume cone ≤ volume (((quadrantCone ∪ (Prod.map Ra id ⁻¹' quadrantCone)) ∪
        (Prod.map Rb id ⁻¹' quadrantCone)) ∪ (mirror ⁻¹' quadrantCone)) :=
        measure_mono cone_subset_cover
    _ ≤ volume ((quadrantCone ∪ (Prod.map Ra id ⁻¹' quadrantCone)) ∪
        (Prod.map Rb id ⁻¹' quadrantCone)) + volume (mirror ⁻¹' quadrantCone) :=
        measure_union_le _ _
    _ ≤ (volume (quadrantCone ∪ (Prod.map Ra id ⁻¹' quadrantCone)) +
        volume (Prod.map Rb id ⁻¹' quadrantCone)) + volume (mirror ⁻¹' quadrantCone) := by
        gcongr; exact measure_union_le _ _
    _ ≤ ((volume quadrantCone + volume (Prod.map Ra id ⁻¹' quadrantCone)) +
        volume (Prod.map Rb id ⁻¹' quadrantCone)) + volume (mirror ⁻¹' quadrantCone) := by
        gcongr; exact measure_union_le _ _
    _ = 4 * volume quadrantCone := by rw [hA, hB, hC]; ring

/-- **Quarter-turn ceiling (set form, then ¾).** If every departing place of `X` has its direction
in the closed quarter-turn between the global and output poles, the quarter of the cone on that
side is never carved, and `ι ≤ ¾`. -/
theorem iotaE_le_three_quarters (X : Set Point) (hX : ∀ p ∈ X, p.2 ≤ 1)
    (hdir : ∀ p ∈ X, p ∉ cone → 0 ≤ inner ℝ p.1 e0 ∧ 0 ≤ inner ℝ p.1 e1) :
    iotaE X ≤ 3 / 4 := by
  have hsub : quadrantCone ⊆ exprInterior X := by
    rintro q ⟨hq, hq0, hq1⟩
    refine ⟨hq, fun p hp => ?_⟩
    by_cases hpc : p ∈ cone
    · exact cone_accepts hq hpc
    · obtain ⟨hp0, hp1⟩ := hdir p hp hpc
      change 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
      rw [inner_e0] at hq0 hp0
      rw [inner_e1] at hq1 hp1
      rw [inner_coords]
      have := mul_nonneg (sub_nonneg.2 hq.2.1) (sub_nonneg.2 (hX p hp))
      nlinarith [mul_nonneg hq0 hp0, mul_nonneg hq1 hp1]
  have h := iotaE_le_of_subset hsub
  have hQ : volume quadrantCone ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cone]; exact ENNReal.ofReal_ne_top)
      (measure_mono quadrantCone_subset_cone)
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hQ) volume_cone_le_four
  rw [ENNReal.toReal_mul, volume_cone_toReal] at h4
  norm_num at h4
  have hpi : 0 < π / 3 := by positivity
  have h5 : 1 / 4 ≤ (volume quadrantCone).toReal / (π / 3) := by
    rw [le_div_iff₀ hpi]; linarith
  linarith

/-- **Quarter-turn ceiling on the approved `Placement`.** If every departing expression's
direction lies between the global pole (0°) and the output pole (90°), then `ι ≤ ¾`. -/
theorem iotaE_le_three_quarters_poles (P : Placement Ct Ex) (S : Set Ex)
    (hS : ∀ e ∈ S, 0 < (P.place e).departure →
      0 ≤ Real.Angle.cos (P.place e).direction ∧ 0 ≤ Real.Angle.sin (P.place e).direction) :
    iotaE (placesOf P S) ≤ 3 / 4 := by
  apply iotaE_le_three_quarters
  · rintro _ ⟨e, -, rfl⟩
    exact (P.place e).height_mem.2
  · rintro _ ⟨e, he, rfl⟩ hnc
    have hdep : 0 < (P.place e).departure := by
      rcases lt_or_eq_of_le ((P.place e).departure_nonneg (P.outside e)) with h | h
      · exact h
      · exact absurd ((toPoint_mem_cone_iff _ (P.outside e)).2 h.symm) hnc
    obtain ⟨hc, hs⟩ := hS e he hdep
    have hd := (P.place e).dist_nonneg
    have hc' : (dirVec (P.place e).direction) 0 = Real.Angle.cos (P.place e).direction := by
      simp [dirVec]
    have hs' : (dirVec (P.place e).direction) 1 = Real.Angle.sin (P.place e).direction := by
      simp [dirVec]
    refine ⟨?_, ?_⟩
    · show 0 ≤ inner ℝ ((P.place e).axisDist • dirVec (P.place e).direction) e0
      rw [real_inner_smul_left, inner_e0, hc']
      exact mul_nonneg hd hc
    · show 0 ≤ inner ℝ ((P.place e).axisDist • dirVec (P.place e).direction) e1
      rw [real_inner_smul_left, inner_e1, hs']
      exact mul_nonneg hd hs

/-! ## 4. Exhaustion: ι = 1 exactly when the A-level directions lie in no open half-plane -/

/-- ADDED name. The horizontal parts of the places of `X` at A's own level, off the axis (the apex
is reserved for A: review item 3). -/
def topDirs (X : Set Point) : Set Plane := {y | y ≠ 0 ∧ ((y, (1 : ℝ)) : Point) ∈ X}

/-- ADDED name. A set of horizontal vectors lies in an open half-plane bounded by a line through
the axis. -/
def InOpenHalfPlane (D : Set Plane) : Prop := ∃ v : Plane, ∀ y ∈ D, 0 < inner ℝ v y

/-- A closed convex set with no interior point has volume zero. -/
lemma volume_eq_zero_of_interior_empty {s : Set Point} (hc : Convex ℝ s) (hcl : IsClosed s)
    (hi : interior s = ∅) : volume s = 0 := by
  have hf : frontier s = s := by
    simp only [frontier, hcl.closure_eq, hi, Set.sdiff_empty]
  have h := hc.addHaar_frontier ((volume : Measure Plane).prod (volume : Measure ℝ))
  rw [hf] at h
  exact h

/-- **Exhaustion, sufficiency.** If the A-level directions lie in no open half-plane, the
uncarved interior has volume zero. No finiteness is needed. -/
theorem volume_exprInterior_eq_zero (X : Set Point) (hD : ¬ InOpenHalfPlane (topDirs X)) :
    volume (exprInterior X) = 0 := by
  apply volume_eq_zero_of_interior_empty (convex_exprInterior X) (exprInterior_isClosed X)
  by_contra hne
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hne
  apply hD
  refine ⟨q.1, fun y hy => ?_⟩
  obtain ⟨hy0, hyX⟩ := hy
  have hnhds : exprInterior X ∈ 𝓝 q := mem_interior_iff_mem_nhds.mp hq
  have hc : Continuous (fun t : ℝ => q - t • (((y, (0 : ℝ)) : Point))) := by fun_prop
  have hcont : Tendsto (fun t : ℝ => q - t • (((y, (0 : ℝ)) : Point))) (𝓝 0) (𝓝 q) := by
    simpa using hc.tendsto 0
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q - t • (((y, (0 : ℝ)) : Point)) ∈ exprInterior X :=
    (tendsto_nhdsWithin_of_tendsto_nhds hcont).eventually_mem hnhds
  obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have htpos' : 0 < t := htpos
  have h := ht.2 _ hyX
  change 0 ≤ inner ℝ (q - t • ((y, (0 : ℝ)) : Point)).1 y +
    (1 - (q - t • ((y, (0 : ℝ)) : Point)).2) * (1 - 1) at h
  simp only [Prod.fst_sub, Prod.smul_fst, sub_self, mul_zero, add_zero, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hn : 0 < ‖y‖ ^ 2 := by
    have := norm_pos_iff.mpr hy0
    positivity
  nlinarith [mul_pos htpos' hn]

theorem iotaE_eq_one_of_not_halfPlane (X : Set Point) (hD : ¬ InOpenHalfPlane (topDirs X)) :
    iotaE X = 1 := by
  rw [iotaE_eq, volume_exprInterior_eq_zero X hD]
  simp

lemma eventually_pos_affine {a b : ℝ} (h : 0 < b ∨ (b = 0 ∧ 0 < a)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε * a + b := by
  rcases h with hb | ⟨hb, ha⟩
  · have hc : Continuous (fun ε : ℝ => ε * a + b) := by fun_prop
    have : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ε * a + b :=
      (hc.tendsto 0).eventually_const_lt (by simpa using hb)
    exact eventually_nhdsWithin_of_eventually_nhds this
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hb, add_zero]
    exact mul_pos hε ha

lemma continuous_pair_left (p : Point) : Continuous fun q : Point => pair (fromA q) (fromA p) := by
  show Continuous fun q : Point => inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)
  exact (continuous_fst.inner continuous_const).add
    ((continuous_const.sub continuous_snd).mul continuous_const)

/-- **Exhaustion, necessity (finite states).** If the A-level directions lie in some open
half-plane, a nonempty open piece of the cone stays uncarved: `ι < 1`. -/
theorem iotaE_lt_one_of_halfPlane (X : Set Point) (hfin : X.Finite)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ (p.2 = 1 → p.1 ≠ 0)) (hD : InOpenHalfPlane (topDirs X)) :
    iotaE X < 1 := by
  obtain ⟨v, hv⟩ := hD
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ X, 0 < ε * inner ℝ v p.1 + (1 / 2) * (1 - p.2) := by
    refine (hfin.eventually_all).2 (fun p hp => eventually_pos_affine ?_)
    rcases lt_or_eq_of_le (hX p hp).1 with hlt | heq
    · left; nlinarith
    · right
      refine ⟨by rw [heq]; ring, ?_⟩
      apply hv
      refine ⟨(hX p hp).2 heq, ?_⟩
      rw [show ((p.1, (1 : ℝ)) : Point) = p from Prod.ext rfl heq.symm]
      exact hp
  have hcv : Continuous (fun ε : ℝ => ε * ‖v‖) := by fun_prop
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * ‖v‖ < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hcv.tendsto 0).eventually_lt_const (by norm_num))
  obtain ⟨ε, ⟨hεX, hεv⟩, hεpos⟩ := ((hev.and hsmall).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hεpos
  let U : Set Point := {q | 0 < q.2} ∩ ({q | q.2 < 1} ∩ ({q | ‖q.1‖ < 1 - q.2} ∩
    ⋂ p ∈ X, {q | 0 < pair (fromA q) (fromA p)}))
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_fst)
          (continuous_const.sub continuous_snd)).inter
          (hfin.isOpen_biInter fun p _ => isOpen_lt continuous_const (continuous_pair_left p))))
  have hUsub : U ⊆ exprInterior X := by
    rintro q ⟨h0, h1, h2, h3⟩
    refine ⟨⟨h0.le, h1.le, h2.le⟩, fun p hp => ?_⟩
    have := Set.mem_iInter₂.mp h3 p hp
    exact le_of_lt this
  have hq0 : ((ε • v, (1 / 2 : ℝ)) : Point) ∈ U := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · show ‖ε • v‖ < 1 - 1 / 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      linarith
    · refine Set.mem_iInter₂.mpr (fun p hp => ?_)
      show 0 < inner ℝ (ε • v) p.1 + (1 - 1 / 2) * (1 - p.2)
      rw [real_inner_smul_left]
      have := hεX p hp
      linarith
  have hpos : 0 < volume (exprInterior X) :=
    lt_of_lt_of_le (hUo.measure_pos volume ⟨_, hq0⟩) (measure_mono hUsub)
  have hpos' : 0 < (volume (exprInterior X)).toReal :=
    ENNReal.toReal_pos hpos.ne' (volume_exprInterior_ne_top X)
  rw [iotaE_eq]
  have hpi : 0 < π / 3 := by positivity
  have := div_pos hpos' hpi
  linarith

/-- **Exhaustion criterion (finite states).** `ι = 1` exactly when the directions of the places at
A's own level lie in no open half-plane. -/
theorem iotaE_eq_one_iff (X : Set Point) (hfin : X.Finite)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ (p.2 = 1 → p.1 ≠ 0)) :
    iotaE X = 1 ↔ ¬ InOpenHalfPlane (topDirs X) :=
  ⟨fun h hD => (iotaE_lt_one_of_halfPlane X hfin hX hD).ne h,
    iotaE_eq_one_of_not_halfPlane X⟩

/-- **Never fully carved below A's level** (finite states). -/
theorem iotaE_lt_one_below_A (X : Set Point) (hfin : X.Finite) (hX : ∀ p ∈ X, p.2 < 1) :
    iotaE X < 1 :=
  iotaE_lt_one_of_halfPlane X hfin
    (fun p hp => ⟨(hX p hp).le, fun h => absurd h (hX p hp).ne⟩)
    ⟨0, fun _y hy => absurd (hX _ hy.2) (lt_irrefl _)⟩

/-- **An opposed pair at A's level exhausts the interior** (e.g. input with output, or local with
global, both at A's own level; any departure). -/
theorem iotaE_eq_one_of_opposed (X : Set Point) {y : Plane} (hy : y ≠ 0)
    (h1 : ((y, (1 : ℝ)) : Point) ∈ X) (h2 : ((-y, (1 : ℝ)) : Point) ∈ X) : iotaE X = 1 := by
  apply iotaE_eq_one_of_not_halfPlane
  rintro ⟨v, hv⟩
  have a := hv y ⟨hy, h1⟩
  have b := hv (-y) ⟨neg_ne_zero.mpr hy, h2⟩
  rw [inner_neg_right] at b
  linarith

/-- ADDED name: the four pole unit vectors, a quarter-turn apart (G29/S49 labels): global `e0`,
local `-e0`, output `e1`, input `-e1`. -/
def IsPole (u : Plane) : Prop := u = e0 ∨ u = -e0 ∨ u = e1 ∨ u = -e1

/-- ADDED name: some place of `X` at A's own level departs in pole direction `u`. -/
def PoleAt (X : Set Point) (u : Plane) : Prop := ∃ y ∈ topDirs X, ∃ r : ℝ, 0 < r ∧ y = r • u

lemma inner_v_e0 (s0 s1 : ℝ) : inner ℝ (s0 • e0 + s1 • e1) e0 = s0 := by
  rw [inner_e0]; simp [e0, e1]

lemma inner_v_e1 (s0 s1 : ℝ) : inner ℝ (s0 • e0 + s1 • e1) e1 = s1 := by
  rw [inner_e1]; simp [e0, e1]

/-- **Pole form of exhaustion.** If every place at A's own level lies on a pole direction, then
`ι = 1` exactly when some pole and its opposite pole both carry a place at A's level (global with
local, or output with input). Adjacent poles alone never exhaust. -/
theorem pole_exhaustion (X : Set Point) (hfin : X.Finite)
    (hX : ∀ p ∈ X, p.2 ≤ 1 ∧ (p.2 = 1 → p.1 ≠ 0))
    (hpole : ∀ y ∈ topDirs X, ∃ r : ℝ, 0 < r ∧ ∃ u, IsPole u ∧ y = r • u) :
    iotaE X = 1 ↔ ∃ u, IsPole u ∧ PoleAt X u ∧ PoleAt X (-u) := by
  rw [iotaE_eq_one_iff X hfin hX]
  constructor
  · intro hD
    by_contra hno
    apply hD
    have hn0 : ¬ (PoleAt X e0 ∧ PoleAt X (-e0)) := fun h => hno ⟨e0, Or.inl rfl, h⟩
    have hn1 : ¬ (PoleAt X e1 ∧ PoleAt X (-e1)) :=
      fun h => hno ⟨e1, Or.inr (Or.inr (Or.inl rfl)), h⟩
    obtain ⟨s0, hs0a, hs0b⟩ : ∃ s0 : ℝ, (PoleAt X e0 → s0 = 1) ∧ (PoleAt X (-e0) → s0 = -1) := by
      by_cases h : PoleAt X (-e0)
      · exact ⟨-1, fun h' => absurd ⟨h', h⟩ hn0, fun _ => rfl⟩
      · exact ⟨1, fun _ => rfl, fun h' => absurd h' h⟩
    obtain ⟨s1, hs1a, hs1b⟩ : ∃ s1 : ℝ, (PoleAt X e1 → s1 = 1) ∧ (PoleAt X (-e1) → s1 = -1) := by
      by_cases h : PoleAt X (-e1)
      · exact ⟨-1, fun h' => absurd ⟨h', h⟩ hn1, fun _ => rfl⟩
      · exact ⟨1, fun _ => rfl, fun h' => absurd h' h⟩
    refine ⟨s0 • e0 + s1 • e1, fun y hy => ?_⟩
    obtain ⟨r, hr, u, hu, rfl⟩ := hpole y hy
    rw [real_inner_smul_right]
    apply mul_pos hr
    rcases hu with rfl | rfl | rfl | rfl
    · rw [inner_v_e0, hs0a ⟨_, hy, r, hr, rfl⟩]; norm_num
    · rw [inner_neg_right, inner_v_e0, hs0b ⟨_, hy, r, hr, rfl⟩]; norm_num
    · rw [inner_v_e1, hs1a ⟨_, hy, r, hr, rfl⟩]; norm_num
    · rw [inner_neg_right, inner_v_e1, hs1b ⟨_, hy, r, hr, rfl⟩]; norm_num
  · rintro ⟨u, -, ⟨y1, hy1, r1, hr1, rfl⟩, ⟨y2, hy2, r2, hr2, rfl⟩⟩ ⟨v, hv⟩
    have a := hv _ hy1
    have b := hv _ hy2
    rw [real_inner_smul_right] at a b
    rw [inner_neg_right] at b
    have h1 : 0 < inner ℝ v u := pos_of_mul_pos_right a hr1.le
    have h2 : 0 < -inner ℝ v u := pos_of_mul_pos_right b hr2.le
    linarith

/-! ## 5. Silencing (a corollary of the ruled certificate; not new) -/

/-- A place whose direction from A is already in `Cdir X` changes nothing: it is silenced. -/
theorem silenced_of_mem_Cdir {X : Set Point} {p : Point} (hp : p ∈ Cdir X) :
    irv (insert p X) = irv X :=
  le_antisymm (irv_certificate (Set.insert_subset hp (Cdir.le_closure X)))
    (irv_le_of_subset (exprInterior_anti (Set.subset_insert p X)))

/-! ## 6. Models (non-vacuity) -/

lemma e0_ne_zero : e0 ≠ 0 := by
  intro h; have := norm_e0; rw [h, norm_zero] at this; norm_num at this

lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have : (e1 : Plane) 1 = 0 := by rw [h]; rfl
  simp [e1] at this

/-- Global (0°) at A's own level, distance 1 from the axis. -/
def pG : Point := (e0, 1)
/-- Local (180°) at A's own level. -/
def pL : Point := (-e0, 1)
/-- Output (90°) at A's own level. -/
def pO : Point := (e1, 1)

/-- **Model: full carving.** Global and local at A's own level: `ι = 1`. -/
theorem model_full : iotaE ({pG, pL} : Set Point) = 1 :=
  iotaE_eq_one_of_opposed _ e0_ne_zero (Or.inl rfl) (Or.inr rfl)

/-- **Model: the quarter-turn ceiling and strict non-exhaustion are both satisfiable.** Global and
output at A's own level: `ι ≤ ¾` and `ι < 1`. -/
theorem model_quarter :
    iotaE ({pG, pO} : Set Point) ≤ 3 / 4 ∧ iotaE ({pG, pO} : Set Point) < 1 := by
  have h00 : inner ℝ e0 e0 = 1 := by rw [inner_e0]; simp [e0]
  have h01 : inner ℝ e0 e1 = 0 := by rw [inner_e1]; simp [e0]
  have h10 : inner ℝ e1 e0 = 0 := by rw [inner_e0]; simp [e1]
  have h11 : inner ℝ e1 e1 = 1 := by rw [inner_e1]; simp [e1]
  refine ⟨?_, ?_⟩
  · apply iotaE_le_three_quarters
    · rintro p (rfl | rfl) <;> norm_num [pG, pO]
    · rintro p (rfl | rfl) _
      · show 0 ≤ inner ℝ e0 e0 ∧ 0 ≤ inner ℝ e0 e1
        rw [h00, h01]; norm_num
      · show 0 ≤ inner ℝ e1 e0 ∧ 0 ≤ inner ℝ e1 e1
        rw [h10, h11]; norm_num
  · apply iotaE_lt_one_of_halfPlane _ ((Set.finite_singleton _).insert _)
    · rintro p (rfl | rfl)
      · exact ⟨le_refl _, fun _ => e0_ne_zero⟩
      · exact ⟨le_refl _, fun _ => e1_ne_zero⟩
    · refine ⟨e0 + e1, fun y hy => ?_⟩
      rcases hy.2 with h | h
      · have : y = e0 := (Prod.mk.inj h).1
        rw [this, inner_add_left, h00, h10]
        norm_num
      · have : y = e1 := (Prod.mk.inj h).1
        rw [this, inner_add_left, h01, h11]
        norm_num

/-- **Model: the radial ceiling on the approved `Placement`.** Breakthrough's model `MA` (one
content at height 0, global direction, departure 1 = relative departure 1) has `0 < ι ≤ ¾`. -/
theorem model_radial :
    0 < iotaE (placesOf MA Set.univ) ∧ iotaE (placesOf MA Set.univ) ≤ 3 / 4 := by
  refine ⟨div_pos modelA_irv_start (by positivity), ?_⟩
  have h := iotaE_le_relDeparture MA Set.univ (m := 1) zero_le_one (fun e _ => by
    show plA.departure ≤ 1 * coneRadius plA.height
    rw [plA_dep]; norm_num [coneRadius, plA])
  norm_num at h
  linarith


end

end Obelisk.Deep2.G8

/-!
# PART D. The composite (wave 5): A's level is the one switch. PROPOSED, NOT Obelisk theory.

Parts A, B and C above are verbatim copies of `Deep2/G1.lean` (finalist D10, the polar state
space; its two `sorry` statements are REMOVED here, so this file has no `sorry`), `Deep2/G4.lean`
(finalist D04) and `Deep2/G8.lean` (finalist D03, the full-carving criterion).

The composite joins them. For a fixed finite set of contents, each on its own ray (A10 across
moments, ruled), ONE condition decides four separate questions:

* R-a (a ruling QUESTION for Will, used here only as a hypothesis, never as theory): every content
  ray lies strictly below A's level.

R-a holds iff
1. the interior share is controlled by the largest departure (D04 `Rays.ctrl_iff`);
2. H1's "limit zero" form agrees inside and outside (hull candidate), for every run (D04);
3. H1's "liminf zero" form agrees inside and outside (hull candidate), for every run (D04);
4. the polar state space S# (D10's candidate drawing) is an admissible state space (finite
   volume) at every admissible profile (`polar_admissible_iff`, joining G1's two admissibility
   theorems).
And R-a implies
5. the interior is never fully carved, at any profile (`iota_lt_one_of_Ra`). Exactly: full carving
   happens at some profile iff the directions of the A-level rays lie in no open half-plane
   (`full_carving_iff`, the profile form of D03's criterion), so it needs at least two contents at
   A's level (`full_carving_needs_two`);
6. under the polar candidate too, the gap and the interior share tend to zero together, in both
   the "limit zero" and the "liminf zero" forms (`polar_limit_forms_agree`). This is
   UNCONDITIONAL: it uses the crude dilation law `gapPolar_le_dilation` (new here, proved:
   gap# ≤ (H² − 1)·π/3 when every place reaches at most `H` cone radii from the axis), the hull
   lower control from Part B, and hull ⊆ S#. Neither of D10's two size laws is needed for it.
Of D10's two size laws (both `sorry` in G1.lean), the sharp reverse law gap# ≤ H²·IRV is PROVED
here (`gapPolar_le_sq_mul_irv'`, `gapPolar_le_sq_mul_irv`, section D4). The exchange law
IRV ≤ 2·gap# is NOT proved in Lean and is not stated in this file; it stays a paper result.
Without R-a, one content at A's level keeps ι at exactly ½ at every departure while S# has
infinite volume (`fault_at_level`). The exterior face of the same switch is already in the approved
encoding (A12 + A13): content at A's level is never fully compatible, yet its departure has
infimum 0 (`top_never_full`, `top_departure_inf`, copied from the wave-4 attack scratch file).

ADDED, beyond Parts A–C: the names `gapP` (the gap of a profile under the polar candidate),
`topRayDirs` (the directions of the A-level rays), `polarP` (the polar of a planar set) and `baseK`
(the reflected base figure of the uncarved interior); the bundling theorems. Runs are indexed by ℕ
(ADDED reading of S46's order of moments, inherited from G4). No drawing rule, normalization,
driving law, measurement or H1 encoding is selected. Nothing computes or sets A (S41). ι is never a
reading.
-/

namespace Obelisk.Deep2.Breakthrough2

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough Filter Topology
open scoped Pointwise

noncomputable section

variable {C : Type*} [Fintype C]

/-! ## D1. Leg 4, the switch (legs 1–4), leg 5 and the fault -/

/-- Leg 4: the polar state space is admissible at every admissible profile iff R-a. -/
theorem polar_admissible_iff (R : G4.Rays C) :
    (∀ d : C → ℝ, G4.Adm d → volume (G1.polarDrawn (R.state d)) ≠ ⊤) ↔ ∀ c, R.ht c < 1 := by
  classical
  constructor
  · intro H c
    by_contra hc
    have h1 : R.ht c = 1 := le_antisymm (R.ht_mem c).2 (not_lt.1 hc)
    have hmem : R.place c 1 ∈ R.state (G4.single c 1) := ⟨c, by simp [G4.single]⟩
    have hx : (R.place c 1).1 ≠ 0 := by
      intro h0
      have hn := R.norm_place c (zero_le_one)
      rw [h0, norm_zero, h1] at hn
      linarith
    exact H _ (G4.single_adm c zero_le_one)
      (G1.polarDrawn_volume_top_of_level hmem (R.place_snd c 1 ▸ h1) hx)
  · intro hRa d _
    refine G1.polarDrawn_volume_ne_top (Set.finite_range _) ?_
    rintro _ ⟨c, rfl⟩
    exact hRa c

/-- **The switch (Lean).** For a fixed finite content set, four statements about four different
parts of the theory are each equivalent to R-a. -/
theorem a_level_switch [Nonempty C] (R : G4.Rays C) :
    ((∀ c, R.ht c < 1) ↔ G4.Ctrl (G4.dmax (C := C)) R.iota) ∧
    ((∀ c, R.ht c < 1) ↔ ∀ run : ℕ → C → ℝ, (∀ s, G4.Adm (run s)) →
      ((G4.LimZero fun s => R.gap (run s)) ↔ (G4.LimZero fun s => R.iota (run s)))) ∧
    ((∀ c, R.ht c < 1) ↔ ∀ run : ℕ → C → ℝ, (∀ s, G4.Adm (run s)) →
      ((G4.LiminfZero fun s => R.gap (run s)) ↔ (G4.LiminfZero fun s => R.iota (run s)))) ∧
    ((∀ c, R.ht c < 1) ↔
      ∀ d : C → ℝ, G4.Adm d → volume (G1.polarDrawn (R.state d)) ≠ ⊤) :=
  ⟨R.ctrl_iff.symm, R.limit_forms_agree_iff.symm, R.liminf_forms_agree_iff.symm,
    (polar_admissible_iff R).symm⟩

/-- Leg 5: under R-a the interior is never fully carved, at any admissible profile. -/
theorem iota_lt_one_of_Ra [Nonempty C] (R : G4.Rays C) (hRa : ∀ c, R.ht c < 1) {d : C → ℝ}
    (hd : G4.Adm d) : R.iota d < 1 := by
  set kc : C → ℝ := fun c => (1 - R.ht c) / (1 - R.ht c + d c) with hkc
  have hkc_pos : ∀ c, 0 < kc c := fun c => by
    have := hRa c; have := hd c
    exact div_pos (by linarith) (by linarith)
  have hkc_le : ∀ c, kc c ≤ 1 := fun c => by
    have := hRa c; have := hd c
    rw [hkc, div_le_one (by linarith)]; linarith
  set k : ℝ := Finset.univ.inf' Finset.univ_nonempty kc with hk
  have hk0 : 0 < k := (Finset.lt_inf'_iff _).2 fun c _ => hkc_pos c
  have hkle : ∀ c, k ≤ kc c := fun c => Finset.inf'_le _ (Finset.mem_univ c)
  have hk1 : k ≤ 1 := by
    obtain ⟨c⟩ := (inferInstance : Nonempty C)
    exact (hkle c).trans (hkc_le c)
  have hX : ∀ p ∈ R.state d, p.2 ≤ 1 ∧ k * ‖p.1‖ ≤ 1 - p.2 := by
    rintro _ ⟨c, rfl⟩
    refine ⟨(R.ht_mem c).2, ?_⟩
    rw [R.norm_place c (hd c), R.place_snd]
    have hpos : 0 < 1 - R.ht c + d c := by have := hRa c; have := hd c; linarith
    have h1 : k * (1 - R.ht c + d c) ≤ kc c * (1 - R.ht c + d c) :=
      mul_le_mul_of_nonneg_right (hkle c) hpos.le
    have h2 : kc c * (1 - R.ht c + d c) = 1 - R.ht c := by
      rw [hkc]; field_simp
    linarith
  have hceil := G4.iotaE_le_ceiling hk0.le hk1 (R.state d) hX
  have : 0 < k ^ 2 := by positivity
  show iotaE (R.state d) < 1
  linarith

/-- Without R-a: one content at A's level holds ι at exactly ½ for every positive departure, and
S# then has infinite volume. -/
theorem fault_at_level [DecidableEq C] (R : G4.Rays C) {c : C} (h1 : R.ht c = 1) {t : ℝ}
    (ht : 0 < t) :
    R.iota (G4.single c t) = 1 / 2 ∧ volume (G1.polarDrawn (R.state (G4.single c t))) = ⊤ := by
  refine ⟨R.iota_top_half c h1 ht, ?_⟩
  have hmem : R.place c t ∈ R.state (G4.single c t) := ⟨c, by simp [G4.single]⟩
  have hx : (R.place c t).1 ≠ 0 := by
    intro h0
    have hn := R.norm_place c ht.le
    rw [h0, norm_zero, h1] at hn
    linarith
  exact G1.polarDrawn_volume_top_of_level hmem (R.place_snd c t ▸ h1) hx

/-! ## D2. The polar drawing lies inside the dilated cone (a crude size law, new here) -/

/-- **Dilation bound (new here).** If every place reaches at most `H ≥ 1` cone radii from the axis
(`‖p.1‖ ≤ H·(1 − h_p)`), the polar drawing lies inside the cone of slope `H` under A. No finiteness
and no height restriction is needed (a place at A's level satisfying the bound is the apex). -/
theorem polarDrawn_subset_innerCone {X : Set Point} {H : ℝ} (hH : 1 ≤ H)
    (hreach : ∀ p ∈ X, ‖p.1‖ ≤ H * (1 - p.2)) : G1.polarDrawn X ⊆ G4.innerCone H := by
  intro q hq
  have hqs := G1.polarDrawn_subset_slab X hq
  have hH0 : 0 < H := by linarith
  refine ⟨hqs.1, hqs.2, ?_⟩
  rcases eq_or_ne q.1 0 with h0 | h0
  · rw [h0, norm_zero]; exact mul_nonneg hH0.le (by linarith [hqs.2])
  have hqn : 0 < ‖q.1‖ := norm_pos_iff.mpr h0
  set c : ℝ := -(1 / (H * ‖q.1‖)) with hc
  have hcneg : c ≤ 0 := by
    rw [hc]; have : 0 < H * ‖q.1‖ := by positivity
    exact neg_nonpos.mpr (by positivity)
  have hcabs : |c| * ‖q.1‖ = 1 / H := by
    rw [hc, abs_neg, abs_of_pos (by positivity)]; field_simp
  have hrc : G1.probe c q.1 ∈ cone := by
    refine ⟨le_refl 0, zero_le_one, ?_⟩
    show ‖c • q.1‖ ≤ 1 - 0
    rw [norm_smul, Real.norm_eq_abs, hcabs, sub_zero, div_le_one hH0]; exact hH
  have hrI : G1.probe c q.1 ∈ exprInterior X := by
    refine ⟨hrc, fun p hp => ?_⟩
    rw [G1.pair_probe]
    have hin : inner ℝ q.1 p.1 ≤ ‖q.1‖ * ‖p.1‖ := real_inner_le_norm _ _
    have h1 : c * (‖q.1‖ * ‖p.1‖) ≤ c * inner ℝ q.1 p.1 := mul_le_mul_of_nonpos_left hin hcneg
    have h2 : c * (‖q.1‖ * ‖p.1‖) = -(‖p.1‖ / H) := by
      rw [hc]; field_simp
    have h3 : ‖p.1‖ / H ≤ 1 - p.2 := by
      rw [div_le_iff₀ hH0, mul_comm]; exact hreach p hp
    linarith
  have key := (G1.mem_polarDrawn.1 hq).2 _ hrI
  rw [G1.pair_probe, real_inner_self_eq_norm_sq] at key
  have h2 : c * ‖q.1‖ ^ 2 = -(‖q.1‖ / H) := by rw [hc]; field_simp
  rw [h2] at key
  have h3 : ‖q.1‖ / H ≤ 1 - q.2 := by linarith
  rwa [div_le_iff₀ hH0, mul_comm] at h3

/-- **The crude size law for the polar gap (new here, proved).** Under the same reach bound,
gap# ≤ (H² − 1)·π/3. (D10's sharp reverse law gap# ≤ H²·IRV is stronger and stays a paper
result.) -/
theorem gapPolar_le_dilation {X : Set Point} (hX : X ⊆ slab) {H : ℝ} (hH : 1 ≤ H)
    (hreach : ∀ p ∈ X, ‖p.1‖ ≤ H * (1 - p.2)) : G1.gapPolar X ≤ (H ^ 2 - 1) * (π / 3) := by
  rw [G1.gapPolar_eq hX]
  have hH0 : 0 ≤ H := by linarith
  have hsub := polarDrawn_subset_innerCone hH hreach
  have hfin : volume (G4.innerCone H) ≠ ⊤ := by
    rw [G4.volume_innerCone hH0]; exact ENNReal.ofReal_ne_top
  have hv := ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [G4.volume_innerCone hH0, ENNReal.toReal_ofReal (by positivity)] at hv
  have e : (H ^ 2 - 1) * (π / 3) = H ^ 2 * (π / 3) - π / 3 := by ring
  rw [e]; linarith

/-! ## D3. Profiles under the polar candidate: the four quantities control each other under R-a -/

/-- ADDED name: the gap of a profile under the polar candidate S# (never selected). -/
def gapP (R : G4.Rays C) (d : C → ℝ) : ℝ := G1.gapPolar (R.state d)

lemma state_subset_slab (R : G4.Rays C) (d : C → ℝ) : R.state d ⊆ slab :=
  fun p hp => R.state_slab d p hp

/-- Under a height ceiling `hTop < 1`, every place of a profile reaches at most
`1 + dmax/(1 − hTop)` cone radii from the axis. -/
lemma reach_le [Nonempty C] (R : G4.Rays C) {hTop : ℝ} (hT : hTop < 1)
    (hle : ∀ c, R.ht c ≤ hTop) {d : C → ℝ} (hd : G4.Adm d) :
    ∀ p ∈ R.state d, ‖p.1‖ ≤ (1 + G4.dmax d / (1 - hTop)) * (1 - p.2) := by
  have hs : 0 < 1 - hTop := by linarith
  rintro _ ⟨c, rfl⟩
  rw [R.norm_place c (hd c), R.place_snd]
  have hdc : d c ≤ G4.dmax d := G4.le_dmax _ c
  have hsc : 1 - hTop ≤ 1 - R.ht c := by linarith [hle c]
  have hdm0 : 0 ≤ G4.dmax d := G4.dmax_nonneg hd
  have key : G4.dmax d ≤ G4.dmax d / (1 - hTop) * (1 - R.ht c) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    exact mul_le_mul_of_nonneg_left hsc hdm0
  nlinarith

/-- The polar gap of a profile, bounded by its largest departure (under a height ceiling). -/
theorem gapP_le [Nonempty C] (R : G4.Rays C) {hTop : ℝ} (hT : hTop < 1)
    (hle : ∀ c, R.ht c ≤ hTop) {d : C → ℝ} (hd : G4.Adm d) :
    gapP R d ≤ ((1 + G4.dmax d / (1 - hTop)) ^ 2 - 1) * (π / 3) := by
  have hs : 0 < 1 - hTop := by linarith
  have hH : 1 ≤ 1 + G4.dmax d / (1 - hTop) := by
    have := div_nonneg (G4.dmax_nonneg hd) hs.le; linarith
  exact gapPolar_le_dilation (state_subset_slab R d) hH (reach_le R hT hle hd)

/-- Under R-a the hull gap is at most the polar gap (hull ⊆ S#, and S# has finite volume). -/
theorem gap_le_gapP (R : G4.Rays C) (hRa : ∀ c, R.ht c < 1) (d : C → ℝ) :
    R.gap d ≤ gapP R d := by
  have hsl := state_subset_slab R d
  have hfin : volume (G1.polarDrawn (R.state d)) ≠ ⊤ :=
    G1.polarDrawn_volume_ne_top (Set.finite_range _) (by rintro _ ⟨c, rfl⟩; exact hRa c)
  have hm := ENNReal.toReal_mono hfin (measure_mono (G1.hull_subset_polarDrawn hsl))
  show gapOf (convexHull ℝ) (R.state d) ≤ G1.gapPolar (R.state d)
  rw [G1.gapPolar_eq hsl]
  unfold gapOf
  linarith

lemma gapP_nonneg (R : G4.Rays C) (hRa : ∀ c, R.ht c < 1) (d : C → ℝ) : 0 ≤ gapP R d :=
  (R.gap_nonneg d).trans (gap_le_gapP R hRa d)

omit [Fintype C] in
/-- Control composes. -/
lemma ctrl_trans {Φ Ψ Θ : (C → ℝ) → ℝ} (h₁ : G4.Ctrl Φ Ψ) (h₂ : G4.Ctrl Ψ Θ) :
    G4.Ctrl Φ Θ := by
  intro ε hε
  obtain ⟨η₂, hη₂, hk₂⟩ := h₂ ε hε
  obtain ⟨η₁, hη₁, hk₁⟩ := h₁ η₂ hη₂
  exact ⟨η₁, hη₁, fun d hd h => hk₂ d hd (hk₁ d hd h)⟩

theorem ctrl_dmax_gapP [Nonempty C] (R : G4.Rays C) (hRa : ∀ c, R.ht c < 1) :
    G4.Ctrl (G4.dmax (C := C)) (gapP R) := by
  set hTop := Finset.univ.sup' Finset.univ_nonempty R.ht with hTdef
  have hT : hTop < 1 := (Finset.sup'_lt_iff _).2 fun c _ => hRa c
  have hle : ∀ c, R.ht c ≤ hTop := fun c => Finset.le_sup' R.ht (Finset.mem_univ c)
  have hs : 0 < 1 - hTop := by linarith
  intro ε hε
  refine ⟨min 1 (ε / π) * (1 - hTop), mul_pos (lt_min one_pos (div_pos hε pi_pos)) hs,
    fun d hd hlt => ?_⟩
  have hb := gapP_le R hT hle hd
  have hx0 : 0 ≤ G4.dmax d / (1 - hTop) := div_nonneg (G4.dmax_nonneg hd) hs.le
  have hxlt : G4.dmax d / (1 - hTop) < min 1 (ε / π) := by
    rw [div_lt_iff₀ hs]; exact hlt
  have hx1 : G4.dmax d / (1 - hTop) < 1 := lt_of_lt_of_le hxlt (min_le_left _ _)
  have hxe : G4.dmax d / (1 - hTop) < ε / π := lt_of_lt_of_le hxlt (min_le_right _ _)
  have h1 : ((1 + G4.dmax d / (1 - hTop)) ^ 2 - 1) * (π / 3) ≤ π * (G4.dmax d / (1 - hTop)) := by
    nlinarith [mul_nonneg (mul_nonneg hx0 (sub_nonneg.2 hx1.le)) pi_pos.le]
  have h2 : π * (G4.dmax d / (1 - hTop)) < ε := by
    rw [lt_div_iff₀ pi_pos] at hxe; linarith
  linarith

theorem ctrl_gapP_dmax [Nonempty C] (R : G4.Rays C) (hRa : ∀ c, R.ht c < 1) :
    G4.Ctrl (gapP R) (G4.dmax (C := C)) := by
  intro ε hε
  obtain ⟨η, hη, hk⟩ := R.ctrl_gap_dmax ε hε
  exact ⟨η, hη, fun d hd h => hk d hd (lt_of_le_of_lt (gap_le_gapP R hRa d) h)⟩

/-- **Under R-a the polar gap, the interior share and the largest departure control each other**
(uniformly, in both directions), with no size law assumed. -/
theorem polar_controls [Nonempty C] (R : G4.Rays C) (hRa : ∀ c, R.ht c < 1) :
    G4.Ctrl (gapP R) R.iota ∧ G4.Ctrl R.iota (gapP R) ∧
    G4.Ctrl (gapP R) (G4.dmax (C := C)) ∧ G4.Ctrl (G4.dmax (C := C)) (gapP R) :=
  ⟨ctrl_trans (ctrl_gapP_dmax R hRa) (R.ctrl_dmax_iota_of_Ra hRa),
    ctrl_trans R.ctrl_iota_dmax (ctrl_dmax_gapP R hRa),
    ctrl_gapP_dmax R hRa, ctrl_dmax_gapP R hRa⟩

/-- **Leg 6 (unconditional under R-a).** Under the polar candidate, the gap and the interior share
tend to zero together along every run, and come arbitrarily near zero together. No size law is
assumed. -/
theorem polar_limit_forms_agree [Nonempty C] (R : G4.Rays C) (hRa : ∀ c, R.ht c < 1)
    (run : ℕ → C → ℝ) (hrun : ∀ s, G4.Adm (run s)) :
    ((G4.LimZero fun s => gapP R (run s)) ↔ (G4.LimZero fun s => R.iota (run s))) ∧
    ((G4.LiminfZero fun s => gapP R (run s)) ↔ (G4.LiminfZero fun s => R.iota (run s))) := by
  obtain ⟨h1, h2, -, -⟩ := polar_controls R hRa
  exact ⟨⟨fun h => G4.limZero_of_ctrl h1 (fun d _ => R.iota_nonneg d) run hrun h,
      fun h => G4.limZero_of_ctrl h2 (fun d _ => gapP_nonneg R hRa d) run hrun h⟩,
    ⟨fun h => G4.liminfZero_of_ctrl h1 run hrun h,
      fun h => G4.liminfZero_of_ctrl h2 run hrun h⟩⟩

/-! ## D4. The sharp reverse law gap# ≤ H²·IRV (D10's G1.13, `sorry` in G1.lean), proved here

Planar reduction. Every slice of the cone, of its uncarved part and of the polar drawing at a
height `z < 1` is the same planar figure scaled by the cone radius `1 − z`. The planar figures are
the unit disk, the reflected base figure `baseK` of the uncarved part, and its polar `polarP`.
In each direction from the axis, the polar's excess runs from radius 1 to at most `T` (`T e` is the
polar's furthest point), while the base figure misses at least the radii from `1/T` to 1. Radial
area weights `r dr` give `(T² − 1)/2 ≤ H²·(1 − 1/T²)/2` because `T ≤ H`. Mathlib's spherical
decomposition (`homeomorphUnitSphereProd`) sums the directions. ADDED names: `polarP`, `baseK`.
This is D10's paper proof (§4.2) carried out without polar coordinates; nothing here selects S#.
-/

/-- ADDED name: the polar of a planar set. -/
def polarP (K : Set Plane) : Set Plane := {u | ∀ w ∈ K, inner ℝ w u ≤ 1}

lemma polarP_isClosed (K : Set Plane) : IsClosed (polarP K) := by
  have : polarP K = ⋂ w ∈ K, {u : Plane | inner ℝ w u ≤ 1} := by
    ext u; simp [polarP]
  rw [this]
  exact isClosed_biInter fun w _ =>
    isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma finrank_plane : Module.finrank ℝ Plane = 2 := by simp

/-- Spherical decomposition of planar area (Mathlib's `homeomorphUnitSphereProd`). -/
lemma vol_eq_sphere (A : Set Plane) (hA : MeasurableSet A) (h0 : (0 : Plane) ∉ A) :
    volume A = ∫⁻ s, Measure.volumeIoiPow 1
      {r : Set.Ioi (0 : ℝ) | (r : ℝ) • (s : Plane) ∈ A} ∂(volume : Measure Plane).toSphere := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Plane)
  rw [finrank_plane] at hmp
  norm_num at hmp
  set B : Set (Metric.sphere (0 : Plane) 1 × Set.Ioi (0 : ℝ)) :=
    {p | (p.2 : ℝ) • (p.1 : Plane) ∈ A} with hBdef
  have hB : MeasurableSet B := by
    have hc : Continuous fun p : Metric.sphere (0 : Plane) 1 × Set.Ioi (0 : ℝ) =>
        (p.2 : ℝ) • (p.1 : Plane) := by fun_prop
    exact hc.measurable hA
  have hpre : (homeomorphUnitSphereProd Plane) ⁻¹' B =
      (Subtype.val : ({0}ᶜ : Set Plane) → Plane) ⁻¹' A := by
    ext x
    simp only [Set.mem_preimage, hBdef, Set.mem_ofPred_eq,
      homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    have hx : ‖(x : Plane)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have h1 := hmp.measure_preimage hB.nullMeasurableSet
  rw [hpre, comap_subtype_coe_apply (measurableSet_singleton 0).compl,
    Subtype.image_preimage_coe, Measure.prod_apply hB] at h1
  have hsub : A ⊆ ({0}ᶜ : Set Plane) := fun x hx hx0 => h0 ((Set.mem_singleton_iff.1 hx0) ▸ hx)
  rw [Set.inter_eq_right.2 hsub] at h1
  exact h1

/-- The radial measure of an interval `(a, b]`, `0 ≤ a ≤ b`. -/
lemma volumeIoiPow_one_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Measure.volumeIoiPow 1 {r : Set.Ioi (0 : ℝ) | (r : ℝ) ∈ Set.Ioc a b} =
      ENNReal.ofReal ((b ^ 2 - a ^ 2) / 2) := by
  have hm : MeasurableSet {r : Set.Ioi (0 : ℝ) | (r : ℝ) ∈ Set.Ioc a b} :=
    measurable_subtype_coe measurableSet_Ioc
  rw [Measure.volumeIoiPow, withDensity_apply _ hm,
    setLIntegral_subtype measurableSet_Ioi _ fun x : ℝ => ENNReal.ofReal (x ^ 1)]
  have himg : (Subtype.val '' {r : Set.Ioi (0 : ℝ) | (r : ℝ) ∈ Set.Ioc a b}) = Set.Ioc a b := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hx
      exact ⟨⟨x, lt_of_le_of_lt ha hx.1⟩, hx, rfl⟩
  rw [himg, ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow 1).1,
    ← intervalIntegral.integral_of_le hab, integral_pow]
  · norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact pow_nonneg (ha.trans hy.1.le) _

/-- Per direction: the polar's excess over the disk is at most `H²` times the set's deficit. -/
lemma ray_compare (K : Set Plane) {H : ℝ} (hH : 1 ≤ H)
    (hball : ∀ w : Plane, ‖w‖ ≤ 1 / H → w ∈ K) (s : Metric.sphere (0 : Plane) 1) :
    Measure.volumeIoiPow 1
        {r : Set.Ioi (0 : ℝ) | (r : ℝ) • (s : Plane) ∈ polarP K \ Metric.closedBall 0 1} ≤
      ENNReal.ofReal (H ^ 2) * Measure.volumeIoiPow 1
        {r : Set.Ioi (0 : ℝ) | (r : ℝ) • (s : Plane) ∈ Metric.closedBall 0 1 \ K} := by
  have he : ‖(s : Plane)‖ = 1 := by simp
  set e : Plane := (s : Plane) with hedef
  have hH0 : 0 < H := by linarith
  have hnorm : ∀ r : Set.Ioi (0 : ℝ), ‖(r : ℝ) • e‖ = r := fun r => by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos r.2]
  set S : Set ℝ := {t | 0 ≤ t ∧ t • e ∈ polarP K} with hSdef
  have hS0 : (0 : ℝ) ∈ S := ⟨le_rfl, fun w _ => by simp⟩
  have hSb : ∀ t ∈ S, t ≤ H := by
    rintro t ⟨ht0, ht⟩
    have hw : (1 / H) • e ∈ K := hball _ (by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)])
    have h := ht _ hw
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at h
    have h' : t / H ≤ 1 := by
      have : 1 / H * (t * 1 ^ 2) = t / H := by ring
      linarith
    rwa [div_le_one hH0] at h'
  have hScl : IsClosed S := by
    have hc : Continuous fun t : ℝ => t • e := by fun_prop
    exact (isClosed_le continuous_const continuous_id).inter ((polarP_isClosed K).preimage hc)
  have hbdd : BddAbove S := ⟨H, hSb⟩
  set T := sSup S with hTdef
  have hTS : T ∈ S := hScl.csSup_mem ⟨0, hS0⟩ hbdd
  have hTH : T ≤ H := hSb T hTS
  have hA : {r : Set.Ioi (0 : ℝ) | (r : ℝ) • e ∈ polarP K \ Metric.closedBall 0 1} ⊆
      {r : Set.Ioi (0 : ℝ) | (r : ℝ) ∈ Set.Ioc 1 T} := by
    rintro r ⟨hr1, hr2⟩
    refine ⟨?_, le_csSup hbdd ⟨r.2.le, hr1⟩⟩
    rw [mem_closedBall_zero_iff, hnorm] at hr2
    exact lt_of_not_ge hr2
  by_cases hT1 : T ≤ 1
  · have hempty : {r : Set.Ioi (0 : ℝ) | (r : ℝ) • e ∈ polarP K \ Metric.closedBall 0 1} = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro r hr
      have := hA hr
      exact absurd (lt_of_lt_of_le this.1 this.2) (not_lt.2 hT1)
    rw [hempty, measure_empty]
    exact bot_le
  push Not at hT1
  have hT0 : 0 < T := by linarith
  have hB : {r : Set.Ioi (0 : ℝ) | (r : ℝ) ∈ Set.Ioc (1 / T) 1} ⊆
      {r : Set.Ioi (0 : ℝ) | (r : ℝ) • e ∈ Metric.closedBall 0 1 \ K} := by
    rintro r ⟨hr1, hr2⟩
    refine ⟨?_, fun hK => ?_⟩
    · rw [mem_closedBall_zero_iff, hnorm]; exact hr2
    · have h := hTS.2 _ hK
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at h
      have h1 : 1 < (r : ℝ) * T := by
        have := (div_lt_iff₀ hT0).1 hr1
        linarith
      nlinarith
  have h1T : 0 ≤ 1 / T := by positivity
  have h1T1 : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hT1.le
  calc Measure.volumeIoiPow 1
        {r : Set.Ioi (0 : ℝ) | (r : ℝ) • e ∈ polarP K \ Metric.closedBall 0 1}
      ≤ Measure.volumeIoiPow 1 {r : Set.Ioi (0 : ℝ) | (r : ℝ) ∈ Set.Ioc 1 T} := measure_mono hA
    _ = ENNReal.ofReal ((T ^ 2 - 1 ^ 2) / 2) := volumeIoiPow_one_Ioc zero_le_one hT1.le
    _ ≤ ENNReal.ofReal (H ^ 2 * ((1 ^ 2 - (1 / T) ^ 2) / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : H ^ 2 * ((1 ^ 2 - (1 / T) ^ 2) / 2) = (T ^ 2 - 1) / 2 * (H ^ 2 / T ^ 2) := by
          field_simp
        have e2 : 1 ≤ H ^ 2 / T ^ 2 := by
          rw [one_le_div (by positivity)]
          exact pow_le_pow_left₀ hT0.le hTH 2
        have e3 : 0 ≤ (T ^ 2 - 1) / 2 := by nlinarith
        rw [e1]; nlinarith
    _ = ENNReal.ofReal (H ^ 2) * ENNReal.ofReal ((1 ^ 2 - (1 / T) ^ 2) / 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (H ^ 2) *
          Measure.volumeIoiPow 1 {r : Set.Ioi (0 : ℝ) | (r : ℝ) ∈ Set.Ioc (1 / T) 1} := by
        rw [volumeIoiPow_one_Ioc h1T h1T1]
    _ ≤ ENNReal.ofReal (H ^ 2) * Measure.volumeIoiPow 1
          {r : Set.Ioi (0 : ℝ) | (r : ℝ) • e ∈ Metric.closedBall 0 1 \ K} :=
        by gcongr

/-- **Planar reverse law.** If `K` contains the disk of radius `1/H`, the area of its polar outside
the unit disk is at most `H²` times the area of the unit disk outside `K`. -/
theorem planar_reverse (K : Set Plane) (hKm : MeasurableSet K) {H : ℝ} (hH : 1 ≤ H)
    (hball : ∀ w : Plane, ‖w‖ ≤ 1 / H → w ∈ K) :
    volume (polarP K \ Metric.closedBall 0 1) ≤
      ENNReal.ofReal (H ^ 2) * volume (Metric.closedBall (0 : Plane) 1 \ K) := by
  have h0K : (0 : Plane) ∈ K := hball 0 (by rw [norm_zero]; positivity)
  rw [vol_eq_sphere _ ((polarP_isClosed K).measurableSet.diff Metric.isClosed_closedBall.measurableSet)
      (fun h => h.2 (Metric.mem_closedBall_self zero_le_one)),
    vol_eq_sphere _ (Metric.isClosed_closedBall.measurableSet.diff hKm) (fun h => h.2 h0K),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun s => ray_compare K hH hball s


/-- ADDED name: the base figure of the uncarved interior, reflected through the axis. -/
def baseK (X : Set Point) : Set Plane := {w | ‖w‖ ≤ 1 ∧ ∀ p ∈ X, inner ℝ w p.1 ≤ 1 - p.2}

lemma baseK_isClosed (X : Set Point) : IsClosed (baseK X) := by
  have : baseK X = Metric.closedBall 0 1 ∩ ⋂ p ∈ X, {w : Plane | inner ℝ w p.1 ≤ 1 - p.2} := by
    ext w; simp [baseK]
  rw [this]
  exact Metric.isClosed_closedBall.inter (isClosed_biInter fun p _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const)

/-- The slice of the carved part of the cone at height `z < 1` is the reflected base deficit,
scaled by the cone radius `1 − z`. -/
lemma slice_carved (X : Set Point) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (fun x : Plane => ((x, z) : Point)) ⁻¹' (cone \ exprInterior X) =
      (-(1 - z)) • (Metric.closedBall (0 : Plane) 1 \ baseK X) := by
  have hσ : 0 < 1 - z := by linarith
  have hne : -(1 - z) ≠ 0 := by linarith
  rw [← Set.preimage_smul_inv₀ hne]
  ext x
  show ((x, z) : Point) ∈ cone \ exprInterior X ↔
    (-(1 - z))⁻¹ • x ∈ Metric.closedBall (0 : Plane) 1 \ baseK X
  set y : Plane := (-(1 - z))⁻¹ • x with hy
  have hx : x = (-(1 - z)) • y := by rw [hy, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hnx : ‖x‖ = (1 - z) * ‖y‖ := by
    rw [hx, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hσ]
  have hinn : ∀ v : Plane, inner ℝ x v = -(1 - z) * inner ℝ y v := fun v => by
    rw [hx, real_inner_smul_left]
  have hcone : ((x, z) : Point) ∈ cone ↔ ‖y‖ ≤ 1 := by
    constructor
    · rintro ⟨-, -, h⟩
      change ‖x‖ ≤ 1 - z at h
      rw [hnx] at h
      nlinarith
    · intro h
      refine ⟨hz0, hz1.le, ?_⟩
      change ‖x‖ ≤ 1 - z
      rw [hnx]; nlinarith
  have hint : ((x, z) : Point) ∈ exprInterior X ↔
      ‖y‖ ≤ 1 ∧ ∀ p ∈ X, inner ℝ y p.1 ≤ 1 - p.2 := by
    constructor
    · rintro ⟨hc, h⟩
      refine ⟨hcone.1 hc, fun p hp => ?_⟩
      have h' := h p hp
      change 0 ≤ inner ℝ x p.1 + (1 - z) * (1 - p.2) at h'
      rw [hinn] at h'
      nlinarith
    · rintro ⟨hc, h⟩
      refine ⟨hcone.2 hc, fun p hp => ?_⟩
      change 0 ≤ inner ℝ x p.1 + (1 - z) * (1 - p.2)
      rw [hinn]
      have := h p hp
      nlinarith
  rw [Set.mem_sdiff, Set.mem_sdiff, hcone, hint, mem_closedBall_zero_iff]
  exact Iff.rfl

/-- The slice of the polar drawing outside the cone at height `z < 1` is the polar's excess over
the unit disk, scaled by `1 − z`. -/
lemma slice_polar (X : Set Point) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (fun x : Plane => ((x, z) : Point)) ⁻¹' (G1.polarDrawn X \ cone) =
      (1 - z) • (polarP (baseK X) \ Metric.closedBall (0 : Plane) 1) := by
  have hσ : 0 < 1 - z := by linarith
  rw [← Set.preimage_smul_inv₀ hσ.ne']
  ext x
  show ((x, z) : Point) ∈ G1.polarDrawn X \ cone ↔
    (1 - z)⁻¹ • x ∈ polarP (baseK X) \ Metric.closedBall (0 : Plane) 1
  set y : Plane := (1 - z)⁻¹ • x with hy
  have hx : x = (1 - z) • y := by rw [hy, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hnx : ‖x‖ = (1 - z) * ‖y‖ := by rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  have hcone : ((x, z) : Point) ∈ cone ↔ ‖y‖ ≤ 1 := by
    constructor
    · rintro ⟨-, -, h⟩
      change ‖x‖ ≤ 1 - z at h
      rw [hnx] at h
      nlinarith
    · intro h
      refine ⟨hz0, hz1.le, ?_⟩
      change ‖x‖ ≤ 1 - z
      rw [hnx]; nlinarith
  have hpol : ((x, z) : Point) ∈ G1.polarDrawn X ↔ y ∈ polarP (baseK X) := by
    rw [G1.mem_polarDrawn]
    constructor
    · rintro ⟨-, h⟩ w hw
      have hr : ((-w, (0 : ℝ)) : Point) ∈ exprInterior X := by
        refine ⟨⟨le_rfl, zero_le_one, ?_⟩, fun p hp => ?_⟩
        · change ‖-w‖ ≤ 1 - 0
          rw [norm_neg, sub_zero]; exact hw.1
        · change 0 ≤ inner ℝ (-w) p.1 + (1 - 0) * (1 - p.2)
          rw [inner_neg_left]
          have := hw.2 p hp
          linarith
      have h' := h _ hr
      change 0 ≤ inner ℝ (-w) x + (1 - 0) * (1 - z) at h'
      rw [inner_neg_left, hx, real_inner_smul_right] at h'
      nlinarith
    · intro hy'
      refine ⟨⟨hz0, hz1.le⟩, fun r hr => ?_⟩
      obtain ⟨⟨hr0, hr1, hrn⟩, hrall⟩ := hr
      change ‖r.1‖ ≤ 1 - r.2 at hrn
      change 0 ≤ inner ℝ r.1 x + (1 - r.2) * (1 - z)
      rcases eq_or_lt_of_le hr1 with h1 | h1
      · have hr1' : r.1 = 0 := by
          rw [h1, sub_self] at hrn
          exact norm_le_zero_iff.1 hrn
        rw [hr1', inner_zero_left, h1]; simp
      · have hs : 0 < 1 - r.2 := by linarith
        have hw : (-(1 - r.2)⁻¹) • r.1 ∈ baseK X := by
          refine ⟨?_, fun p hp => ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hs),
              inv_mul_le_iff₀ hs, mul_one]
            exact hrn
          · have h2 := hrall p hp
            change 0 ≤ inner ℝ r.1 p.1 + (1 - r.2) * (1 - p.2) at h2
            rw [real_inner_smul_left]
            have e : -(1 - r.2)⁻¹ * inner ℝ r.1 p.1 = -(inner ℝ r.1 p.1 / (1 - r.2)) := by ring
            rw [e, neg_le, le_div_iff₀ hs]
            linarith
        have h3 := hy' _ hw
        rw [real_inner_smul_left] at h3
        have e : -(1 - r.2)⁻¹ * inner ℝ r.1 y = -(inner ℝ r.1 y / (1 - r.2)) := by ring
        rw [e, neg_le, le_div_iff₀ hs] at h3
        rw [hx, real_inner_smul_right]
        nlinarith [mul_nonneg hσ.le (show 0 ≤ inner ℝ r.1 y + (1 - r.2) by linarith)]
  rw [Set.mem_sdiff, Set.mem_sdiff, hcone, hpol, mem_closedBall_zero_iff]

/-- **The sharp reverse law, volume form.** Slicing the cone, the carved part and the polar drawing
at each height `z < 1` reduces the claim to `planar_reverse` (the slice at A's level is empty by
the dilation bound). -/
theorem vol_polar_le (X : Set Point) (hX : X ⊆ slab) {H : ℝ} (hH : 1 ≤ H)
    (hreach : ∀ p ∈ X, ‖p.1‖ ≤ H * (1 - p.2)) :
    volume (G1.polarDrawn X \ cone) ≤
      ENNReal.ofReal (H ^ 2) * volume (cone \ exprInterior X) := by
  have hH0 : 0 < H := by linarith
  have hsubH := polarDrawn_subset_innerCone hH hreach
  set g : ℝ → ENNReal := (Set.Ico (0 : ℝ) 1).indicator fun z => ENNReal.ofReal ((1 - z) ^ 2)
    with hgdef
  have hgm : Measurable g :=
    (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun z : ℝ => (1 - z) ^ 2)).measurable.indicator measurableSet_Ico
  set a := volume (Metric.closedBall (0 : Plane) 1 \ baseK X) with ha
  set b := volume (polarP (baseK X) \ Metric.closedBall (0 : Plane) 1) with hb
  have hmS : MeasurableSet (G1.polarDrawn X \ cone) :=
    (G1.polarDrawn_isClosed X).measurableSet.diff cone_isClosed.measurableSet
  have hmC : MeasurableSet (cone \ exprInterior X) :=
    cone_isClosed.measurableSet.diff (G8.exprInterior_isClosed X).measurableSet
  have hi : volume (G1.polarDrawn X \ cone) ≤ (∫⁻ z, g z) * b := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmS, ← lintegral_mul_const b hgm]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Set.Ico (0 : ℝ) 1
    · rw [slice_polar X hz.1 hz.2, Measure.addHaar_smul_of_nonneg _ (by linarith [hz.2]),
        finrank_plane, hgdef, Set.indicator_of_mem hz]
    · have hempty : (fun x : Plane => ((x, z) : Point)) ⁻¹' (G1.polarDrawn X \ cone) = ∅ := by
        apply Set.eq_empty_of_subset_empty
        rintro x ⟨hS, hc⟩
        have hsl := (G1.mem_polarDrawn.1 hS).1
        have hz1 : z = 1 := by
          by_contra hne
          exact hz ⟨hsl.1, lt_of_le_of_ne hsl.2 hne⟩
        have hin := (hsubH hS).2.2
        change ‖x‖ ≤ H * (1 - z) at hin
        apply hc
        refine ⟨hsl.1, hsl.2, ?_⟩
        change ‖x‖ ≤ 1 - z
        rw [hz1] at hin ⊢
        simpa using hin
      rw [hempty, measure_empty]
      exact bot_le
  have hii : (∫⁻ z, g z) * a ≤ volume (cone \ exprInterior X) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmC, ← lintegral_mul_const a hgm]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Set.Ico (0 : ℝ) 1
    · rw [slice_carved X hz.1 hz.2, Measure.addHaar_smul, finrank_plane, neg_sq,
        abs_of_nonneg (sq_nonneg _), hgdef, Set.indicator_of_mem hz]
    · rw [hgdef, Set.indicator_of_notMem hz, zero_mul]
      exact bot_le
  have hball : ∀ w : Plane, ‖w‖ ≤ 1 / H → w ∈ baseK X := by
    intro w hw
    refine ⟨hw.trans (by rw [div_le_one hH0]; exact hH), fun p hp => ?_⟩
    have h1 := real_inner_le_norm w p.1
    have hp2 : 0 ≤ 1 - p.2 := by linarith [(hX hp).2]
    have h2 : ‖w‖ * ‖p.1‖ ≤ 1 / H * (H * (1 - p.2)) :=
      mul_le_mul hw (hreach p hp) (norm_nonneg _) (one_div_pos.2 hH0).le
    have h3 : 1 / H * (H * (1 - p.2)) = 1 - p.2 := by field_simp
    linarith
  have hiii : b ≤ ENNReal.ofReal (H ^ 2) * a :=
    planar_reverse (baseK X) (baseK_isClosed X).measurableSet hH hball
  calc volume (G1.polarDrawn X \ cone) ≤ (∫⁻ z, g z) * b := hi
    _ ≤ (∫⁻ z, g z) * (ENNReal.ofReal (H ^ 2) * a) := by gcongr
    _ = ENNReal.ofReal (H ^ 2) * ((∫⁻ z, g z) * a) := by ring
    _ ≤ ENNReal.ofReal (H ^ 2) * volume (cone \ exprInterior X) := by gcongr

/-- **The sharp reverse law (D10's G1.13, proved).** If every place reaches at most `H ≥ 1` cone
radii from the axis, then gap# ≤ H²·IRV. No finiteness and no height restriction is needed. -/
theorem gapPolar_le_sq_mul_irv' (X : Set Point) (hX : X ⊆ slab) {H : ℝ} (hH : 1 ≤ H)
    (hreach : ∀ p ∈ X, ‖p.1‖ ≤ H * (1 - p.2)) : G1.gapPolar X ≤ H ^ 2 * irv X := by
  have hsubH := polarDrawn_subset_innerCone hH hreach
  have hfinS : volume (G1.polarDrawn X) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [G4.volume_innerCone (by linarith)]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsubH)
  have hgap : G1.gapPolar X = (volume (G1.polarDrawn X \ cone)).toReal := by
    have h := gapOf_eq G1.polarCl X (by rw [G1.drawn_polarCl hX]; exact hfinS)
    rw [G1.drawn_polarCl hX] at h
    exact h
  have hv := vol_polar_le X hX hH hreach
  have hne : ENNReal.ofReal (H ^ 2) * volume (cone \ exprInterior X) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (carved_finite X)
  have h2 := ENNReal.toReal_mono hne hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg H)] at h2
  rw [hgap]
  exact h2

/-- G1.lean's sorried statement `gapPolar_le_sq_mul_irv`, with its exact hypotheses, now proved
(its finiteness and below-level hypotheses are not needed). -/
theorem gapPolar_le_sq_mul_irv (X : Set Point) (_hX : X.Finite)
    (hpl : ∀ p ∈ X, 0 ≤ p.2 ∧ p.2 < 1) {H : ℝ} (hH : 1 ≤ H)
    (hreach : ∀ p ∈ X, ‖p.1‖ ≤ H * (1 - p.2)) : G1.gapPolar X ≤ H ^ 2 * irv X :=
  gapPolar_le_sq_mul_irv' X (fun p hp => ⟨(hpl p hp).1, (hpl p hp).2.le⟩) hH hreach

/-- Profile form: under a height ceiling `hTop < 1`, gap# ≤ (1 + dmax/(1 − hTop))²·IRV. -/
theorem gapP_le_sq_mul_irv [Nonempty C] (R : G4.Rays C) {hTop : ℝ} (hT : hTop < 1)
    (hle : ∀ c, R.ht c ≤ hTop) {d : C → ℝ} (hd : G4.Adm d) :
    gapP R d ≤ (1 + G4.dmax d / (1 - hTop)) ^ 2 * irv (R.state d) := by
  have hs : 0 < 1 - hTop := by linarith
  have hH : 1 ≤ 1 + G4.dmax d / (1 - hTop) := by
    have := div_nonneg (G4.dmax_nonneg hd) hs.le; linarith
  exact gapPolar_le_sq_mul_irv' _ (state_subset_slab R d) hH (reach_le R hT hle hd)

/-! ## D5. Full carving, in profile form (leg 5 made exact, from Part C) -/

omit [Fintype C] in
/-- Moving any content further out on its ray never enlarges the ruled interior. -/
lemma interior_mono (R : G4.Rays C) {d d' : C → ℝ} (hd : G4.Adm d) (hdd : ∀ c, d c ≤ d' c) :
    exprInterior (R.state d') ⊆ exprInterior (R.state d) := by
  rintro q ⟨hq, hall⟩
  refine ⟨hq, ?_⟩
  rintro _ ⟨c, rfl⟩
  have h' := hall _ ⟨c, rfl⟩
  have hq1 : 0 ≤ 1 - q.2 := by linarith [hq.2.1]
  have hc1 : 0 ≤ 1 - R.ht c := by linarith [(R.ht_mem c).2]
  have hb : 0 ≤ (1 - q.2) * (1 - R.ht c) := mul_nonneg hq1 hc1
  change 0 ≤ inner ℝ q.1 ((1 - R.ht c + d' c) • R.dir c) + (1 - q.2) * (1 - R.ht c) at h'
  change 0 ≤ inner ℝ q.1 ((1 - R.ht c + d c) • R.dir c) + (1 - q.2) * (1 - R.ht c)
  rw [real_inner_smul_right] at h' ⊢
  have h1 : 0 ≤ 1 - R.ht c + d c := by linarith [hd c]
  rcases le_or_gt 0 (inner ℝ q.1 (R.dir c)) with ha | ha
  · nlinarith [mul_nonneg h1 ha]
  · nlinarith [mul_le_mul_of_nonpos_right
      (show 1 - R.ht c + d c ≤ 1 - R.ht c + d' c by linarith [hdd c]) ha.le]

omit [Fintype C] in
lemma iota_mono (R : G4.Rays C) {d d' : C → ℝ} (hd : G4.Adm d) (hdd : ∀ c, d c ≤ d' c) :
    R.iota d ≤ R.iota d' :=
  G4.iotaE_le_of_interior (interior_mono R hd hdd)

/-- ADDED name: the directions of the content rays that lie at A's level. -/
def topRayDirs (R : G4.Rays C) : Set Plane := R.dir '' {c | R.ht c = 1}

/-- **Full carving, exactly (profile form of D03's criterion).** Some admissible profile carves the
whole interior iff the directions of the A-level rays lie in no open half-plane. -/
theorem full_carving_iff (R : G4.Rays C) :
    (∃ d, G4.Adm d ∧ R.iota d = 1) ↔ ¬ G8.InOpenHalfPlane (topRayDirs R) := by
  constructor
  · rintro ⟨d, hd, h1⟩ ⟨v, hv⟩
    have hd'pos : ∀ c, 0 < d c + 1 := fun c => by linarith [hd c]
    have hle : R.iota d ≤ R.iota (fun c => d c + 1) := iota_mono R hd (fun c => by linarith)
    have hlt : R.iota (fun c => d c + 1) < 1 := by
      show iotaE (R.state fun c => d c + 1) < 1
      apply G8.iotaE_lt_one_of_halfPlane _ (Set.finite_range _)
      · rintro _ ⟨c, rfl⟩
        refine ⟨(R.ht_mem c).2, fun hc1 h0 => ?_⟩
        have hn := R.norm_place c (hd'pos c).le
        rw [show (R.place c (d c + 1)).1 = 0 from h0, norm_zero] at hn
        have : R.ht c = 1 := hc1
        linarith [hd'pos c]
      · refine ⟨v, fun y hy => ?_⟩
        obtain ⟨-, c, hc⟩ := hy
        have hht : R.ht c = 1 := congrArg Prod.snd hc
        have hy' : (1 - R.ht c + (d c + 1)) • R.dir c = y := congrArg Prod.fst hc
        rw [← hy', real_inner_smul_right]
        exact mul_pos (by rw [hht]; linarith [hd'pos c]) (hv _ ⟨c, hht, rfl⟩)
    linarith
  · intro hno
    refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
    show iotaE (R.state fun _ => 1) = 1
    apply G8.iotaE_eq_one_of_not_halfPlane
    rintro ⟨v, hv⟩
    apply hno
    refine ⟨v, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hc' : R.ht c = 1 := hc
    have hmem : R.dir c ∈ G8.topDirs (R.state fun _ => 1) := by
      refine ⟨?_, c, ?_⟩
      · intro h0
        have := R.dir_unit c
        rw [h0, norm_zero] at this
        norm_num at this
      · show ((1 - R.ht c + 1) • R.dir c, R.ht c) = (R.dir c, (1 : ℝ))
        rw [hc']
        norm_num
    exact hv _ hmem

/-- **Full carving needs at least two contents at A's level** (one alone carves exactly ½,
`fault_at_level`). -/
theorem full_carving_needs_two (R : G4.Rays C) (h : ∃ d, G4.Adm d ∧ R.iota d = 1) :
    ∃ c c', c ≠ c' ∧ R.ht c = 1 ∧ R.ht c' = 1 := by
  by_contra hno
  push Not at hno
  apply (full_carving_iff R).1 h
  by_cases h0 : ∃ c, R.ht c = 1
  · obtain ⟨c0, hc0⟩ := h0
    refine ⟨R.dir c0, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hcc : c = c0 := by
      by_contra hne
      exact hno c c0 hne hc hc0
    rw [hcc, real_inner_self_eq_norm_sq, R.dir_unit c0]
    norm_num
  · push Not at h0
    exact ⟨0, fun y hy => by
      obtain ⟨c, hc, _⟩ := hy
      exact absurd hc (h0 c)⟩

/-! ## D6. The whole switch in one statement -/

/-- **The switch, all legs.** Legs 1–4 are equivalences with R-a; under R-a the interior is never
fully carved (leg 5; exactly, full carving needs the A-level directions to lie in no open
half-plane) and the polar gap tends to zero, or comes near zero, exactly with the interior share
(leg 6). -/
theorem a_level_switch_full [Nonempty C] (R : G4.Rays C) :
    ((∀ c, R.ht c < 1) ↔ G4.Ctrl (G4.dmax (C := C)) R.iota) ∧
    ((∀ c, R.ht c < 1) ↔ ∀ run : ℕ → C → ℝ, (∀ s, G4.Adm (run s)) →
      ((G4.LimZero fun s => R.gap (run s)) ↔ (G4.LimZero fun s => R.iota (run s)))) ∧
    ((∀ c, R.ht c < 1) ↔ ∀ run : ℕ → C → ℝ, (∀ s, G4.Adm (run s)) →
      ((G4.LiminfZero fun s => R.gap (run s)) ↔ (G4.LiminfZero fun s => R.iota (run s)))) ∧
    ((∀ c, R.ht c < 1) ↔
      ∀ d : C → ℝ, G4.Adm d → volume (G1.polarDrawn (R.state d)) ≠ ⊤) ∧
    ((∀ c, R.ht c < 1) → ∀ d : C → ℝ, G4.Adm d → R.iota d < 1) ∧
    ((∃ d, G4.Adm d ∧ R.iota d = 1) ↔ ¬ G8.InOpenHalfPlane (topRayDirs R)) ∧
    ((∀ c, R.ht c < 1) → ∀ run : ℕ → C → ℝ, (∀ s, G4.Adm (run s)) →
      ((G4.LimZero fun s => gapP R (run s)) ↔ (G4.LimZero fun s => R.iota (run s))) ∧
      ((G4.LiminfZero fun s => gapP R (run s)) ↔ (G4.LiminfZero fun s => R.iota (run s)))) :=
  ⟨(a_level_switch R).1, (a_level_switch R).2.1, (a_level_switch R).2.2.1,
    (a_level_switch R).2.2.2, fun hRa _ hd => iota_lt_one_of_Ra R hRa hd, full_carving_iff R,
    fun hRa run hrun => polar_limit_forms_agree R hRa run hrun⟩

/-! ## D7. The exterior face of the same switch, under the approved encoding (copied from the
wave-4 attack scratch file `D04Attack.lean`): at A's level, content is never fully compatible
(A12 + A13), yet its departure has infimum 0. -/

theorem top_departure_pos (p : Place) (h : p.Outside) (h1 : p.height = 1) : 0 < p.departure := by
  have := Place.not_apex p h h1
  unfold Place.departure coneRadius
  rw [h1]; linarith

theorem top_never_full (c : CompatFn) (p : Place) (h : p.Outside) (h1 : p.height = 1) :
    c.f p.departure < 1 := by
  have h0 := top_departure_pos p h h1
  have := c.anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h0.le) h0
  rw [c.at_zero] at this
  exact this

theorem top_departure_inf (θ : Real.Angle) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Place, p.Outside ∧ p.height = 1 ∧ p.direction = θ ∧ p.departure < ε := by
  refine ⟨⟨1, θ, ε / 2, ⟨by norm_num, le_rfl⟩, by positivity⟩, ⟨?_, ?_⟩, rfl, rfl, ?_⟩
  · show coneRadius 1 ≤ ε / 2
    unfold coneRadius; linarith
  · rintro ⟨-, h⟩
    have : (ε / 2 : ℝ) = 0 := h
    linarith
  · show ε / 2 - coneRadius 1 < ε
    unfold coneRadius; linarith

/-! ## D8. Non-vacuity: both sides of the switch, and full carving at A's level -/

/-- `modelRa` (one content at height ½) satisfies every leg, including leg 6. -/
theorem model_switch_on :
    G4.Ctrl (G4.dmax (C := Fin 1)) G4.modelRa.iota ∧
    (∀ d : Fin 1 → ℝ, G4.Adm d → volume (G1.polarDrawn (G4.modelRa.state d)) ≠ ⊤) ∧
    (∀ d : Fin 1 → ℝ, G4.Adm d → G4.modelRa.iota d < 1) ∧
    (∀ run : ℕ → Fin 1 → ℝ, (∀ s, G4.Adm (run s)) →
      ((G4.LimZero fun s => gapP G4.modelRa (run s)) ↔
        (G4.LimZero fun s => G4.modelRa.iota (run s)))) := by
  have hRa : ∀ c, G4.modelRa.ht c < 1 := fun _ => by norm_num [G4.modelRa]
  exact ⟨(a_level_switch G4.modelRa).1.1 hRa, (a_level_switch G4.modelRa).2.2.2.1 hRa,
    fun d hd => iota_lt_one_of_Ra G4.modelRa hRa hd,
    fun run hrun => (polar_limit_forms_agree G4.modelRa hRa run hrun).1⟩

/-- `modelRays` (a second content at A's level) fails all four equivalence legs. -/
theorem model_switch_off :
    ¬ G4.Ctrl (G4.dmax (C := Fin 2)) G4.modelRays.iota ∧
    ¬ (∀ run : ℕ → Fin 2 → ℝ, (∀ s, G4.Adm (run s)) →
      ((G4.LimZero fun s => G4.modelRays.gap (run s)) ↔
        (G4.LimZero fun s => G4.modelRays.iota (run s)))) ∧
    ¬ (∀ run : ℕ → Fin 2 → ℝ, (∀ s, G4.Adm (run s)) →
      ((G4.LiminfZero fun s => G4.modelRays.gap (run s)) ↔
        (G4.LiminfZero fun s => G4.modelRays.iota (run s)))) ∧
    ¬ (∀ d : Fin 2 → ℝ, G4.Adm d → volume (G1.polarDrawn (G4.modelRays.state d)) ≠ ⊤) := by
  have hno : ¬ ∀ c, G4.modelRays.ht c < 1 := by
    intro h; have := h 1; norm_num [G4.modelRays] at this
  have S := a_level_switch G4.modelRays
  exact ⟨fun h => hno (S.1.2 h), fun h => hno (S.2.1.2 h), fun h => hno (S.2.2.1.2 h),
    fun h => hno (S.2.2.2.2 h)⟩

/-- `modelRays` has only one content at A's level, so it is never fully carved. -/
theorem model_off_not_full : ¬ ∃ d, G4.Adm d ∧ G4.modelRays.iota d = 1 := by
  intro h
  obtain ⟨c, c', hne, hc, hc'⟩ := full_carving_needs_two G4.modelRays h
  have h0 : G4.modelRays.ht 0 ≠ 1 := by norm_num [G4.modelRays]
  have key : ∀ x : Fin 2, G4.modelRays.ht x = 1 → x = 1 := by
    intro x hx
    fin_cases x
    · exact absurd hx h0
    · rfl
  exact hne ((key c hc).trans (key c' hc').symm)

/-- ADDED model: two contents at A's level on opposite poles (global and local). -/
def modelFull : G4.Rays (Fin 2) where
  ht := fun _ => 1
  dir := ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1]
  ht_mem := fun _ => by norm_num
  dir_unit := by intro c; fin_cases c <;> simp

/-- **Full carving is satisfiable**, and only at A's level: two opposite A-level contents carve
the whole interior at some profile. -/
theorem model_full_carving : ∃ d, G4.Adm d ∧ modelFull.iota d = 1 := by
  rw [full_carving_iff]
  rintro ⟨v, hv⟩
  have a := hv (modelFull.dir 0) ⟨0, rfl, rfl⟩
  have b := hv (modelFull.dir 1) ⟨1, rfl, rfl⟩
  have e : modelFull.dir 1 = -modelFull.dir 0 := rfl
  rw [e, inner_neg_right] at b
  linarith

end

end Obelisk.Deep2.Breakthrough2

#print axioms Obelisk.Deep2.Breakthrough2.polar_admissible_iff
#print axioms Obelisk.Deep2.Breakthrough2.a_level_switch
#print axioms Obelisk.Deep2.Breakthrough2.a_level_switch_full
#print axioms Obelisk.Deep2.Breakthrough2.iota_lt_one_of_Ra
#print axioms Obelisk.Deep2.Breakthrough2.fault_at_level
#print axioms Obelisk.Deep2.Breakthrough2.polarDrawn_subset_innerCone
#print axioms Obelisk.Deep2.Breakthrough2.gapPolar_le_dilation
#print axioms Obelisk.Deep2.Breakthrough2.gap_le_gapP
#print axioms Obelisk.Deep2.Breakthrough2.polar_controls
#print axioms Obelisk.Deep2.Breakthrough2.polar_limit_forms_agree
#print axioms Obelisk.Deep2.Breakthrough2.planar_reverse
#print axioms Obelisk.Deep2.Breakthrough2.vol_polar_le
#print axioms Obelisk.Deep2.Breakthrough2.gapPolar_le_sq_mul_irv'
#print axioms Obelisk.Deep2.Breakthrough2.gapPolar_le_sq_mul_irv
#print axioms Obelisk.Deep2.Breakthrough2.gapP_le_sq_mul_irv
#print axioms Obelisk.Deep2.Breakthrough2.full_carving_iff
#print axioms Obelisk.Deep2.Breakthrough2.full_carving_needs_two
#print axioms Obelisk.Deep2.Breakthrough2.top_never_full
#print axioms Obelisk.Deep2.Breakthrough2.top_departure_inf
#print axioms Obelisk.Deep2.Breakthrough2.model_switch_on
#print axioms Obelisk.Deep2.Breakthrough2.model_switch_off
#print axioms Obelisk.Deep2.Breakthrough2.model_off_not_full
#print axioms Obelisk.Deep2.Breakthrough2.model_full_carving
#print axioms Obelisk.Deep2.G1.polarDrawn_maximal
#print axioms Obelisk.Deep2.G1.polarDrawn_eq_Cdir
#print axioms Obelisk.Deep2.G1.polarDrawn_volume_top_of_level
#print axioms Obelisk.Deep2.G1.zero_sets_agree_polar
#print axioms Obelisk.Deep2.G1.record_bracket
#print axioms Obelisk.Deep2.G4.Rays.ctrl_iff
#print axioms Obelisk.Deep2.G4.Rays.limit_forms_agree_iff
#print axioms Obelisk.Deep2.G4.iotaE_le_rate
#print axioms Obelisk.Deep2.G4.Rays.iota_top_half
#print axioms Obelisk.Deep2.G8.iotaE_eq_one_iff
#print axioms Obelisk.Deep2.G8.iotaE_lt_one_below_A
