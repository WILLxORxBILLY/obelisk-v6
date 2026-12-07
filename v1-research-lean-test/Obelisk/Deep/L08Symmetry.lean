import Obelisk.Research

/-!
# Wave 1, lens 8 (scales and symmetry): research tests, NOT Obelisk theory

Every statement here is PROPOSED (deep-pass/W1/L08-symmetry.md). Nothing here is part of the
approved formal theory, and the approved files are not modified.

* L08-symmetry-a: turning the horizontal plane about the central axis (any rotation, or any
  reflection through a vertical plane containing the axis) maps the cone onto itself and preserves
  volume. Hence, under a drawing rule that commutes with turns (ADDED), the gap is unchanged by a
  turn, and a rigidly turning pattern has L3 = 0 on every window.
* L08-symmetry-b: a Curie-type lemma. If the attracting cycles are closed under the input/output
  mirror, the mirror negates winding, and there is exactly one attracting cycle, its winding is 0.
* L08-symmetry-c: the 45° fold. Swapping depth below A (1 − height) with distance from the axis,
  keeping direction, is defined on Will's cylinder exactly, is an involution, negates departure,
  fixes the surface pointwise; and among reflections of the meridian quadrant across a line
  `r = k·s`, only `k = 1` (45°) maps the quadrant into itself.
-/

namespace Obelisk.Deep.L08

open MeasureTheory Real Obelisk

noncomputable section

/-! ## c. The 45° fold -/

theorem place_ext {p q : Place} (h1 : p.height = q.height) (h2 : p.direction = q.direction)
    (h3 : p.axisDist = q.axisDist) : p = q := by
  cases p; cases q; simp only at h1 h2 h3; subst h1 h2 h3; rfl

/-- The 45° fold (ADDED object): new height = 1 − distance from the axis; new distance from
the axis = 1 − height (the depth below A); same direction. Defined when the distance from the axis
is at most 1, i.e. inside Will's cylinder. -/
def fold (p : Place) (hp : p.axisDist ≤ 1) : Place where
  height := 1 - p.axisDist
  direction := p.direction
  axisDist := 1 - p.height
  height_mem := ⟨by linarith, by linarith [p.dist_nonneg]⟩
  dist_nonneg := by linarith [p.height_mem.2]

/-- The fold's domain is exactly Will's cylinder: the folded height lies in `[0,1]` iff the
place is within distance 1 of the axis. -/
theorem fold_domain (p : Place) :
    (0 ≤ 1 - p.axisDist ∧ 1 - p.axisDist ≤ 1) ↔ p.axisDist ≤ 1 := by
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; exact ⟨by linarith, by linarith [p.dist_nonneg]⟩

/-- Will's cylinder, read in theory terms: departure at most height. -/
theorem cylinder_iff_departure_le_height (p : Place) :
    p.axisDist ≤ 1 ↔ p.departure ≤ p.height := by
  simp only [Place.departure, coneRadius]
  constructor <;> intro h <;> linarith

theorem fold_axisDist_le (p : Place) (hp : p.axisDist ≤ 1) : (fold p hp).axisDist ≤ 1 := by
  simp only [fold]; linarith [p.height_mem.1]

/-- The fold is an involution. -/
theorem fold_fold (p : Place) (hp : p.axisDist ≤ 1) :
    fold (fold p hp) (fold_axisDist_le p hp) = p :=
  place_ext (by simp [fold]) rfl (by simp [fold])

/-- The fold negates departure: a place `d` inside the surface goes to a place `d` beyond it. -/
theorem departure_fold (p : Place) (hp : p.axisDist ≤ 1) :
    (fold p hp).departure = - p.departure := by
  simp only [fold, Place.departure, coneRadius]; ring

/-- Inside (or on) the cone goes to on (or beyond) the surface, and back. -/
theorem fold_outside_iff (p : Place) (hp : p.axisDist ≤ 1) :
    0 ≤ (fold p hp).departure ↔ p.departure ≤ 0 := by
  rw [departure_fold]; exact neg_nonneg

/-- The fold fixes exactly the surface. -/
theorem fold_eq_self_iff (p : Place) (hp : p.axisDist ≤ 1) :
    fold p hp = p ↔ p.departure = 0 := by
  constructor
  · intro h
    have := departure_fold p hp
    rw [h] at this; linarith
  · intro h
    simp only [Place.departure, coneRadius] at h
    exact place_ext (by simp only [fold]; linarith) rfl (by simp only [fold]; linarith)

/-- The central axis goes to the apex level. -/
theorem fold_axis (p : Place) (hp : p.axisDist ≤ 1) (h0 : p.axisDist = 0) :
    (fold p hp).height = 1 := by
  simp [fold, h0]

/-- Reflection of the meridian half-plane (`s` = depth below A, `r` = distance from the axis)
across the line `r = k·s`. -/
def reflMer (k : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (((1 - k ^ 2) * q.1 + 2 * k * q.2) / (1 + k ^ 2), (2 * k * q.1 - (1 - k ^ 2) * q.2) / (1 + k ^ 2))

/-- At slope 1 (45°) the reflection is the swap of depth and distance. -/
theorem reflMer_one (q : ℝ × ℝ) : reflMer 1 q = (q.2, q.1) :=
  Prod.ext (by simp only [reflMer]; ring) (by simp only [reflMer]; ring)

/-- **45° is forced.** Among reflections across a line `r = k·s` (`k > 0`), only `k = 1` maps the
meridian quadrant `{s ≥ 0, r ≥ 0}` into itself. -/
theorem reflMer_quadrant_iff (k : ℝ) (hk : 0 < k) :
    (∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → 0 ≤ (reflMer k q).1 ∧ 0 ≤ (reflMer k q).2) ↔ k = 1 := by
  have hpos : 0 < 1 + k ^ 2 := by positivity
  have hne : 1 + k ^ 2 ≠ 0 := hpos.ne'
  constructor
  · intro H
    have h1 := (H (1, 0) zero_le_one le_rfl).1
    have h2 := (H (0, 1) le_rfl zero_le_one).2
    have e1 : (reflMer k (1, 0)).1 * (1 + k ^ 2) = 1 - k ^ 2 := by
      simp only [reflMer]; rw [div_mul_cancel₀ _ hne]; ring
    have e2 : (reflMer k (0, 1)).2 * (1 + k ^ 2) = k ^ 2 - 1 := by
      simp only [reflMer]; rw [div_mul_cancel₀ _ hne]; ring
    have a1 : 0 ≤ 1 - k ^ 2 := by rw [← e1]; exact mul_nonneg h1 hpos.le
    have a2 : 0 ≤ k ^ 2 - 1 := by rw [← e2]; exact mul_nonneg h2 hpos.le
    nlinarith
  · rintro rfl q h1 h2
    rw [reflMer_one]; exact ⟨h2, h1⟩

/-! ## a. Turns about the axis: the readings cannot see them -/

/-- A turn of the horizontal plane by a linear isometry (a rotation about the central axis, or a
reflection through a vertical plane containing it, e.g. the input/output swap); height fixed. -/
def turn (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) : Point → Point :=
  Prod.map L id

theorem turn_mem_cone (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (p : Point) :
    turn L p ∈ cone ↔ p ∈ cone := by
  simp [turn, cone]

theorem measurePreserving_turn (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (turn L) (volume : Measure Point) volume := by
  rw [Measure.volume_eq_prod]
  exact (LinearIsometryEquiv.measurePreserving L).prod (MeasurePreserving.id volume)

/-- The state space turned by `L`. -/
def turnSS (S : StateSpace) (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    StateSpace where
  carrier := turn L.symm ⁻¹' S.carrier
  measurable := (measurePreserving_turn L.symm).measurable S.measurable
  cone_subset := fun p hp => S.cone_subset ((turn_mem_cone L.symm p).2 hp)
  slab := fun p hp => by simpa [turn] using S.slab _ hp
  finite := by
    rw [(measurePreserving_turn L.symm).measure_preimage S.measurable.nullMeasurableSet]
    exact S.finite

/-- **Turn invariance of the gap.** -/
theorem residualVolume_turn (S : StateSpace)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (turnSS S L).residualVolume = S.residualVolume := by
  unfold StateSpace.residualVolume turnSS
  rw [(measurePreserving_turn L.symm).measure_preimage S.measurable.nullMeasurableSet]

/-- **The gap changes by no more than the shape moved.** For every turn `L`, the change in gap is
at most the volume between one state space and the other turned by `L`. Turning is free: only the
part of the motion that no turn can undo can change the gap. -/
theorem gap_change_le_turn (S₁ S₂ : StateSpace)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    |S₁.residualVolume - S₂.residualVolume| ≤
      (volume (symmDiff S₁.carrier (turnSS S₂ L).carrier)).toReal := by
  have := Obelisk.Research.gap_change_le S₁ (turnSS S₂ L)
  rwa [residualVolume_turn] at this

/-- A drawing rule (from the set of expression places to a state space) that commutes with every
turn. ADDED: a candidate constraint on the open drawing rule (§12). -/
def TurnEquivariant (draw : Set Point → StateSpace) : Prop :=
  ∀ (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (X : Set Point),
    (draw (turn L '' X)).carrier = (turnSS (draw X) L).carrier

/-- Under a turn-equivariant drawing rule, turning every expression leaves the gap unchanged. -/
theorem gap_draw_turn (draw : Set Point → StateSpace) (hd : TurnEquivariant draw)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (X : Set Point) :
    (draw (turn L '' X)).residualVolume = (draw X).residualVolume := by
  have : (draw (turn L '' X)).residualVolume = (turnSS (draw X) L).residualVolume := by
    unfold StateSpace.residualVolume; rw [hd L X]
  rw [this, residualVolume_turn]

/-- **Rigid turning is L3-silent.** If the record at `t` shows the gap of the state space at `t′`
turned rigidly about the axis, then L3 = 0, whatever the normalization. -/
theorem L3_rigid_turn {M Ax : Type*} [LinearOrder M] (D : WindowData M Ax) (n : Normalization)
    (S : StateSpace) (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h0 : D.gapStart = some S.residualVolume)
    (h1 : D.gapStop = some (turnSS S L).residualVolume) : D.L3 n = some 0 := by
  simp [WindowData.L3, WindowData.rawChange, h0, h1, residualVolume_turn, n.map_zero]

/-! ## b. Curie-type lemma: a unique circulating cycle forces input/output asymmetry -/

/-- If the set of attracting cycles is closed under a mirror `R` that negates winding, and there
is exactly one attracting cycle, then that cycle has winding zero. Contrapositive: a unique
attracting cycle with non-zero winding means the dynamics do not commute with `R`. -/
theorem curie_unique_cycle {C : Type*} (R : C → C) (wind : C → ℤ)
    (hw : ∀ c, wind (R c) = - wind c) (Att : Set C) (hR : ∀ c ∈ Att, R c ∈ Att) (c : C)
    (huniq : Att = {c}) : wind c = 0 := by
  have hc : c ∈ Att := by rw [huniq]; rfl
  have hRc : R c ∈ Att := hR c hc
  rw [huniq] at hRc
  have hfix : R c = c := hRc
  have := hw c
  rw [hfix] at this
  omega

end

end Obelisk.Deep.L08

#print axioms Obelisk.Deep.L08.reflMer_quadrant_iff
#print axioms Obelisk.Deep.L08.departure_fold
#print axioms Obelisk.Deep.L08.fold_fold
#print axioms Obelisk.Deep.L08.fold_eq_self_iff
#print axioms Obelisk.Deep.L08.residualVolume_turn
#print axioms Obelisk.Deep.L08.gap_change_le_turn
#print axioms Obelisk.Deep.L08.gap_draw_turn
#print axioms Obelisk.Deep.L08.L3_rigid_turn
#print axioms Obelisk.Deep.L08.curie_unique_cycle
