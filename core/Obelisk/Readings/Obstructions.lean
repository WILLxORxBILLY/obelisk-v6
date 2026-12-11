import Obelisk.Contraction
import Obelisk.Readings.Hierarchy
import Obelisk.Pairs
import Obelisk.Readings.Distance
import Obelisk.Symmetry
import Obelisk.Readings.Walk

/-! **Carried into v6** from obelisk-v5 `Obelisk/Obstructions.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Mixed: pooled readings, ring and uniform weights, the half-turn, `inside_stays_inside`, and squared distance to `A` (`Readings.Distance`). Adds ring and uniform pooling weights and squared Euclidean distance (`Readings.Distance`) in parts; `relabel` is now `Obelisk.Symmetry.relabel`. -/

/-!
# What is ruled out, and what each layer adds

On any host with a mirror (`Meridional2D`):
* `pooled_blind_to_partner_relabel`, `pooled_blind_to_partner_transfer`: a reading that pools both
  endpoints cannot see anything moved between a site and its partner. This holds because pooling
  treats the two endpoints alike and the partner map exchanges them.

On a weighted host (`WeightedHost`), ring weight against uniform weight:
* `ring_partner_weight`, `ring_pair_weight`: under the ring weight a site and its partner together
  weigh `x + y`. This is the weight of the single-table rival in the arena.
* `ring_partner_weights_differ` against `uniform_partner_weights_equal`: off the diagonal the two
  partners weigh differently under the ring weight and equally under a uniform one.
* `ring_weight_needed`: the flat slice is a weighted host on which the first conclusion fails.

On the coordinates:
* `halfTurn_preserves`, `halfTurn_fixes_only_axis`, `reading_halfTurn`, `no_marker_survives`: the
  half-turn about the axis keeps the closed region `C` and every distance to `A`, fixes only the axis, and
  reverses every linear marker of horizontal direction.
* `angle_is_inert`: separately, nothing in `Primitives.lean` or `Geometry.lean` reads the angle.
* `inside_stays_inside`, `swap_breaks_time_order`: the causal reading of the boundary.
* `snapshot_cannot_predict`, `endpoint_totals_cannot_predict`,
  `endpoint_totals_cannot_predict_arrivals`: equal endpoint totals, different coincident mass and
  different arrival records.
* `sqDistApex_contract`, `secondMoment_contract`, `contraction_fixes_only_apex`,
  `secondMoment_zero_at_apex`: shrinking toward `A`, for finite weighted samples of points,
  using squared distance to `A` (the page speaks of mean distance; squared distance stays rational).

The rational opposite-gradient witness is in `Obelisk.InteriorGradients`. V3 supplies the
continuous mirror-norm theorem in `MirrorMeasure.lean` with Mathlib and the hand proof for
the negative mode of the shelved operator.
-/
namespace Obelisk

open Lean.Grind

/-! ## The pooled reading and the partner map -/

section Pooled
variable {H α : Type} [CommRing α] [LE α] [Meridional2D H α]

/-- A finite state on a host: entries (site, amount). Sites need not be admissible: a state may
sit on exterior and interior sites alike. -/
abbrev State (H α : Type) := List (H × α)

/-- The reading that pools both endpoints, tested against a function `w` of depth:
`Σ amount · (w (radial depth) + w (vertical depth))`. Taking `w` to be the indicator of a bin
gives the pooled total in that bin. -/
def pooled (w : α → α) (s : State H α) : α :=
  s.foldr (fun e acc => e.2 * (w (PairSpace.depthX e.1) + w (PairSpace.depthY e.1)) + acc) 0

/-- Move every entry to its partner site. -/
def toPartners (s : State H α) : State H α := s.map (fun e => (Meridional2D.partner e.1, e.2))

/-- The pooled reading of a state is the pooled reading of its mirror image. -/
theorem pooled_blind_to_partner_relabel (w : α → α) (s : State H α) :
    pooled w (toPartners s) = pooled w s := by
  induction s with
  | nil => rfl
  | cons e t ih =>
    have ⟨hx, hy⟩ := Meridional2D.partner_swaps_depths (α := α) e.1
    simp only [pooled, toPartners, List.map, List.foldr] at ih ⊢
    rw [ih, hx, hy]; grind

/-- Mirroring a state twice returns it. -/
theorem toPartners_toPartners (s : State H α) : toPartners (toPartners s) = s := by
  induction s with
  | nil => rfl
  | cons e t ih =>
    simp only [toPartners, List.map] at ih ⊢
    rw [ih, Meridional2D.partner_involutive]

/-- Moving an amount `a` from a site to its partner leaves the pooled reading unchanged, for
every test function. The reading counts amounts by depth only, so no measure enters. -/
theorem pooled_blind_to_partner_transfer (w : α → α) (s : State H α) (p : H) (a : α) :
    pooled w ((p, -a) :: (Meridional2D.partner p, a) :: s) = pooled w s := by
  have ⟨hx, hy⟩ := Meridional2D.partner_swaps_depths (α := α) p
  simp only [pooled, List.foldr]
  rw [hx, hy]; grind

end Pooled

/-! ## Ring weight against uniform weight -/

section Weights
variable {H α : Type} [CommRing α] [LE α] [WeightedHost H α]

/-- Under the ring weight, the partner of a site carries the other depth as its weight. -/
theorem ring_partner_weight (hr : RingWeighted H) (p : H) :
    WeightedHost.weight (Meridional2D.partner p) = PairSpace.depthX (α := α) p := by
  rw [hr]
  exact (Meridional2D.partner_swaps_depths p).2

/-- Under the ring weight, a site and its partner together weigh `x + y`. A single field on one
table of pairs with this weight is therefore a rival to two fields exchanging across the mirror. -/
theorem ring_pair_weight (hr : RingWeighted H) (p : H) :
    WeightedHost.weight p + WeightedHost.weight (Meridional2D.partner p)
      = PairSpace.depthX (α := α) p + PairSpace.depthY p := by
  rw [ring_partner_weight hr, hr]; grind

/-- Under a uniform weight a site and its partner weigh the same. -/
theorem uniform_partner_weights_equal (hu : UniformWeighted H) (p : H) :
    WeightedHost.weight (Meridional2D.partner p) = (WeightedHost.weight p : α) :=
  hu _ _

end Weights

/-- Under the ring weight, off the diagonal a site and its partner weigh differently. -/
theorem ring_partner_weights_differ {H α : Type} [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [WeightedHost H α] (hr : RingWeighted H) (p : H)
    (h : PairSpace.depthX (α := α) p < PairSpace.depthY p) :
    WeightedHost.weight (Meridional2D.partner p) ≠ (WeightedHost.weight p : α) := by
  rw [ring_partner_weight hr, hr]
  grind

/-- The ring-weight hypothesis is needed: the flat slice is a weighted host with an off-diagonal
admissible site whose partner weighs the same. -/
theorem ring_weight_needed :
    ∃ p : FlatMeridianPt Rat, PairSpace.Admissible (α := Rat) p ∧
      PairSpace.depthX (α := Rat) p < PairSpace.depthY p ∧
      WeightedHost.weight (Meridional2D.partner p) = (WeightedHost.weight p : Rat) :=
  ⟨⟨1 / 4, 1 / 2⟩, by simp only [PairSpace.Admissible]; grind,
    by simp only [PairSpace.depthX, PairSpace.depthY]; grind, rfl⟩

/-! ## The half-turn about the axis -/

/-- A point of space in Cartesian coordinates: horizontal `u, v` and height `h`. Its radius `r`
satisfies `r² = u² + v²`. -/
structure Cart (α : Type) where
  u : α
  v : α
  h : α

section HalfTurnDefs
variable {α : Type} [CommRing α]

/-- Squared distance from the axis. -/
def sqRadius (c : Cart α) : α := c.u ^ 2 + c.v ^ 2

/-- Squared distance from the point `A`, `(0, 0, 1)`. -/
def sqDistApexCart (c : Cart α) : α := sqRadius c + (1 - c.h) ^ 2

/-- The half-turn about the axis. -/
def halfTurn (c : Cart α) : Cart α := ⟨-c.u, -c.v, c.h⟩

/-- A marker of horizontal direction that is linear in horizontal position. -/
def reading (a b : α) (c : Cart α) : α := a * c.u + b * c.v

/-- The half-turn reverses every such marker. -/
theorem reading_halfTurn (a b : α) (c : Cart α) : reading a b (halfTurn c) = -reading a b c := by
  simp only [reading, halfTurn]; grind

end HalfTurnDefs

section HalfTurnOrder
variable {α : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Membership in the closed region `C`: `0 ≤ h ≤ 1` and `r² ≤ (1 - h)²`. -/
def InConeCart (c : Cart α) : Prop := 0 ≤ c.h ∧ c.h ≤ 1 ∧ sqRadius c ≤ (1 - c.h) ^ 2

/-- The half-turn keeps the closed region `C`, the height, the distance from the axis and the
distance from `A`. -/
theorem halfTurn_preserves (c : Cart α) :
    (InConeCart (halfTurn c) ↔ InConeCart c) ∧ (halfTurn c).h = c.h ∧
    sqRadius (halfTurn c) = sqRadius c ∧ sqDistApexCart (halfTurn c) = sqDistApexCart c := by
  simp only [InConeCart, sqDistApexCart, sqRadius, halfTurn]; grind

/-- The half-turn fixes exactly the points of the axis. -/
theorem halfTurn_fixes_only_axis (c : Cart α) : halfTurn c = c ↔ c.u = 0 ∧ c.v = 0 := by
  cases c; simp only [halfTurn, Cart.mk.injEq]; grind

/-- A marker that the half-turn leaves unchanged at a point is zero there. So no linear marker of
horizontal direction is fixed by the closed region's own symmetry. -/
theorem no_marker_survives (a b : α) (c : Cart α)
    (h : reading a b (halfTurn c) = reading a b c) : reading a b c = 0 := by
  rw [reading_halfTurn] at h; grind

end HalfTurnOrder

section Relabel
variable {α : Type} {Θ : Type} [CommRing α] [LE α] [LT α]

-- `relabel` is `Obelisk.Symmetry.relabel` (same definition).


/-- The definitions of `Primitives.lean` and `Geometry.lean` listed here never read the angle:
they are unchanged by any map of it, including maps that are not symmetries of the closed region `C`. This is a
statement about how the geometry is written in Lean (every theorem there is about one meridian),
not about the half-turn; for that see `halfTurn_preserves`. -/
theorem angle_is_inert (τ : Θ → Θ) (p : Pt α Θ) :
    (IsCell (relabel τ p) ↔ IsCell p) ∧
    radialSetpoint (relabel τ p) = relabel τ (radialSetpoint p) ∧
    verticalSetpoint (relabel τ p) = relabel τ (verticalSetpoint p) ∧
    swap (relabel τ p) = relabel τ (swap p) ∧
    departure (relabel τ p) = departure p ∧
    sqDistApex (relabel τ p) = sqDistApex p :=
  ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩

end Relabel

/-! ## The causal reading -/

section Causal
variable {α : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Read depth below `A` as time, `t = 1 - h`, with speed at most one. A signal that starts
inside the boundary (`r < t`) and has moved no farther than the elapsed time allows is still inside. -/
theorem inside_stays_inside (r t r' t' : α) (hin : r < t) (hspeed : r' ≤ r + (t' - t)) :
    r' < t' := by grind

end Causal

/-- The mirror does not respect that time order: two events at one radius and successive times are
sent to two events at one time. -/
theorem swap_breaks_time_order :
    ∃ p q : Pt Rat Unit, p.r = q.r ∧ pairX p < pairX q ∧ pairX (swap p) = pairX (swap q) :=
  ⟨⟨1 / 2, (), 3 / 4⟩, ⟨1 / 2, (), 1 / 4⟩, by simp only [pairX, swap]; grind⟩

/-! ## Same reading now, different records -/

/-- If one snapshot is shared by two preparations whose other records differ, no rule can compute
that record from the snapshot. -/
theorem snapshot_cannot_predict {S A B : Type} (snap : S → A) (later : S → B) (u v : S)
    (hsame : snap u = snap v) (hdiff : later u ≠ later v) :
    ¬ ∃ f : A → B, ∀ s, f (snap s) = later s := by
  intro ⟨f, hf⟩
  exact hdiff (by rw [← hf u, ← hf v, hsame])

theorem table_totals_eq :
    (radialTotal prepI, verticalTotal prepI) = (radialTotal prepII, verticalTotal prepII) := by
  have h := table_same_totals
  have h1 : radialTotal prepI = radialTotal prepII := funext fun k => (h k).1
  have h2 : verticalTotal prepI = verticalTotal prepII := funext fun k => (h k).2
  rw [h1, h2]

/-- No rule computes the mass with coincident endpoints from the two endpoint totals. -/
theorem endpoint_totals_cannot_predict :
    ¬ ∃ f : (Nat → Rat) × (Nat → Rat) → Rat,
      ∀ s : Table, f (radialTotal s, verticalTotal s) = coincidentMass s := by
  apply snapshot_cannot_predict (fun s : Table => (radialTotal s, verticalTotal s))
    coincidentMass prepI prepII table_totals_eq
  have h := table_coincident_mass
  rw [h.1, h.2]; grind

/-- No rule computes the arrival record under v1's sending rule from the two endpoint totals, if
the two shares have nonzero sum: the same totals now, different arrivals later. -/
theorem endpoint_totals_cannot_predict_arrivals (a pD pX : Rat) (hp : pD + pX ≠ 0) :
    ¬ ∃ f : (Nat → Rat) × (Nat → Rat) → Rat,
      ∀ s : Table, f (radialTotal s, verticalTotal s) = arrivalBy (kappa a pD pX) (ofTable s) 2 0 := by
  apply snapshot_cannot_predict (fun s : Table => (radialTotal s, verticalTotal s))
    (fun s => arrivalBy (kappa a pD pX) (ofTable s) 2 0) prepI prepII table_totals_eq
  have h := table_arrival_steps_differ a pD pX
  rw [h.1, h.2]; grind

/-! ## Shrinking toward `A` -/

section Contract
variable {α : Type} {Θ : Type} [CommRing α]

/-- Shrinking by `c` multiplies squared distance to `A` by `c²`. -/
theorem sqDistApex_contract (c : α) (p : Pt α Θ) :
    sqDistApex (contract c p) = c ^ 2 * sqDistApex p :=
  contract_scales_sq_dist_to_apex c p

end Contract

section Moments
variable {Θ : Type}

/-- Second moment `Σ mass · squared apex distance` of a finite sample of (mass, point). -/
def secondMoment (s : List (Rat × Pt Rat Θ)) : Rat :=
  s.foldr (fun e acc => e.1 * sqDistApex e.2 + acc) 0

/-- Shrink every point of a sample toward `A`. -/
def contractSample (c : Rat) (s : List (Rat × Pt Rat Θ)) : List (Rat × Pt Rat Θ) :=
  s.map (fun e => (e.1, contract c e.2))

theorem secondMoment_contract (c : Rat) (s : List (Rat × Pt Rat Θ)) :
    secondMoment (contractSample c s) = c ^ 2 * secondMoment s := by
  induction s with
  | nil => simp only [secondMoment, contractSample, List.map, List.foldr]; grind
  | cons e t ih =>
    simp only [secondMoment, contractSample, List.map, List.foldr] at ih ⊢
    rw [ih, sqDistApex_contract]; grind

/-- A sample whose second moment is unchanged by shrinking toward `A` with `0 ≤ c < 1` has
second moment zero. -/
theorem contraction_fixes_only_apex (c : Rat) (h0 : 0 ≤ c) (h1 : c < 1)
    (s : List (Rat × Pt Rat Θ)) (h : secondMoment (contractSample c s) = secondMoment s) :
    secondMoment s = 0 := by
  rw [secondMoment_contract] at h
  have h2 : c * c ≤ c * 1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h1) h0
  have h3 : (c * c - 1) * secondMoment s = 0 := by grind
  rcases Rat.mul_eq_zero.mp h3 with h4 | h4
  · exfalso; grind
  · exact h4

theorem sqDistApex_nonneg (p : Pt Rat Θ) : 0 ≤ sqDistApex p := by
  have sq : ∀ x : Rat, 0 ≤ x * x := fun x => by
    by_cases hx : 0 ≤ x
    · exact Rat.mul_nonneg hx hx
    · have hn : 0 ≤ -x := by grind
      have := Rat.mul_nonneg hn hn
      grind
  have h1 := sq p.r
  have h2 := sq (1 - p.h)
  simp only [sqDistApex]; grind

/-- With nonnegative masses, zero second moment means every sample point has zero mass or zero
distance to `A`. -/
theorem secondMoment_zero_at_apex (s : List (Rat × Pt Rat Θ)) (hpos : ∀ e ∈ s, 0 ≤ e.1)
    (h : secondMoment s = 0) : ∀ e ∈ s, e.1 * sqDistApex e.2 = 0 := by
  have hnn : ∀ u : List (Rat × Pt Rat Θ), (∀ e ∈ u, 0 ≤ e.1) → 0 ≤ secondMoment u := by
    intro u hu
    induction u with
    | nil => simp only [secondMoment, List.foldr]; grind
    | cons b v ihv =>
      have h1 := Rat.mul_nonneg (hu b (List.mem_cons_self ..)) (sqDistApex_nonneg b.2)
      have h2 := ihv (fun e he => hu e (List.mem_cons_of_mem _ he))
      simp only [secondMoment, List.foldr] at h2 ⊢; grind
  induction s with
  | nil => intro e he; cases he
  | cons a t ih =>
    have ha := Rat.mul_nonneg (hpos a (List.mem_cons_self ..)) (sqDistApex_nonneg a.2)
    have ht := hnn t (fun e he => hpos e (List.mem_cons_of_mem _ he))
    simp only [secondMoment, List.foldr] at h ht
    intro e he
    cases he with
    | head => grind
    | tail _ hmem =>
      exact ih (fun e he => hpos e (List.mem_cons_of_mem _ he))
        (by simp only [secondMoment]; grind) e hmem

end Moments

end Obelisk
