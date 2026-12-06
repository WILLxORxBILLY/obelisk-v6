import Obelisk.Geometry

/-!
# Two setpoints name one cell; endpoint totals lose the pairing

Lean core only. Uses plus, minus, order and finite sums of rationals; no distance, angle,
measure or step in time.

1. `ofPair_pair`, `pair_ofPair`, `pair_injective`: a point is its pair of setpoint depths
   `(x, y) = (1 - h, r)`, and the pair determines the point.
2. `isCell_ofPair_iff`, `setpoints_ofPair`, `setpoints_coincide_iff`: cells are the pairs with
   `0 < x ≤ y ≤ 1`; the two setpoints coincide exactly on the boundary.
3. `swapped_pairs_same_totals`, `table_same_totals`: two different assignments of weight to
   pairs with the same total at every radial setpoint and at every vertical setpoint.

Here `Table` is a finite list of weighted pairs of setpoint bins.

Source: obelisk-v5 `Obelisk/Pairs.lean` (main, cfbdb4f), lines 33 to 189 and the definition
`ofTable`, unchanged. The rest of that file (a walk with steps in time) is not in v6.
-/
namespace Obelisk

open Lean.Grind

section PairCoordinates
variable {α : Type} {Θ : Type} [CommRing α]

/-- Depth below the apex of the radial setpoint: `x = 1 - h`. -/
def pairX (p : Pt α Θ) : α := 1 - p.h

/-- Depth below the apex of the vertical setpoint: `y = r`. -/
def pairY (p : Pt α Θ) : α := p.r

/-- The point whose setpoints sit at depths `x` and `y` in meridian `θ`. -/
def ofPair (x y : α) (θ : Θ) : Pt α Θ := ⟨y, θ, 1 - x⟩

theorem ofPair_pair (p : Pt α Θ) : ofPair (pairX p) (pairY p) p.θ = p := by
  cases p; simp only [ofPair, pairX, pairY, Pt.mk.injEq]; grind

theorem pair_ofPair (x y : α) (θ : Θ) :
    pairX (ofPair x y θ) = x ∧ pairY (ofPair x y θ) = y ∧ (ofPair x y θ).θ = θ := by
  simp only [ofPair, pairX, pairY]; grind

/-- Two points with the same two setpoint depths in the same meridian are the same point. -/
theorem pair_injective (p q : Pt α Θ) (hx : pairX p = pairX q) (hy : pairY p = pairY q)
    (hθ : p.θ = q.θ) : p = q := by
  cases p; cases q; simp only [pairX, pairY, Pt.mk.injEq] at *; grind

/-- Projecting the cell named by `(x, y)` returns the surface points at depths `x` and `y`. -/
theorem setpoints_ofPair (x y : α) (θ : Θ) :
    radialSetpoint (ofPair x y θ) = ofPair x x θ ∧
    verticalSetpoint (ofPair x y θ) = ofPair y y θ := by
  simp only [radialSetpoint, verticalSetpoint, ofPair, Pt.mk.injEq]; grind

/-- The two setpoints of a point coincide exactly on the diagonal `x = y`. -/
theorem setpoints_coincide_iff (p : Pt α Θ) :
    radialSetpoint p = verticalSetpoint p ↔ pairX p = pairY p := by
  cases p; simp only [radialSetpoint, verticalSetpoint, pairX, pairY, Pt.mk.injEq]; grind

/-- The signed arm length is the difference of the two depths. -/
theorem departure_eq_pair (p : Pt α Θ) : departure p = pairY p - pairX p := by
  simp only [departure, pairX, pairY]; grind

end PairCoordinates

section PairRange
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- The cells are exactly the pairs `0 < x ≤ y ≤ 1`. -/
theorem isCell_ofPair_iff (x y : α) (θ : Θ) : IsCell (ofPair x y θ) ↔ 0 < x ∧ x ≤ y ∧ y ≤ 1 := by
  rw [isCell_iff_inCellDomain]; simp only [InCellDomain, ofPair]; grind

/-- Two admissible cells can exchange vertical endpoints exactly when each
radial endpoint lies no deeper than the other cell's vertical endpoint. -/
theorem crossed_cells_iff (x y u v : α) (θ : Θ)
    (hp : IsCell (ofPair x y θ)) (hq : IsCell (ofPair u v θ)) :
    (IsCell (ofPair x v θ) ∧ IsCell (ofPair u y θ)) ↔ x ≤ v ∧ u ≤ y := by
  rw [isCell_ofPair_iff] at hp hq
  simp only [isCell_ofPair_iff]
  constructor
  · exact fun h => ⟨h.1.2.1, h.2.2.1⟩
  · exact fun h => ⟨⟨hp.1, h.1, hq.2.2⟩, ⟨hq.1, h.2, hp.2.2⟩⟩

/-- The one-anchor fixture of the sealed pairing experiment (`arena/apex_pairing`):
pads at depths `l`, `3l`, `9l` and a fixed anchor `a`, with the radial addresses on the
two moving pads `l` and `3l`. Pairing I occupies `(l, 9l)` and `(3l, a)`; pairing II
occupies `(l, a)` and `(3l, 9l)`. All four cells are admissible for every `l` with
`0 < l`, `9l ≤ 1` and `3l ≤ a ≤ 1`, so the switch survives the limit `l → 0`. The
crossing conditions of `crossed_cells_iff` are `l ≤ a` and `3l ≤ 9l`; neither compares a
fixed radial pad with a moving vertical one, which is what produces the cutoff when a
whole cell is held fixed. -/
theorem one_anchor_pairings_admissible (l a : α) (θ : Θ)
    (hl : 0 < l) (h9 : 9 * l ≤ 1) (h3a : 3 * l ≤ a) (ha : a ≤ 1) :
    (IsCell (ofPair l (9 * l) θ) ∧ IsCell (ofPair (3 * l) a θ)) ∧
      (IsCell (ofPair l a θ) ∧ IsCell (ofPair (3 * l) (9 * l) θ)) := by
  have hI1 : IsCell (ofPair l (9 * l) θ) := by
    rw [isCell_ofPair_iff]; refine ⟨hl, ?_, h9⟩; grind
  have hI2 : IsCell (ofPair (3 * l) a θ) := by
    rw [isCell_ofPair_iff]; refine ⟨?_, h3a, ha⟩; grind
  refine ⟨⟨hI1, hI2⟩, (crossed_cells_iff l (9 * l) (3 * l) a θ hI1 hI2).2 ⟨?_, ?_⟩⟩ <;> grind

end PairRange

/-! ## Endpoint totals -/

/-- A finite preparation on one meridian: entries (radial bin, vertical bin, mass). -/
abbrev Table := List (Nat × Nat × Rat)

/-- Mass whose radial endpoint is bin `k`. -/
def radialTotal (s : Table) (k : Nat) : Rat :=
  s.foldr (fun e acc => (if e.1 = k then e.2.2 else 0) + acc) 0

/-- Mass whose vertical endpoint is bin `k`. -/
def verticalTotal (s : Table) (k : Nat) : Rat :=
  s.foldr (fun e acc => (if e.2.1 = k then e.2.2 else 0) + acc) 0

/-- Mass on entries whose two endpoints are the same bin. -/
def coincidentMass (s : Table) : Rat :=
  s.foldr (fun e acc => (if e.1 = e.2.1 then e.2.2 else 0) + acc) 0

/-- Exchanging which vertical endpoint goes with which radial endpoint, at equal mass, changes
neither endpoint total at any bin. -/
theorem swapped_pairs_same_totals (i i' j j' k : Nat) (m : Rat) :
    radialTotal [(i, j, m), (i', j', m)] k = radialTotal [(i, j', m), (i', j, m)] k ∧
    verticalTotal [(i, j, m), (i', j', m)] k = verticalTotal [(i, j', m), (i', j, m)] k := by
  simp only [radialTotal, verticalTotal, List.foldr]; grind

/-- Preparation I of the page: pairs (1, 2) and (2, 3), half the mass each. -/
def prepI : Table := [(1, 2, 1 / 2), (2, 3, 1 / 2)]

/-- Preparation II of the page: pairs (1, 3) and (2, 2), half the mass each. -/
def prepII : Table := [(1, 3, 1 / 2), (2, 2, 1 / 2)]

/-- Both endpoint totals agree at every bin. -/
theorem table_same_totals (k : Nat) :
    radialTotal prepI k = radialTotal prepII k ∧ verticalTotal prepI k = verticalTotal prepII k :=
  swapped_pairs_same_totals 1 2 2 3 k (1 / 2)

/-- The preparations are different: one has no mass with coincident endpoints, the other half. -/
theorem table_coincident_mass : coincidentMass prepI = 0 ∧ coincidentMass prepII = 1 / 2 := by
  simp only [coincidentMass, prepI, prepII, List.foldr]; grind

/-! ## Finite sums -/

/-- `Σ_{i < n} f i`. -/
def sumTo (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => sumTo n f + f n

theorem sumTo_zero (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → f i = 0) : sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [sumTo, h1, h2]; grind

theorem sumTo_sub (n : Nat) (f g : Nat → Rat) :
    sumTo n f - sumTo n g = sumTo n (fun i => f i - g i) := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo, ← ih]; grind

theorem sumTo_single (n j : Nat) (f : Nat → Rat) (hj : j < n)
    (h : ∀ i, i < n → i ≠ j → f i = 0) : sumTo n f = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases hjn : j = n
    · have hz := sumTo_zero n f (fun i hi => h i (by omega) (by omega))
      rw [hz, hjn]; grind
    · have h1 := ih (by omega) (fun i hi hne => h i (by omega) hne)
      have h2 := h n (by omega) (fun hc => hjn hc.symm)
      rw [h1, h2]; grind

/-- A list table as a function of (radial bin, vertical bin). -/
def ofTable (s : Table) : Nat → Nat → Rat := fun x y =>
  s.foldr (fun e acc => (if e.1 = x ∧ e.2.1 = y then e.2.2 else 0) + acc) 0

end Obelisk
