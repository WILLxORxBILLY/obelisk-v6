import Obelisk.Readings.Dynamics.Observed

/-!
# Reading: when a consolidation keeps what later steps need, and a holonomy kept by the present state

Lean core only. Uses `Dynamics.Observed` (`Descends`, `descends_iff_lumpable`, `steps`) and so the
reduction of `Dynamics.Closure`.

**1. The coarsest consolidation a step keeps.** For a deterministic step `T` and a consolidation
`q`, call `q'` closed for `T` when `T` descends to `q'` (`Observed.Descends`), which is lumpability
of `T`'s table for `q'` (`Observed.descends_iff_lumpable`). `closed_refines_orbit`: a closed `q'`
that refines `q` (`q'` equal forces `q` equal) also keeps `q` of every later state `Tᵏ x`. So the
coarsest closed refinement of `q` is the reading of the whole future `x ↦ (q x, q (T x), …)`.

**2. The four distinctions with a braiding.** Two of the four distinctions `0, 1, 2, 3` (`0` is,
`1` neither, `2` is not, `3` both) as the state `4 x + y`, sixteen states. The braiding
`B (x, y) = (2x − y mod 4, x)` (the dihedral quandle on four points). The consolidation `rails`
keeps only how many of the two carry each of the two marks (is carries the first, is not the second,
both carry both, neither carries none): nine values out of sixteen states (`rails_count`).
* `braid_order`: `B⁴ = 1`, while `B² ≠ 1`.
* `twist_descends`: the full twist `B²` descends to `rails`: the rail counts are all the future needs
  under repeated full twists.
* `braid_not_descends`: `B` does not: the pairs `(is, neither)` and `(neither, is)` have equal rail
  counts, and after `B` they are `(both, is)` and `(is not, neither)`, whose counts differ.
* `orbit_descends`, `orbit_count`: the reading of the next four rail counts is closed under `B` and has
  thirteen values; `coarsest_closed`: every closed consolidation finer than `rails` is finer than it.
  So exact compression under `B` needs thirteen states, under `B²` nine. The counts for `n`
  distinctions under full twists of any pair (`9, 56, 233, 972, 3981, 16144` for `n = 2, …, 7`,
  against `(n + 1)²` rail counts) are exact certificates in `engine/dynamics/consolidation.py`.

**3. A holonomy kept by the present state.** Three edges of a triangle each carry a sign, as the
eight states `0, …, 7` (bit `e` the sign of edge `e`). A gauge move at a vertex flips its two edges.
`gauge_keeps`: every gauge move keeps the product of the signs round the triangle (the holonomy);
`gauge_orbits`: two labellings are joined by a gauge move or none exactly when their holonomies
agree. `walk_lumpable`, `walk_keeps_holonomy`: the walk that moves at a uniformly chosen vertex
(stochastic, the same table at every step, so a semigroup) is lumpable for the holonomy, and on it
is the identity: the bit is kept for every number of steps with no register beyond the present
labelling, and a compaction of the labelling keeps it exactly when it keeps the holonomy.
-/

namespace Obelisk.Readings.Dynamics.Consolidation

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open Obelisk.Readings.Dynamics.Closure Obelisk.Readings.Dynamics.Observed

/-! ## 1. The coarsest closed refinement -/

theorem steps_lt (N : Nat) (T : Nat → Nat) (hT : ∀ j, j < N → T j < N) (k j : Nat) (hj : j < N) :
    steps T k j < N := by
  induction k generalizing j with
  | zero => exact hj
  | succ k ih => exact ih (T j) (hT j hj)

/-- **A closed refinement keeps the whole future of the coarser reading.** -/
theorem closed_refines_orbit (N : Nat) (q q' T : Nat → Nat) (hT : ∀ j, j < N → T j < N)
    (href : ∀ j j', j < N → j' < N → q' j = q' j' → q j = q j') (hD : Descends N q' T) :
    ∀ k j j', j < N → j' < N → q' j = q' j' → q (steps T k j) = q (steps T k j') := by
  intro k
  induction k with
  | zero => intro j j' hj hj' h; exact href j j' hj hj' h
  | succ k ih =>
    intro j j' hj hj' h
    exact ih (T j) (T j') (hT j hj) (hT j' hj') (hD j j' hj hj' h)

/-! ## 2. The braiding on two of the four distinctions -/

/-- `s_x(y) = 2x − y mod 4`. -/
def refl (x y : Nat) : Nat := (2 * x + 4 - y % 4) % 4

/-- The braiding on the state `4 x + y`. -/
def braid (j : Nat) : Nat := 4 * refl (j / 4) (j % 4) + j / 4

/-- The first mark: is (`0`) and both (`3`). -/
def mark0 (a : Nat) : Nat := if a = 0 ∨ a = 3 then 1 else 0
/-- The second mark: is not (`2`) and both (`3`). -/
def mark1 (a : Nat) : Nat := if a = 2 ∨ a = 3 then 1 else 0

/-- How many of the two carry each mark, as one number below nine. -/
def rails (j : Nat) : Nat := 3 * (mark0 (j / 4) + mark0 (j % 4)) + (mark1 (j / 4) + mark1 (j % 4))

/-- The number of distinct values of `f` on `0, …, n − 1`. -/
def countValues (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).eraseDups.length

theorem rails_count : countValues 16 rails = 9 := by decide

theorem braid_lt : ∀ j, j < 16 → braid j < 16 := by
  intro j hj; unfold braid refl; omega

theorem braid_order : (∀ j, j < 16 → braid (braid (braid (braid j))) = j) ∧ braid (braid 1) ≠ 1 := by
  decide

/-- **The full twist descends to the rail counts.** -/
theorem twist_descends : Descends 16 rails (fun j => braid (braid j)) := by
  have h : ∀ j, j < 16 → ∀ j', j' < 16 → rails j = rails j' →
      rails (braid (braid j)) = rails (braid (braid j')) := by decide
  exact fun j j' hj hj' => h j hj j' hj'

/-- **The braiding does not**: `(is, neither)` and `(neither, is)`. -/
theorem braid_not_descends : ¬ Descends 16 rails braid := by
  intro h
  have := h 1 4 (by omega) (by omega) (by decide)
  revert this; decide

/-- The rail counts of the next four states, as one number. -/
def orbitRead (j : Nat) : Nat :=
  rails j + 9 * (rails (braid j) + 9 * (rails (braid (braid j)) + 9 * rails (braid (braid (braid j)))))

theorem orbit_count : countValues 16 orbitRead = 13 := by decide

theorem orbit_descends : Descends 16 orbitRead braid := by
  have h : ∀ j, j < 16 → ∀ j', j' < 16 → orbitRead j = orbitRead j' →
      orbitRead (braid j) = orbitRead (braid j') := by decide
  exact fun j j' hj hj' => h j hj j' hj'

theorem orbit_refines : ∀ j j', j < 16 → j' < 16 → orbitRead j = orbitRead j' → rails j = rails j' := by
  have h : ∀ j, j < 16 → ∀ j', j' < 16 → orbitRead j = orbitRead j' → rails j = rails j' := by decide
  exact fun j j' hj hj' => h j hj j' hj'

/-- **The thirteen-class reading is the coarsest closed one**: every consolidation finer than the
rail counts that the braiding descends to is finer than it. -/
theorem coarsest_closed (q' : Nat → Nat)
    (href : ∀ j j', j < 16 → j' < 16 → q' j = q' j' → rails j = rails j')
    (hD : Descends 16 q' braid) :
    ∀ j j', j < 16 → j' < 16 → q' j = q' j' → orbitRead j = orbitRead j' := by
  intro j j' hj hj' h
  have h0 := closed_refines_orbit 16 rails q' braid braid_lt href hD 0 j j' hj hj' h
  have h1 := closed_refines_orbit 16 rails q' braid braid_lt href hD 1 j j' hj hj' h
  have h2 := closed_refines_orbit 16 rails q' braid braid_lt href hD 2 j j' hj hj' h
  have h3 := closed_refines_orbit 16 rails q' braid braid_lt href hD 3 j j' hj hj' h
  simp only [steps] at h0 h1 h2 h3
  unfold orbitRead
  rw [h0, h1, h2, h3]

/-! ## 3. A holonomy kept by the present state -/

/-- The edges at vertex `v`: vertex `0` meets edges `0, 2`; vertex `1` edges `0, 1`; vertex `2`
edges `1, 2`. -/
def edgesAt (v : Nat) : Nat := if v = 0 then 5 else if v = 1 then 3 else 6

/-- The gauge move at vertex `v`. -/
def gauge (v j : Nat) : Nat := j ^^^ edgesAt v

/-- The holonomy: the parity of the flipped edges round the triangle. -/
def holonomy (j : Nat) : Nat := (j % 2 + j / 2 % 2 + j / 4 % 2) % 2

theorem gauge_lt : ∀ v, v < 3 → ∀ j, j < 8 → gauge v j < 8 := by decide

/-- **Every gauge move keeps the holonomy.** -/
theorem gauge_keeps : ∀ v, v < 3 → ∀ j, j < 8 → holonomy (gauge v j) = holonomy j := by decide

/-- **Two labellings are joined by at most one gauge move exactly when their holonomies agree.** -/
theorem gauge_orbits : ∀ j j', j < 8 → j' < 8 →
    (holonomy j = holonomy j' ↔ (j = j' ∨ ∃ v, v < 3 ∧ j' = gauge v j)) := by
  have h : ∀ j, j < 8 → ∀ j', j' < 8 →
      (holonomy j = holonomy j' ↔ (j = j' ∨ ∃ v, v < 3 ∧ j' = gauge v j)) := by decide
  exact fun j j' hj hj' => h j hj j' hj'

/-- The walk: a gauge move at a uniformly chosen vertex. -/
def walk : ChanceTable := fun i j =>
  if j < 8 then ((if i = gauge 0 j then 1 else 0) + (if i = gauge 1 j then 1 else 0) +
    (if i = gauge 2 j then 1 else 0)) / 3 else 0

private theorem sumTo_add3 (n : Nat) (f g h : Nat → Rat) :
    sumTo n (fun i => (f i + g i + h i) / 3) = (sumTo n f + sumTo n g + sumTo n h) / 3 := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo, ih]; grind

/-- The walk's mass into a holonomy class is that of each move, averaged. -/
theorem walk_blockMass (b j : Nat) (hj : j < 8) :
    blockMass 8 holonomy walk b j = if holonomy j = b then 1 else 0 := by
  have hv : ∀ v, v < 3 → blockMass 8 holonomy (detT 8 (gauge v)) b j =
      if holonomy j = b then 1 else 0 := by
    intro v hv
    rw [blockMass_det 8 holonomy (gauge v) (gauge_lt v hv) b j hj, gauge_keeps v hv j hj]
  have e : blockMass 8 holonomy walk b j =
      (blockMass 8 holonomy (detT 8 (gauge 0)) b j + blockMass 8 holonomy (detT 8 (gauge 1)) b j +
        blockMass 8 holonomy (detT 8 (gauge 2)) b j) / 3 := by
    unfold blockMass
    rw [← sumTo_add3]
    apply sumTo_congr
    intro i _
    simp only [walk, detT, hj, true_and, ↓reduceIte]
    split <;> grind
  rw [e, hv 0 (by omega), hv 1 (by omega), hv 2 (by omega)]
  split <;> grind

/-- **The walk is lumpable for the holonomy.** -/
theorem walk_lumpable : Lumpable 8 holonomy walk := by
  intro b j j' hj hj' h
  rw [walk_blockMass b j hj, walk_blockMass b j' hj', h]

/-- **On the holonomy the walk is the identity**: from a labelling of holonomy `c` all mass stays in
class `c`, at every step. -/
theorem walk_keeps_holonomy (j : Nat) (hj : j < 8) :
    blockMass 8 holonomy walk (holonomy j) j = 1 ∧
    ∀ b, b ≠ holonomy j → blockMass 8 holonomy walk b j = 0 := by
  refine ⟨by rw [walk_blockMass _ j hj]; simp, fun b hb => ?_⟩
  rw [walk_blockMass b j hj]
  simp [Ne.symm hb]

theorem walk_stochastic : Stochastic 8 walk := by
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    simp only [walk, hj, ↓reduceIte]
    split <;> split <;> split <;> grind
  · intro j hj
    have := walk_blockMass 0 j hj
    have h1 := walk_blockMass 1 j hj
    have hsplit : sumTo 8 (fun i => walk i j) = blockMass 8 holonomy walk 0 j +
        blockMass 8 holonomy walk 1 j := by
      unfold blockMass
      rw [← sumTo_add_eq]
      apply sumTo_congr
      intro i hi
      have : holonomy i = 0 ∨ holonomy i = 1 := by unfold holonomy; omega
      rcases this with h | h <;> simp [h]
    rw [hsplit, this, h1]
    have : holonomy j = 0 ∨ holonomy j = 1 := by unfold holonomy; omega
    rcases this with h | h <;> simp [h]

end Obelisk.Readings.Dynamics.Consolidation
