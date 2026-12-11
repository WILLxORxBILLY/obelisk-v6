import Obelisk.Pairs

/-!
# Reading: pairing information with no label — the setpoint counterexample

Lean core only. **This file adds one thing the invariants do not give:** finite multi-cell
preparations as lists of cells together with their multiset of radial and vertical setpoint records
(using only order and equality of depths; no fusion table, dual or label).

**What this file proves.** Take four depths `0 < a < b < c < d ≤ 1` on one meridian. The two
preparations `P = {(a, c), (b, d)}` and `Q = {(a, d), (b, c)}` are both admissible
(`setpoint_pairing_without_labels`). They have the same radial endpoints `[a, b]` and the same
vertical endpoints `{c, d}`, and they differ: `a` is paired with `c` in `P` and not in `Q`. No
label occurs. So the invariants carry pairing information that the endpoint record does not fix,
with no non-invertible label anywhere.

The choice needs both radial depths to lie no deeper than both vertical depths
(`Obelisk.crossed_cells_iff`). When the order interleaves, `a < c < b < d`, the cell `(b, c)` is
not admissible (`interleaved_cell_not_admissible`), and only one of the two pairings exists.

**What it bears on.** `Obelisk.Sandwich.pairingDim_eq_one_iff` (`Readings/NonInvertibility.lean`)
says that, inside a fusion-rule model, the pairing space of endpoints `a, ā, a, ā` is larger than
one exactly when `a` is not invertible. This file does not contradict that theorem: it has no
fusion table. Here `P` and `Q` are two different classical configurations of cells, told apart by
depth. In a fusion-rule model two pairings are two vectors of one pairing space, and for an
invertible label they are the same vector up to a phase. So the file refutes the reading
"pairing information and non-invertible label are the same condition" only when Obelisk's
pairings are read as configurations of cells, as `Obelisk/Primitives.lean` defines them. If the pairings
are read as vectors of a fusion space, this file says nothing about them. Which reading holds is
not settled here.

**Earlier instance.** v6 already had a concrete case with a reading that tells the two apart:
`Obelisk.fourBin_paired_pooled_witness` (`Readings/Counterexamples.lean`, carried from obelisk-v5
main). It works on the flat slice (`FlatMeridianPt`: the same setpoint pairs drawn in a plane)
and swaps the vertical partners of `(1/8, 5/8)` and `(3/8, 7/8)`; every pooled mean is equal,
and the joint test `x·y` gives `13/64` against `11/64`. This file adds the statement on the cells
of the locked file (`IsCell`), the general depths `0 < a < b < c < d ≤ 1`, and the
interleaved case.

**Source.** A hand argument in a Codex session of 5 December 2026 (an audit of the 5 December
sandwich write-up). Its combinatorial core is also in `Obelisk/Pairs.lean` (`isCell_ofPair_iff`,
`crossed_cells_iff`, `swapped_pairs_same_totals`, `table_same_totals`, `table_coincident_mass`).
-/
namespace Obelisk.SetpointPairing

open Obelisk Lean.Grind

/-- A preparation on one meridian: its cells, each given as (radial depth, vertical depth). -/
abbrev Prep (α : Type) := List (α × α)

/-- The radial endpoints of a preparation, in order. -/
def radialRecord {α : Type} (P : Prep α) : List α := P.map Prod.fst

/-- The vertical endpoints of a preparation, in order. -/
def verticalRecord {α : Type} (P : Prep α) : List α := P.map Prod.snd

/-- `P = {(a, c), (b, d)}`. -/
def prepP {α : Type} (a b c d : α) : Prep α := [(a, c), (b, d)]

/-- `Q = {(a, d), (b, c)}`: the vertical partners exchanged. -/
def prepQ {α : Type} (a b c d : α) : Prep α := [(a, d), (b, c)]

section Order
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- **The setpoint counterexample.** For `0 < a < b < c < d ≤ 1`, both preparations are
admissible, their radial records are equal, their vertical records are equal up to order, and
they are different preparations (no reordering of one gives the other). -/
theorem setpoint_pairing_without_labels (a b c d : α) (θ : Θ)
    (h0 : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 1) :
    (∀ e ∈ prepP a b c d, IsCell (ofPair e.1 e.2 θ)) ∧
    (∀ e ∈ prepQ a b c d, IsCell (ofPair e.1 e.2 θ)) ∧
    radialRecord (prepP a b c d) = radialRecord (prepQ a b c d) ∧
    (verticalRecord (prepP a b c d)).Perm (verticalRecord (prepQ a b c d)) ∧
    (a, c) ∈ prepP a b c d ∧ (a, c) ∉ prepQ a b c d ∧
    ¬ (prepP a b c d).Perm (prepQ a b c d) := by
  have hne_cd : c ≠ d := fun h => by subst h; exact (Std.lt_irrefl : ¬ c < c) hcd
  have hne_ab : a ≠ b := fun h => by subst h; exact (Std.lt_irrefl : ¬ a < a) hab
  have hnotQ : (a, c) ∉ prepQ a b c d := by
    simp only [prepQ, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, _root_.not_or]
    exact ⟨fun h => hne_cd h.2, fun h => hne_ab h.1⟩
  have hP : (a, c) ∈ prepP a b c d := by simp [prepP]
  refine ⟨?_, ?_, ?_, ?_, hP, hnotQ, fun hperm => hnotQ (hperm.mem_iff.mp hP)⟩
  · intro e he
    simp only [prepP, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rw [isCell_ofPair_iff] <;> refine ⟨?_, ?_, ?_⟩ <;> grind
  · intro e he
    simp only [prepQ, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rw [isCell_ofPair_iff] <;> refine ⟨?_, ?_, ?_⟩ <;> grind
  · rfl
  · exact List.Perm.swap d c []

/-- When the order interleaves, `a < c < b < d`, the cell `(b, c)` is not admissible, so the
exchange that gives `Q` is not available. -/
theorem interleaved_cell_not_admissible (b c : α) (θ : Θ) (hcb : c < b) :
    ¬ IsCell (ofPair b c θ) := by
  rw [isCell_ofPair_iff]
  intro h
  grind

end Order

end Obelisk.SetpointPairing
