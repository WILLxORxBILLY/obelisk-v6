import ObeliskV6.Bridges.SwapGappedBoundaries
import ObeliskV6.Bridges.ConeBoundaryGroup
import ObeliskV6.Bridges.MirrorConeDefect

/-!
# Boundary-group lift classification of the swap-extended boundary theory `(Gt, Ω)`

Lean core only. **Forced subgroup-lift classification under the stated `Gt` /
`ConeBoundaryGroup` join (no new choice beyond `SwapGappedBoundaries`,
`ConeBoundaryGroup`, and `MirrorConeDefect`):**
1. Joins the closed region's quaternion extension `ConeBoundaryGroup.toQ` (`Q₈ ≤ G₊ ≤ Gt`,
   mask `255`) to `SwapGappedBoundaries`, showing `Q₈` itself is `Ω/2`-unobstructed
   (`H ∩ N = ⟨−1⟩`) while `Q₈ × ⟨nappe⟩` (`65535`) is obstructed.
2. Classifies all 37 unobstructed subgroups of `Gt` by their `D₈` image class:
   31 project onto the 6 anomaly-free `D₈` classes (`SwapGappedBoundaries.six_classes`:
   `1 ↦ 5`, `3 ↦ 6`, `9 ↦ 3`, `17 ↦ 14`, `105 ↦ 2`, `153 ↦ 1`), and 6 project onto
   the two `D₈`-obstructed subgroups `K` (`15 ↦ 4`) and `D₈` (`255 ↦ 2`) by killing
   the nappe character (`H ∩ N = ⟨−1⟩`).
3. Proves the exact normal intersection `H ∩ N` (`{1}`, `⟨−1⟩`, or `⟨nappe⟩`,
   never `N` and never `⟨−nappe⟩`) forced on every mirror-containing unobstructed lift,
   and that all order-8 and order-16 mirror lifts (`105, 153, 255`) force `H ∩ N = ⟨−1⟩`.
-/

namespace ObeliskV6.Bridges.SwapConeBoundaries

open ObeliskV6.Bridges.SwapExtension
open ObeliskV6.Bridges.SwapGappedBoundaries
open ObeliskV6.Bridges.MirrorGappedBoundaries (rep)
open ObeliskV6.Bridges.ConeBoundaryGroup
open ObeliskV6.Bridges.MirrorConeDefect
open ObeliskV6.Bridges.QuaternionFourClass (ι)
open ObeliskV6.Cocycles.Z2xZ2

/-! ## 1. Direct join to `ConeBoundaryGroup` -/

/-- Mask of `Q₈ ≤ G₊ ≤ Gt` (nappe bit `0`, swap bit `0`). -/
def q8Mask : Nat := 255

theorem q8_in_freeMasks : q8Mask ∈ freeMasks := by decide

theorem q8_imgD_and_meetN : imgD q8Mask = 15 ∧ q8Mask &&& 4369 = 17 := by decide +kernel

theorem q8_nappe_obstructed : 65535 ∈ obsMasks := by decide

theorem coneGt_in_q8 (s : Bool) (g : G) : q8Mask.testBit (coneGt s g).val = true := by
  obtain ⟨g1, g2⟩ := g
  cases s <;> cases g1 <;> cases g2 <;> decide

theorem coneGt_eq_iota_toQ (s : Bool) (g : G) :
    (coneGt s g).val = (ι (toQ (s, g))).val := rfl

/-! ## 2. Projection of the 37 unobstructed subgroups onto `D₈` classes -/

def countInD8Class (c : Nat) : Nat :=
  (freeMasks.filter (fun m => rep (imgD m) == c)).length

/-- Partition of the 31 unobstructed lifts over `SwapGappedBoundaries.six_classes`. -/
theorem free_six_classes_counts :
    [1, 3, 9, 17, 105, 153].map (fun c => (c, countInD8Class c)) =
      [(1, 5), (3, 6), (9, 3), (17, 14), (105, 2), (153, 1)] := by
  decide +kernel

/-- The remaining 6 unobstructed lifts project onto `K` (`15`) and `D₈` (`255`). -/
theorem free_d8_obstructed_lifts :
    freeMasks.filter (fun m => imgD m == 15 || imgD m == 255) =
      [255, 26265, 43605, 52275, 16711935, 1721329305] ∧
    (freeMasks.filter (fun m => imgD m == 15)).length = 4 ∧
    (freeMasks.filter (fun m => imgD m == 255)).length = 2 := by
  decide +kernel

theorem free_partition_total :
    ([1, 3, 9, 17, 105, 153].map countInD8Class).foldl (· + ·) 0 +
      (freeMasks.filter (fun m => imgD m == 15 || imgD m == 255)).length = 37 := by
  decide +kernel

/-! ## 3. Forced normal intersection `H ∩ N` on mirror-containing lifts -/

/-- Whether a `Gt` subgroup mask contains an odd (mirror) element. -/
def hasMirror (m : Nat) : Bool :=
  (List.finRange 32).any fun u => m.testBit u.val && (toD u).2

theorem hasMirror_iff_ge : ∀ m ∈ masks, hasMirror m = true ↔ m ≥ 65536 := by
  decide +kernel

/-- Every mirror-containing unobstructed subgroup meets `N` in `{1}`, `⟨−1⟩`, or `⟨nappe⟩`
(never `N` and never `⟨−nappe⟩`). -/
theorem mirror_free_meetN_proper :
    ∀ m ∈ freeMasks, hasMirror m = true →
      m &&& 4369 = 1 ∨ m &&& 4369 = 17 ∨ m &&& 4369 = 257 := by
  decide +kernel

/-- Exact breakdown of `H ∩ N` across the 19 mirror-containing unobstructed subgroups. -/
theorem mirror_free_meetN_counts :
    (freeMasks.filter (fun m => hasMirror m && (m &&& 4369 == 1))).length = 8 ∧
    (freeMasks.filter (fun m => hasMirror m && (m &&& 4369 == 17))).length = 7 ∧
    (freeMasks.filter (fun m => hasMirror m && (m &&& 4369 == 257))).length = 4 ∧
    (freeMasks.filter (fun m => hasMirror m && (m &&& 4369 == 4097))).length = 0 ∧
    (freeMasks.filter (fun m => hasMirror m && (m &&& 4369 == 4369))).length = 0 := by
  decide +kernel

/-- Every mirror-containing unobstructed lift of `C₄` (`105`), `⟨XZ, m⟩` (`153`), or `D₈` (`255`)
forces `H ∩ N = ⟨−1⟩` (`17`). -/
theorem mirror_higher_order_forces_minus_one :
    ∀ m ∈ freeMasks, hasMirror m = true →
      (rep (imgD m) = 105 ∨ rep (imgD m) = 153 ∨ imgD m = 255) →
      m &&& 4369 = 17 := by
  decide +kernel

/-- Every mirror-containing subgroup with `H ∩ N = ⟨−nappe⟩` (`4097`) is obstructed. -/
theorem mirror_minus_nappe_obstructed :
    ∀ m ∈ masks, hasMirror m = true → m &&& 4369 = 4097 → m ∈ obsMasks := by
  decide +kernel

/-- Concrete ground witness that mirror-containing unobstructed lifts exist (`8 + 7 + 4 = 19`). -/
theorem swap_cone_boundaries_witness :
    (freeMasks.filter (fun m => hasMirror m && (m &&& 4369 == 1))).length = 8 ∧
    (freeMasks.filter (fun m => hasMirror m && (m &&& 4369 == 17))).length = 7 ∧
    (freeMasks.filter (fun m => hasMirror m && (m &&& 4369 == 257))).length = 4 := by
  have h := mirror_free_meetN_counts
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end ObeliskV6.Bridges.SwapConeBoundaries
