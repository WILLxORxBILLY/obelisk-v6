import Obelisk.BandInversion
import Obelisk.Plaquette

/-!
# One cell, one conditional mutual information: the seam cells on the boundary's own pairs

Lean core only. Finite sums of rationals. **Reading:** a table `s a b` of numbers on the pairs
`a ≤ b` is read as the entropy of a block of ordered variables, `s a b = H(U_a, …, U_{b−1})`
(half-open, `s k k = 0`). That reading adds a law (a joint distribution of the `U_k`), which the
invariants do not give; every theorem below holds for any table `s`, and the reading says what
the numbers mean when `s` is a block-entropy table. The Shannon side, where `s` is computed from a
law, is in `ObeliskV6/Analysis/Information/`.

Under the reading, the interval cell of `Obelisk.BandInversion`,
`intervalCell s i j = s i j + s (i+1) (j+1) − s (i+1) j − s i (j+1)`,
is `H(U_i..U_{j−1}) + H(U_{i+1}..U_j) − H(U_{i+1}..U_{j−1}) − H(U_i..U_j)
= I(U_i ; U_j | U_{i+1}, …, U_{j−1})`: one conditional mutual information per pair `i < j`.

Proved (for every table `s`):
* `cell_eq_square`: the interval cell is the plaquette value `squareSum` of
  `Obelisk.EndpointKernel` / `Obelisk.Plaquette`. One operation, under two names: the mixed second
  difference, which `EndpointKernel.prefix_inversion` shows is the Möbius inversion of prefix sums
  on the poset of pairs.
* `no_cells_iff_endpoint_sum`: every cell of `n` levels is zero exactly when
  `s a b = F a + G b` (from `Plaquette.flat_iff_endpoint_sum`), i.e. exactly when the table is fixed
  by its two endpoint profiles (`Plaquette.flat_iff_determined`). Under the reading: the endpoint
  totals see all of the block entropies exactly when no pair carries conditional information; what
  the totals miss is the cells.
* `column_far`: the cells `(i, k)` with `i < L` add up to
  `s L (k+1) − s L k − s 0 (k+1) + s 0 k`, which under the reading is
  `I(U_0..U_{L−1} ; U_k | U_L..U_{k−1})`: the information that the far past carries about `U_k`
  beyond the last `k − L` variables.
* `cut_identity`: the cells of span greater than `m` (pairs `(i, m + j)` with `i < j < N`) add up
  to `Σ_{j<N} (s j (m+j+1) − s j (m+j)) + s 0 m − s 0 (m+N)`. Under the reading the right side is
  `H(q_m) − H(p) = D(p ‖ q_m)`, where `q_m` is the order-`m` Markov law built from the `(m+1)`-
  windows of `p`: cutting the context at span `m` costs exactly the discarded cells.
* `far_cells_zero_iff`: every cell of span greater than `m` is zero exactly when every
  `column_far` combination with `L + m ≤ k` is zero; under the reading, exactly when the law is
  Markov of order `m`.

The telescoping (`interval_column`, `interval_window_telescopes`, `four_window_blocks`) is already in
`Obelisk.BandInversion`; its four-window identity, read with block entropies, says that the
conditional mutual information of three successive blocks `I(A ; C | B)` is the sum of the cells
from `A` to `C`.

Sources: obelisk-v3 `theory/acquisition/shannon-seams-and-maxent-hierarchy.md` §§1–6 and the
archive `ObeliskV6/Analysis/V3/ShannonCells.lean` (same identities, closed-interval convention, over
ℝ); obelisk-v2 `2031/shannon-seams.md` (exact checks on 40 laws). Positivity of every cell is strong
subadditivity (Lieb–Ruskai; classically, Gibbs's inequality); it is a theorem of the Shannon module,
not of this one.
-/
namespace Obelisk.Readings.Information.SeamCells

open Obelisk Obelisk.EndpointKernel Obelisk.Plaquette

/-- The interval cell is the plaquette value. -/
theorem cell_eq_square (s : Grid) (i j : Nat) : intervalCell s i j = squareSum s i j := by
  unfold intervalCell squareSum; grind

/-- Every cell of `n` levels is zero exactly when the table is a sum of endpoint functions. -/
theorem no_cells_iff_endpoint_sum (n : Nat) (s : Grid) :
    (∀ a b, a + 1 ≤ b → b + 1 < n → intervalCell s a b = 0) ↔
      ∃ F G : Nat → Rat, ∀ a b, a ≤ b → b < n → s a b = F a + G b := by
  rw [← flat_iff_endpoint_sum]
  unfold Flat
  constructor
  · intro h a b h1 h2; rw [← cell_eq_square]; exact h a b h1 h2
  · intro h a b h1 h2; rw [cell_eq_square]; exact h a b h1 h2

/-- The cells `(i, k)` with `i < L`: the far past against `U_k`, given the near past. -/
theorem column_far (s : Grid) (L k : Nat) :
    sumTo L (fun i => intervalCell s i k) = s L (k+1) - s L k - s 0 (k+1) + s 0 k := by
  induction L with
  | zero => simp only [sumTo]; grind
  | succ L ih => rw [sumTo, ih]; unfold intervalCell; grind

/-- **The cut identity.** The cells of span greater than `m` add up to the price of the cut. -/
theorem cut_identity (s : Grid) (m N : Nat) :
    sumTo N (fun j => sumTo j (fun i => intervalCell s i (m + j))) =
      sumTo N (fun j => s j (m + j + 1) - s j (m + j)) + s 0 m - s 0 (m + N) := by
  induction N with
  | zero => simp only [sumTo, Nat.add_zero]; grind
  | succ N ih =>
    simp only [sumTo]
    rw [ih, column_far s N (m + N)]
    simp only [Nat.add_succ]; grind

/-- One cell is the difference of two neighbouring far-past combinations. -/
theorem cell_from_far (s : Grid) (i k : Nat) :
    intervalCell s i k =
      (s (i+1) (k+1) - s (i+1) k - s 0 (k+1) + s 0 k) - (s i (k+1) - s i k - s 0 (k+1) + s 0 k) := by
  unfold intervalCell; grind

/-- Every cell of span greater than `m` is zero exactly when every far-past combination with
`L + m ≤ k` is zero (under the reading: the law is Markov of order `m`). -/
theorem far_cells_zero_iff (s : Grid) (m : Nat) :
    (∀ i k, i + m < k → intervalCell s i k = 0) ↔
      (∀ L k, L + m ≤ k → s L (k+1) - s L k - s 0 (k+1) + s 0 k = 0) := by
  constructor
  · intro h L k hLk
    rw [← column_far]
    have : ∀ i, i < L → intervalCell s i k = 0 := fun i hi => h i k (by omega)
    clear h hLk
    induction L with
    | zero => rfl
    | succ L ih =>
      simp only [sumTo]
      rw [ih (fun i hi => this i (by omega)), this L (by omega)]; grind
  · intro h i k hik
    rw [cell_from_far, h (i+1) k (by omega), h i k (by omega)]; grind

end Obelisk.Readings.Information.SeamCells
