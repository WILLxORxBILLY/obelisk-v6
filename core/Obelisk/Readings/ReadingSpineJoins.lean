import Obelisk.Readings.SmoothFold
import Obelisk.Readings.ArchimedesChart
import Obelisk.Readings.BandIdentity
import Obelisk.Readings.EqualHalfGrid
import Obelisk.Readings.MirrorCoupling
import Obelisk.Readings.PairFold
import Obelisk.Readings.Pairing.Chain
import Obelisk.Readings.Pairing.Locked
import Obelisk.Readings.Pairing.NoGate
import Obelisk.Readings.Pairing.NoLink
import Obelisk.Readings.Pairing.PairingCounterexamples

/-!
# Reading joins across charts, folded walks, and endpoint pairing obstructions

**Reading:** inherits the declared structures of the imported readings (squared distance to `A`
from `SmoothFold`, the cylindrical half-ball chart of `ArchimedesChart`, the three-strip scalar
power readout of `BandIdentity`, the odd-reciprocal heat weights of `EqualHalfGrid` and
`FoldKernel`, the radial-angular Cauchy shear of `MirrorCoupling`, the symmetric two-walker
quotient of `PairFold`, and the touching-ratio / endpoint-state structures of `Pairing.*`) without
adding any further structure.

This module records exact algebraic joins linking those readings to the main invariants spine:
1. `chart_sqDist_join` and `chart_boundary_zero_iff`: `ArchimedesChart.chartSq (1 - p.h) p.r`
   combines with `2 * (1 - p.h)^2` to recover `sqDistApex p`, and vanishes at unit slope (`m = 1`
   in `euclidean_round_iff`).
2. `equal_half_foldQ_eq` and `pair_fold_diagonal_temp`: the reciprocal odd weights of
   `EqualHalfGrid.q` coincide with `FoldKernel.foldQ`, and `PairFold` doubles diagonal mass under
   `temp` while intertwining independent walkers (`PairFold.fold_intertwines`).
3. `mirror_shear_and_strip_switch`: the involutive Cauchy map `MirrorCoupling.tau` and the
   non-vanishing integer angular factor `4 m² ≠ 1` pair with `BandIdentity.strip_power_switch`.
4. `pairing_ratio_and_overlap_join`: the `ρ = 2` touching window of `NoGate` and
   `PairingCounterexamples` (`not_touch_2_5`), the register orthogonality of `Locked.lk_orth`
   versus `NoGate.no_hermitian_gate`, the Majorana-to-singlet overlap ratio (`1/2` vs `1/4`) of
   `NoLink`, and the nearest-neighbour chain bijection obstruction `Chain.left_chain`.
-/

namespace Obelisk.ReadingSpineJoins

/-- The cylindrical squared radius of `ArchimedesChart` at depth `1 - p.h` and radius `p.r`
satisfies `chartSq (1 - p.h) p.r + 2 * (1 - p.h)^2 = sqDistApex p`. -/
theorem chart_sqDist_join {Θ : Type} (p : Pt Rat Θ) :
    Obelisk.ArchimedesChart.chartSq (1 - p.h) p.r + 2 * (1 - p.h) ^ 2 = sqDistApex p := by
  unfold Obelisk.ArchimedesChart.chartSq sqDistApex
  grind

/-- At unit slope (`euclidean_round_iff`), `chartSq` vanishes precisely when `r² = (1 - h)²`. -/
theorem chart_boundary_zero_iff (x y : Rat) :
    Obelisk.ArchimedesChart.chartSq x y = 0 ↔ y ^ 2 = x ^ 2 := by
  unfold Obelisk.ArchimedesChart.chartSq
  grind

/-- The odd-reciprocal profile `EqualHalfGrid.q` agrees on every grid node with `FoldKernel.foldQ`. -/
theorem equal_half_foldQ_eq {n : Nat} (i : Fin (n + 1)) :
    Obelisk.EqualHalfGrid.q i.val = Obelisk.foldQ i := rfl

/-- On the diagonal `i = j`, folding an ordered-pair table and taking `PairFold.temp` recovers
twice the diagonal mass `2 * m i i`, matching the factor `2` in `SmoothFold.squaredFoldDifference`. -/
theorem pair_fold_diagonal_temp (m : Nat → Nat → Rat) (i : Nat) :
    Obelisk.PairFold.temp (Obelisk.PairFold.fold m) i i = 2 * m i i := by
  simp [Obelisk.PairFold.temp, Obelisk.PairFold.fold]

/-- The Cauchy reflection `MirrorCoupling.tau` is involutive while `BandIdentity.strip_power_switch`
extracts `-2 * l * r` and integer angular modes never hit the `1/4` defect (`4 * (k * k) ≠ 1`). -/
theorem mirror_shear_and_strip_switch (ρ l m r : Rat) (k : Int)
    (c : Rat × Rat × Rat × Rat) :
    Obelisk.MirrorCoupling.tau ρ (Obelisk.MirrorCoupling.tau ρ c) = c ∧
      (l + m) ^ 2 + (m + r) ^ 2 - (l + m + r) ^ 2 - m ^ 2 = -2 * l * r ∧
      4 * (k * k) ≠ 1 :=
  ⟨Obelisk.MirrorCoupling.tau_involutive ρ c,
   Obelisk.strip_power_switch l m r,
   Obelisk.MirrorCoupling.angular_factor_ne_zero k⟩

/-- The `ρ = 2` touching ratios of `NoGate` and `PairingCounterexamples` agree `(2, 1)`, depth `2`
does not touch depth `5`, and Majorana four-endpoint density overlaps (`1/2`) are twice singlet
four-endpoint density overlaps (`1/4`) on the same three pairings `A, B, C`. -/
theorem pairing_ratio_and_overlap_join :
    ObeliskPairing.NoGate.NoGate.rho2.p =
        ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2.p ∧
      ObeliskPairing.NoGate.NoGate.rho2.q =
        ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2.q ∧
      ¬ ObeliskPairing.PairingCounterexamples.PairingCounterexamples.touches
          ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2 2 5 ∧
      2 * (ObeliskPairing.NoLink.NoLink.ovl 4
            ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.B4).1 =
        (ObeliskPairing.NoLink.NoLink.ovl 4
            ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.A4).1 ∧
      4 * ObeliskPairing.NoLink.NoLink.ovlS
            ObeliskPairing.NoLink.NoLink.LA ObeliskPairing.NoLink.NoLink.LB =
        ObeliskPairing.NoLink.NoLink.ovlS
            ObeliskPairing.NoLink.NoLink.LA ObeliskPairing.NoLink.NoLink.LA := by
  refine ⟨rfl, rfl,
    ObeliskPairing.PairingCounterexamples.PairingCounterexamples.not_touch_2_5,
    ObeliskPairing.NoLink.NoLink.maj_density_half.2.2.2.1, ?_⟩
  rw [ObeliskPairing.NoLink.NoLink.singlet_density_quarter.2.2.2.1,
      ObeliskPairing.NoLink.NoLink.singlet_density_quarter.1]

/-- Orthogonal register locking (`Locked.lk_orth`) zeroes off-diagonal inner products, whereas
`Chain.nlegal_of_legal` rules out two consecutive upward shifts (`Chain.left_chain`). -/
theorem locked_orth_and_chain_no_double_up
    {C S : Type} [DecidableEq C] (cs : List C) (ss : List S) (ψ : C → S → Int)
    {σ σ' : C} (hne : σ ≠ σ') {L : Nat} {c : Fin L → Fin L}
    (hc : ObeliskPairing.Chain.Chain.Legal c) {j : Nat} (hj : j + 1 < L)
    (h1 : ObeliskPairing.Chain.Chain.cv c j = j + 1)
    (h2 : ObeliskPairing.Chain.Chain.cv c (j + 1) = j + 2) :
    ObeliskPairing.Locked.Locked.ip cs ss
      (ObeliskPairing.Locked.Locked.lk ψ σ)
      (ObeliskPairing.Locked.Locked.lk ψ σ') = 0 ∧ False :=
  ⟨ObeliskPairing.Locked.Locked.lk_orth cs ss ψ hne,
   ObeliskPairing.Chain.Chain.left_chain
     (ObeliskPairing.Chain.Chain.nlegal_of_legal hc) j hj h1 h2⟩

end Obelisk.ReadingSpineJoins
