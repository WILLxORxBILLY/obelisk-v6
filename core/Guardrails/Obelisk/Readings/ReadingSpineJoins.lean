import Obelisk.Readings.ReadingSpineJoins

/-! # Guard entries for `Obelisk.Readings.ReadingSpineJoins`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.ReadingSpineJoins — `core/Obelisk/Readings/ReadingSpineJoins.lean` -/

/--
info: 'Obelisk.ReadingSpineJoins.chart_sqDist_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ReadingSpineJoins.chart_sqDist_join

/--
info: Obelisk.ReadingSpineJoins.chart_sqDist_join {Θ : Type} (p : Obelisk.Pt Rat Θ) :
  Obelisk.ArchimedesChart.chartSq (1 - p.h) p.r + 2 * (1 - p.h) ^ 2 = Obelisk.sqDistApex p
-/
#guard_msgs in
#check Obelisk.ReadingSpineJoins.chart_sqDist_join

/--
info: 'Obelisk.ReadingSpineJoins.chart_boundary_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ReadingSpineJoins.chart_boundary_zero_iff

/--
info: Obelisk.ReadingSpineJoins.chart_boundary_zero_iff (x y : Rat) : Obelisk.ArchimedesChart.chartSq x y = 0 ↔ y ^ 2 = x ^ 2
-/
#guard_msgs in
#check Obelisk.ReadingSpineJoins.chart_boundary_zero_iff

/--
info: 'Obelisk.ReadingSpineJoins.equal_half_foldQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ReadingSpineJoins.equal_half_foldQ_eq

/--
info: Obelisk.ReadingSpineJoins.equal_half_foldQ_eq {n : Nat} (i : Fin (n + 1)) :
  Obelisk.EqualHalfGrid.q (↑i : Nat) = Obelisk.foldQ i
-/
#guard_msgs in
#check Obelisk.ReadingSpineJoins.equal_half_foldQ_eq

/--
info: 'Obelisk.ReadingSpineJoins.pair_fold_diagonal_temp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ReadingSpineJoins.pair_fold_diagonal_temp

/--
info: Obelisk.ReadingSpineJoins.pair_fold_diagonal_temp (m : Nat → Nat → Rat) (i : Nat) :
  Obelisk.PairFold.temp (Obelisk.PairFold.fold m) i i = 2 * m i i
-/
#guard_msgs in
#check Obelisk.ReadingSpineJoins.pair_fold_diagonal_temp

/--
info: 'Obelisk.ReadingSpineJoins.mirror_shear_and_strip_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ReadingSpineJoins.mirror_shear_and_strip_switch

/--
info: Obelisk.ReadingSpineJoins.mirror_shear_and_strip_switch (ρ l m r : Rat) (k : Int) (c : Rat × Rat × Rat × Rat) :
  Obelisk.MirrorCoupling.tau ρ (Obelisk.MirrorCoupling.tau ρ c) = c ∧
    (l + m) ^ 2 + (m + r) ^ 2 - (l + m + r) ^ 2 - m ^ 2 = -2 * l * r ∧ 4 * (k * k) ≠ 1
-/
#guard_msgs in
#check Obelisk.ReadingSpineJoins.mirror_shear_and_strip_switch

/--
info: 'Obelisk.ReadingSpineJoins.pairing_ratio_and_overlap_join' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.ReadingSpineJoins.pairing_ratio_and_overlap_join

/--
info: Obelisk.ReadingSpineJoins.pairing_ratio_and_overlap_join :
  ObeliskPairing.NoGate.NoGate.rho2.p = ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2.p ∧
    ObeliskPairing.NoGate.NoGate.rho2.q = ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2.q ∧
      ¬ObeliskPairing.PairingCounterexamples.PairingCounterexamples.touches
            ObeliskPairing.PairingCounterexamples.PairingCounterexamples.rho2 2 5 ∧
        2 * (ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.B4).fst =
            (ObeliskPairing.NoLink.NoLink.ovl 4 ObeliskPairing.NoLink.NoLink.A4 ObeliskPairing.NoLink.NoLink.A4).fst ∧
          4 * ObeliskPairing.NoLink.NoLink.ovlS ObeliskPairing.NoLink.NoLink.LA ObeliskPairing.NoLink.NoLink.LB =
            ObeliskPairing.NoLink.NoLink.ovlS ObeliskPairing.NoLink.NoLink.LA ObeliskPairing.NoLink.NoLink.LA
-/
#guard_msgs in
#check Obelisk.ReadingSpineJoins.pairing_ratio_and_overlap_join

/--
info: 'Obelisk.ReadingSpineJoins.locked_orth_and_chain_no_double_up' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ReadingSpineJoins.locked_orth_and_chain_no_double_up

/--
info: Obelisk.ReadingSpineJoins.locked_orth_and_chain_no_double_up {C S : Type} [DecidableEq C] (cs : List C) (ss : List S)
  (ψ : C → S → Int) {σ σ' : C} (hne : σ ≠ σ') {L : Nat} {c : Fin L → Fin L} (hc : ObeliskPairing.Chain.Chain.Legal c)
  {j : Nat} (hj : j + 1 < L) (h1 : ObeliskPairing.Chain.Chain.cv c j = j + 1)
  (h2 : ObeliskPairing.Chain.Chain.cv c (j + 1) = j + 2) :
  ObeliskPairing.Locked.Locked.ip cs ss (ObeliskPairing.Locked.Locked.lk ψ σ) (ObeliskPairing.Locked.Locked.lk ψ σ') =
      0 ∧
    False
-/
#guard_msgs in
#check Obelisk.ReadingSpineJoins.locked_orth_and_chain_no_double_up
