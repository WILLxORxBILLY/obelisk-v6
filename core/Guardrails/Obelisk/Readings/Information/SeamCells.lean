import Obelisk.Readings.Information.SeamCells

/-! # Guard entries for `Obelisk.Readings.Information.SeamCells`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Information.SeamCells — `Obelisk/Readings/Information/SeamCells.lean` -/

/--
info: 'Obelisk.Readings.Information.SeamCells.cell_eq_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Information.SeamCells.cell_eq_square

/--
info: Obelisk.Readings.Information.SeamCells.cell_eq_square (s : Obelisk.EndpointKernel.Grid) (i j : Nat) :
  Obelisk.intervalCell s i j = Obelisk.EndpointKernel.squareSum s i j
-/
#guard_msgs in
#check Obelisk.Readings.Information.SeamCells.cell_eq_square

/--
info: 'Obelisk.Readings.Information.SeamCells.no_cells_iff_endpoint_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Information.SeamCells.no_cells_iff_endpoint_sum

/--
info: Obelisk.Readings.Information.SeamCells.no_cells_iff_endpoint_sum (n : Nat) (s : Obelisk.EndpointKernel.Grid) :
  (∀ (a b : Nat), a + 1 ≤ b → b + 1 < n → Obelisk.intervalCell s a b = 0) ↔
    ∃ (F : Nat → Rat), ∃ (G : Nat → Rat), ∀ (a b : Nat), a ≤ b → b < n → s a b = F a + G b
-/
#guard_msgs in
#check Obelisk.Readings.Information.SeamCells.no_cells_iff_endpoint_sum

/--
info: 'Obelisk.Readings.Information.SeamCells.column_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Information.SeamCells.column_far

/--
info: Obelisk.Readings.Information.SeamCells.column_far (s : Obelisk.EndpointKernel.Grid) (L k : Nat) :
  (Obelisk.sumTo L fun (i : Nat) => Obelisk.intervalCell s i k) = s L (k + 1) - s L k - s 0 (k + 1) + s 0 k
-/
#guard_msgs in
#check Obelisk.Readings.Information.SeamCells.column_far

/--
info: 'Obelisk.Readings.Information.SeamCells.cut_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Information.SeamCells.cut_identity

/--
info: Obelisk.Readings.Information.SeamCells.cut_identity (s : Obelisk.EndpointKernel.Grid) (m N : Nat) :
  (Obelisk.sumTo N fun (j : Nat) => Obelisk.sumTo j fun (i : Nat) => Obelisk.intervalCell s i (m + j)) =
    (Obelisk.sumTo N fun (j : Nat) => s j (m + j + 1) - s j (m + j)) + s 0 m - s 0 (m + N)
-/
#guard_msgs in
#check Obelisk.Readings.Information.SeamCells.cut_identity

/--
info: 'Obelisk.Readings.Information.SeamCells.cell_from_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Information.SeamCells.cell_from_far

/--
info: Obelisk.Readings.Information.SeamCells.cell_from_far (s : Obelisk.EndpointKernel.Grid) (i k : Nat) :
  Obelisk.intervalCell s i k =
    s (i + 1) (k + 1) - s (i + 1) k - s 0 (k + 1) + s 0 k - (s i (k + 1) - s i k - s 0 (k + 1) + s 0 k)
-/
#guard_msgs in
#check Obelisk.Readings.Information.SeamCells.cell_from_far

/--
info: 'Obelisk.Readings.Information.SeamCells.far_cells_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Information.SeamCells.far_cells_zero_iff

/--
info: Obelisk.Readings.Information.SeamCells.far_cells_zero_iff (s : Obelisk.EndpointKernel.Grid) (m : Nat) :
  (∀ (i k : Nat), i + m < k → Obelisk.intervalCell s i k = 0) ↔
    ∀ (L k : Nat), L + m ≤ k → s L (k + 1) - s L k - s 0 (k + 1) + s 0 k = 0
-/
#guard_msgs in
#check Obelisk.Readings.Information.SeamCells.far_cells_zero_iff
