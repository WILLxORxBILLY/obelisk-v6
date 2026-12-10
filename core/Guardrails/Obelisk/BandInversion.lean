import Obelisk.BandInversion

/-! # Guard entries for `Obelisk.BandInversion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The weight on one pair from weights on bands — `Obelisk/BandInversion.lean` -/

/--
info: def Obelisk.containedMass : Obelisk.Table → Nat → Nat → Rat :=
fun (s : Obelisk.Table) (a b : Nat) =>
  List.foldr
    (fun (x : Nat × Nat × Rat) (z : Rat) =>
      match x with
      | (i, j, w) => (if a ≤ i ∧ i ≤ j ∧ j < b then w else 0) + z)
    0 s
-/
#guard_msgs in
#print Obelisk.containedMass

/--
info: def Obelisk.massAt : Obelisk.Table → Nat → Nat → Rat :=
fun (s : Obelisk.Table) (i j : Nat) =>
  List.foldr
    (fun (x : Nat × Nat × Rat) (z : Rat) =>
      match x with
      | (x, y, w) => (if x = i ∧ y = j then w else 0) + z)
    0 s
-/
#guard_msgs in
#print Obelisk.massAt

/--
info: 'Obelisk.all_bands_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.all_bands_recover

/--
info: Obelisk.all_bands_recover (s : Obelisk.Table) (i j : Nat) (ordered : i ≤ j) :
  Obelisk.containedMass s i (j + 1) - Obelisk.containedMass s (i + 1) (j + 1) - Obelisk.containedMass s i j +
      Obelisk.containedMass s (i + 1) j =
    Obelisk.massAt s i j
-/
#guard_msgs in
#check Obelisk.all_bands_recover

/--
info: def Obelisk.intervalCell : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (s : Nat → Nat → Rat) (i j : Nat) => s i j + s (i + 1) (j + 1) - s (i + 1) j - s i (j + 1)
-/
#guard_msgs in
#print Obelisk.intervalCell

/--
info: 'Obelisk.sum_forward_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sum_forward_difference

/--
info: Obelisk.sum_forward_difference (f : Nat → Rat) (L n : Nat) :
  (Obelisk.sumTo n fun (i : Nat) => f (L + i + 1) - f (L + i)) = f (L + n) - f L
-/
#guard_msgs in
#check Obelisk.sum_forward_difference

/--
info: 'Obelisk.interval_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interval_column

/--
info: Obelisk.interval_column (s : Nat → Nat → Rat) (empty : ∀ (k : Nat), s k k = 0) (L n : Nat) :
  (Obelisk.sumTo n fun (i : Nat) => Obelisk.intervalCell s (L + i) (L + n)) =
    s L (L + n) + s (L + n) (L + n + 1) - s L (L + n + 1)
-/
#guard_msgs in
#check Obelisk.interval_column

/--
info: 'Obelisk.interval_window_telescopes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interval_window_telescopes

/--
info: Obelisk.interval_window_telescopes (s : Nat → Nat → Rat) (empty : ∀ (k : Nat), s k k = 0) (L n : Nat) :
  (Obelisk.sumTo n fun (j : Nat) => Obelisk.sumTo j fun (i : Nat) => Obelisk.intervalCell s (L + i) (L + j)) =
    (Obelisk.sumTo n fun (j : Nat) => s (L + j) (L + j + 1)) - s L (L + n)
-/
#guard_msgs in
#check Obelisk.interval_window_telescopes

/--
info: def Obelisk.windowScore : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (s : Nat → Nat → Rat) (L n : Nat) =>
  Obelisk.sumTo n fun (j : Nat) => Obelisk.sumTo j fun (i : Nat) => Obelisk.intervalCell s (L + i) (L + j)
-/
#guard_msgs in
#print Obelisk.windowScore

/--
info: 'Obelisk.window_diagonal_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.window_diagonal_append

/--
info: Obelisk.window_diagonal_append (f : Nat → Rat) (L a b : Nat) :
  (Obelisk.sumTo (a + b) fun (j : Nat) => f (L + j)) =
    (Obelisk.sumTo a fun (j : Nat) => f (L + j)) + Obelisk.sumTo b fun (j : Nat) => f (L + a + j)
-/
#guard_msgs in
#check Obelisk.window_diagonal_append

/--
info: 'Obelisk.four_window_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.four_window_blocks

/--
info: Obelisk.four_window_blocks (s : Nat → Nat → Rat) (empty : ∀ (k : Nat), s k k = 0) (L a b c : Nat) :
  Obelisk.windowScore s L (a + b + c) - Obelisk.windowScore s L (a + b) - Obelisk.windowScore s (L + a) (b + c) +
      Obelisk.windowScore s (L + a) b =
    s L (L + a + b) + s (L + a) (L + a + b + c) - s (L + a) (L + a + b) - s L (L + a + b + c)
-/
#guard_msgs in
#check Obelisk.four_window_blocks

/--
info: 'Obelisk.mass_from_inner_bands' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.mass_from_inner_bands

/--
info: Obelisk.mass_from_inner_bands (n : Nat) (s t : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s)
  (ht : Obelisk.EndpointKernel.fits n t)
  (profiles :
    ∀ (k : Nat),
      k < n → Obelisk.radialTotal s k = Obelisk.radialTotal t k ∧ Obelisk.verticalTotal s k = Obelisk.verticalTotal t k)
  (inner : ∀ (a b : Nat), 0 < a → a < b → b < n → Obelisk.containedMass s a b = Obelisk.containedMass t a b) (i j : Nat)
  (ij : i ≤ j) (jn : j < n) : Obelisk.massAt s i j = Obelisk.massAt t i j
-/
#guard_msgs in
#check Obelisk.mass_from_inner_bands

/--
info: 'Obelisk.omitted_band_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.omitted_band_swap

/--
info: Obelisk.omitted_band_swap (n a b : Nat) (ha : 0 < a) (hab : a < b) (hb : b < n) :
  have s := [(a - 1, b - 1, 1 / 2), (a, b, 1 / 2)];
  have t := [(a - 1, b, 1 / 2), (a, b - 1, 1 / 2)];
  Obelisk.EndpointKernel.fits n s ∧
    Obelisk.EndpointKernel.fits n t ∧
      (∀ (k : Nat),
          Obelisk.radialTotal s k = Obelisk.radialTotal t k ∧ Obelisk.verticalTotal s k = Obelisk.verticalTotal t k) ∧
        ∀ (l r : Nat), Obelisk.containedMass s l r - Obelisk.containedMass t l r = if l = a ∧ r = b then -(1 / 2) else 0
-/
#guard_msgs in
#check Obelisk.omitted_band_swap
