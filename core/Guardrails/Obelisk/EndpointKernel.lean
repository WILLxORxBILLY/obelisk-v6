import Obelisk.EndpointKernel

/-! # Guard entries for `Obelisk.EndpointKernel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## What the endpoint totals cannot see — `Obelisk/EndpointKernel.lean` -/

/--
info: @[reducible] def Obelisk.EndpointKernel.Grid : Type :=
Nat → Nat → Rat
-/
#guard_msgs in
#print Obelisk.EndpointKernel.Grid

/--
info: def Obelisk.EndpointKernel.zeroMargins : Nat → Obelisk.EndpointKernel.Grid → Prop :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) =>
  (∀ (i : Nat), i < n → Obelisk.sumTo n (v i) = 0) ∧ ∀ (j : Nat), j < n → (Obelisk.sumTo n fun (i : Nat) => v i j) = 0
-/
#guard_msgs in
#print Obelisk.EndpointKernel.zeroMargins

/--
info: def Obelisk.EndpointKernel.prefixMass : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (v : Obelisk.EndpointKernel.Grid) (a b : Nat) => Obelisk.sumTo a fun (i : Nat) => Obelisk.sumTo b (v i)
-/
#guard_msgs in
#print Obelisk.EndpointKernel.prefixMass

/--
info: 'Obelisk.EndpointKernel.sum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.sum_add

/--
info: Obelisk.EndpointKernel.sum_add (n : Nat) (f g : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => f i + g i) = Obelisk.sumTo n f + Obelisk.sumTo n g
-/
#guard_msgs in
#check Obelisk.EndpointKernel.sum_add

/--
info: 'Obelisk.EndpointKernel.prefix_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.prefix_transpose

/--
info: Obelisk.EndpointKernel.prefix_transpose (v : Obelisk.EndpointKernel.Grid) (a b : Nat) :
  Obelisk.EndpointKernel.prefixMass v a b = Obelisk.sumTo b fun (j : Nat) => Obelisk.sumTo a fun (i : Nat) => v i j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.prefix_transpose

/--
info: 'Obelisk.EndpointKernel.truncate_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.truncate_sum

/--
info: Obelisk.EndpointKernel.truncate_sum (f : Nat → Rat) (a n : Nat) (le : a ≤ n)
  (tail : ∀ (i : Nat), a ≤ i → i < n → f i = 0) : Obelisk.sumTo n f = Obelisk.sumTo a f
-/
#guard_msgs in
#check Obelisk.EndpointKernel.truncate_sum

/--
info: def Obelisk.EndpointKernel.squareSum : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (c : Obelisk.EndpointKernel.Grid) (i j : Nat) => c (i + 1) (j + 1) - c i (j + 1) - c (i + 1) j + c i j
-/
#guard_msgs in
#print Obelisk.EndpointKernel.squareSum

/--
info: 'Obelisk.EndpointKernel.prefix_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.prefix_inversion

/--
info: Obelisk.EndpointKernel.prefix_inversion (v : Obelisk.EndpointKernel.Grid) (i j : Nat) :
  Obelisk.EndpointKernel.squareSum (Obelisk.EndpointKernel.prefixMass v) i j = v i j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.prefix_inversion

/--
info: 'Obelisk.EndpointKernel.prefix_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.prefix_boundary

/--
info: Obelisk.EndpointKernel.prefix_boundary (v : Obelisk.EndpointKernel.Grid) (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n)
  (tri : ∀ (i j : Nat), j < i → v i j = 0) (zero : Obelisk.EndpointKernel.zeroMargins n v)
  (edge : ¬(0 < a ∧ a < b ∧ b < n)) : Obelisk.EndpointKernel.prefixMass v a b = 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.prefix_boundary

/--
info: 'Obelisk.EndpointKernel.edge_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.edge_telescope

/--
info: Obelisk.EndpointKernel.edge_telescope (f : Nat → Rat) (n : Nat) :
  (Obelisk.sumTo n fun (i : Nat) => f (i + 1) - f i) = f n - f 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.edge_telescope

/--
info: 'Obelisk.EndpointKernel.kernel_is_square_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.kernel_is_square_span

/--
info: Obelisk.EndpointKernel.kernel_is_square_span (v : Obelisk.EndpointKernel.Grid) (n : Nat)
  (tri : ∀ (i j : Nat), j < i → v i j = 0) :
  Obelisk.EndpointKernel.zeroMargins n v ↔
    ∃ (c : Obelisk.EndpointKernel.Grid),
      (∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ (i j : Nat), i < n → j < n → v i j = Obelisk.EndpointKernel.squareSum c i j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.kernel_is_square_span

/--
info: 'Obelisk.EndpointKernel.square_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.square_prefix

/--
info: Obelisk.EndpointKernel.square_prefix (c : Obelisk.EndpointKernel.Grid) (a b : Nat) :
  Obelisk.EndpointKernel.prefixMass (Obelisk.EndpointKernel.squareSum c) a b = c a b - c 0 b - c a 0 + c 0 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.square_prefix

/--
info: 'Obelisk.EndpointKernel.free_square_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.free_square_coordinates

/--
info: Obelisk.EndpointKernel.free_square_coordinates (n : Nat) (c : Obelisk.EndpointKernel.Grid)
  (support : ∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) :
  Obelisk.EndpointKernel.zeroMargins n (Obelisk.EndpointKernel.squareSum c) ∧
    (∀ (i j : Nat), j < i → Obelisk.EndpointKernel.squareSum c i j = 0) ∧
      ∀ (a b : Nat), Obelisk.EndpointKernel.prefixMass (Obelisk.EndpointKernel.squareSum c) a b = c a b
-/
#guard_msgs in
#check Obelisk.EndpointKernel.free_square_coordinates

/--
info: equations:
@[backward_defeq] theorem Obelisk.EndpointKernel.corners.eq_1 : Obelisk.EndpointKernel.corners 0 = []
@[backward_defeq] theorem Obelisk.EndpointKernel.corners.eq_2 : ∀ (n : Nat),
  Obelisk.EndpointKernel.corners n.succ =
    Obelisk.EndpointKernel.corners n ++ List.map (fun (i : Nat) => (i + 1, n)) (List.range (n - 1))
-/
#guard_msgs in
#print equations Obelisk.EndpointKernel.corners

/--
info: 'Obelisk.EndpointKernel.corner_membership' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.corner_membership

/--
info: Obelisk.EndpointKernel.corner_membership (n a b : Nat) :
  (a, b) ∈ Obelisk.EndpointKernel.corners n ↔ 0 < a ∧ a < b ∧ b < n
-/
#guard_msgs in
#check Obelisk.EndpointKernel.corner_membership

/--
info: 'Obelisk.EndpointKernel.corners_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.corners_nodup

/--
info: Obelisk.EndpointKernel.corners_nodup (n : Nat) : (Obelisk.EndpointKernel.corners n).Nodup
-/
#guard_msgs in
#check Obelisk.EndpointKernel.corners_nodup

/--
info: 'Obelisk.EndpointKernel.twice_free_coordinate_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.twice_free_coordinate_count

/--
info: Obelisk.EndpointKernel.twice_free_coordinate_count (n : Nat) :
  2 * (Obelisk.EndpointKernel.corners n).length = (n - 1) * (n - 2)
-/
#guard_msgs in
#check Obelisk.EndpointKernel.twice_free_coordinate_count

/--
info: def Obelisk.EndpointKernel.fits : Nat → Obelisk.Table → Prop :=
fun (n : Nat) (s : Obelisk.Table) => ∀ (e : Nat × Nat × Rat), e ∈ s → e.fst ≤ e.snd.fst ∧ e.snd.fst < n
-/
#guard_msgs in
#print Obelisk.EndpointKernel.fits

/--
info: def Obelisk.EndpointKernel.reading : Obelisk.EndpointKernel.Grid → Obelisk.Table → Rat :=
fun (f : Obelisk.EndpointKernel.Grid) (s : Obelisk.Table) =>
  List.foldr
    (fun (x : Nat × Nat × Rat) (z : Rat) =>
      match x with
      | (i, j, w) => w * f i j + z)
    0 s
-/
#guard_msgs in
#print Obelisk.EndpointKernel.reading

/--
info: 'Obelisk.EndpointKernel.separated_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.separated_reading

/--
info: Obelisk.EndpointKernel.separated_reading (n : Nat) (F G : Nat → Rat) (s : Obelisk.Table)
  (hs : Obelisk.EndpointKernel.fits n s) :
  Obelisk.EndpointKernel.reading (fun (i j : Nat) => F i + G j) s =
    Obelisk.sumTo n fun (i : Nat) => F i * Obelisk.radialTotal s i + G i * Obelisk.verticalTotal s i
-/
#guard_msgs in
#check Obelisk.EndpointKernel.separated_reading

/--
info: def Obelisk.EndpointKernel.determined : Nat → Obelisk.EndpointKernel.Grid → Prop :=
fun (n : Nat) (f : Obelisk.EndpointKernel.Grid) =>
  ∀ (s t : Obelisk.Table),
    Obelisk.EndpointKernel.fits n s →
      Obelisk.EndpointKernel.fits n t →
        (∀ (k : Nat),
            Obelisk.radialTotal s k = Obelisk.radialTotal t k ∧ Obelisk.verticalTotal s k = Obelisk.verticalTotal t k) →
          Obelisk.EndpointKernel.reading f s = Obelisk.EndpointKernel.reading f t
-/
#guard_msgs in
#print Obelisk.EndpointKernel.determined

/--
info: 'Obelisk.EndpointKernel.determined_iff_endpoint_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.determined_iff_endpoint_sum

/--
info: Obelisk.EndpointKernel.determined_iff_endpoint_sum (n : Nat) (f : Obelisk.EndpointKernel.Grid) :
  Obelisk.EndpointKernel.determined n f ↔
    ∃ (F : Nat → Rat), ∃ (G : Nat → Rat), ∀ (i j : Nat), i ≤ j → j < n → f i j = F i + G j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.determined_iff_endpoint_sum

/--
info: 'Obelisk.EndpointKernel.cut_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.cut_determined

/--
info: Obelisk.EndpointKernel.cut_determined (n k : Nat) :
  Obelisk.EndpointKernel.determined n fun (i j : Nat) => if i ≤ k ∧ k < j then 1 else 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.cut_determined

/--
info: 'Obelisk.EndpointKernel.departure_mean_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.departure_mean_determined

/--
info: Obelisk.EndpointKernel.departure_mean_determined (n : Nat) (depth : Nat → Rat) :
  Obelisk.EndpointKernel.determined n fun (i j : Nat) => depth j - depth i
-/
#guard_msgs in
#check Obelisk.EndpointKernel.departure_mean_determined

/--
info: 'Obelisk.EndpointKernel.departure_square_lost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.departure_square_lost

/--
info: Obelisk.EndpointKernel.departure_square_lost :
  (∀ (k : Nat),
      Obelisk.radialTotal Obelisk.prepI k = Obelisk.radialTotal Obelisk.prepII k ∧
        Obelisk.verticalTotal Obelisk.prepI k = Obelisk.verticalTotal Obelisk.prepII k) ∧
    Obelisk.EndpointKernel.reading (fun (i j : Nat) => ((↑j : Rat) - (↑i : Rat)) ^ 2) Obelisk.prepI = 1 ∧
      Obelisk.EndpointKernel.reading (fun (i j : Nat) => ((↑j : Rat) - (↑i : Rat)) ^ 2) Obelisk.prepII = 2
-/
#guard_msgs in
#check Obelisk.EndpointKernel.departure_square_lost

/--
info: 'Obelisk.EndpointKernel.ofTable_margins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.ofTable_margins

/--
info: Obelisk.EndpointKernel.ofTable_margins (n : Nat) (s : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s) (k : Nat) :
  Obelisk.sumTo n (Obelisk.ofTable s k) = Obelisk.radialTotal s k ∧
    (Obelisk.sumTo n fun (i : Nat) => Obelisk.ofTable s i k) = Obelisk.verticalTotal s k
-/
#guard_msgs in
#check Obelisk.EndpointKernel.ofTable_margins

/--
info: 'Obelisk.EndpointKernel.ofTable_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.ofTable_triangular

/--
info: Obelisk.EndpointKernel.ofTable_triangular (n : Nat) (s : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s)
  (i j : Nat) (h : j < i) : Obelisk.ofTable s i j = 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.ofTable_triangular

/--
info: 'Obelisk.EndpointKernel.table_difference_iff_square_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.table_difference_iff_square_span

/--
info: Obelisk.EndpointKernel.table_difference_iff_square_span (n : Nat) (s t : Obelisk.Table)
  (hs : Obelisk.EndpointKernel.fits n s) (ht : Obelisk.EndpointKernel.fits n t) :
  (∀ (k : Nat),
      k < n →
        Obelisk.radialTotal s k = Obelisk.radialTotal t k ∧ Obelisk.verticalTotal s k = Obelisk.verticalTotal t k) ↔
    ∃ (c : Obelisk.EndpointKernel.Grid),
      (∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ (i j : Nat),
          i < n → j < n → Obelisk.ofTable s i j - Obelisk.ofTable t i j = Obelisk.EndpointKernel.squareSum c i j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.table_difference_iff_square_span

/--
info: 'Obelisk.EndpointKernel.cut_mass_eq_cumulative_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.cut_mass_eq_cumulative_totals

/--
info: Obelisk.EndpointKernel.cut_mass_eq_cumulative_totals (n : Nat) (s : Obelisk.Table)
  (hs : Obelisk.EndpointKernel.fits n s) (left : Nat → Prop) [DecidablePred left]
  (initial : ∀ (i j : Nat), i ≤ j → j < n → left j → left i) :
  Obelisk.EndpointKernel.reading (fun (i j : Nat) => if left i ∧ ¬left j then 1 else 0) s =
    Obelisk.sumTo n fun (i : Nat) => if left i then Obelisk.radialTotal s i - Obelisk.verticalTotal s i else 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.cut_mass_eq_cumulative_totals

/--
info: 'Obelisk.EndpointKernel.height_cut_mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.height_cut_mass_eq

/--
info: Obelisk.EndpointKernel.height_cut_mass_eq (n : Nat) (s : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s)
  (depth : Nat → Rat) (increasing : ∀ (i j : Nat), i ≤ j → j < n → depth i ≤ depth j) (t : Rat) :
  Obelisk.EndpointKernel.reading (fun (i j : Nat) => if depth i < t ∧ t ≤ depth j then 1 else 0) s =
    Obelisk.sumTo n fun (i : Nat) => if depth i < t then Obelisk.radialTotal s i - Obelisk.verticalTotal s i else 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.height_cut_mass_eq

/--
info: 'Obelisk.EndpointKernel.departure_moment_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.departure_moment_eq

/--
info: Obelisk.EndpointKernel.departure_moment_eq (n : Nat) (s : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s)
  (depth : Nat → Rat) :
  Obelisk.EndpointKernel.reading (fun (i j : Nat) => depth j - depth i) s =
    Obelisk.sumTo n fun (k : Nat) => depth k * (Obelisk.verticalTotal s k - Obelisk.radialTotal s k)
-/
#guard_msgs in
#check Obelisk.EndpointKernel.departure_moment_eq

/--
info: 'Obelisk.EndpointKernel.physical_departure_square_lost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.physical_departure_square_lost

/--
info: Obelisk.EndpointKernel.physical_departure_square_lost :
  have depth := fun (k : Nat) => ((↑k : Rat) + 1) / 4;
  have d := fun (i j : Nat) => depth j - depth i;
  (∀ (k : Nat),
      Obelisk.radialTotal Obelisk.prepI k = Obelisk.radialTotal Obelisk.prepII k ∧
        Obelisk.verticalTotal Obelisk.prepI k = Obelisk.verticalTotal Obelisk.prepII k) ∧
    Obelisk.EndpointKernel.reading d Obelisk.prepI = 1 / 4 ∧
      Obelisk.EndpointKernel.reading d Obelisk.prepII = 1 / 4 ∧
        Obelisk.EndpointKernel.reading (fun (i j : Nat) => d i j ^ 2) Obelisk.prepI = 1 / 16 ∧
          Obelisk.EndpointKernel.reading (fun (i j : Nat) => d i j ^ 2) Obelisk.prepII = 1 / 8
-/
#guard_msgs in
#check Obelisk.EndpointKernel.physical_departure_square_lost

/--
info: 'Obelisk.EndpointKernel.endpoint_margin_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.endpoint_margin_range

/--
info: Obelisk.EndpointKernel.endpoint_margin_range (n : Nat) (hn : 0 < n) (r c : Nat → Rat) :
  (∃ (t : Obelisk.EndpointKernel.Grid),
      (∀ (i j : Nat), j < i → t i j = 0) ∧
        (∀ (i : Nat), i < n → Obelisk.sumTo n (t i) = r i) ∧
          ∀ (j : Nat), j < n → (Obelisk.sumTo n fun (i : Nat) => t i j) = c j) ↔
    Obelisk.sumTo n r = Obelisk.sumTo n c
-/
#guard_msgs in
#check Obelisk.EndpointKernel.endpoint_margin_range
