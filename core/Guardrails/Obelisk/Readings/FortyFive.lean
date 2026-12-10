import Obelisk.Readings.FortyFive

/-! # Guard entries for `Obelisk.Readings.FortyFive`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/FortyFive.lean` -/

/--
info: 'Obelisk.FortyFive.two_ne_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.two_ne_zero

/--
info: Obelisk.FortyFive.two_ne_zero {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] : 2 ≠ 0
-/
#guard_msgs in
#check Obelisk.FortyFive.two_ne_zero

/--
info: 'Obelisk.FortyFive.witness_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.witness_ne_zero

/--
info: Obelisk.FortyFive.witness_ne_zero {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) : s ≠ 0
-/
#guard_msgs in
#check Obelisk.FortyFive.witness_ne_zero

/--
info: 'Obelisk.FortyFive.two_div_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.two_div_witness

/--
info: Obelisk.FortyFive.two_div_witness {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) : 2 / s = s
-/
#guard_msgs in
#check Obelisk.FortyFive.two_div_witness

/--
info: 'Obelisk.FortyFive.witness_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.witness_ne_one

/--
info: Obelisk.FortyFive.witness_ne_one {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) : s ≠ 1
-/
#guard_msgs in
#check Obelisk.FortyFive.witness_ne_one

/--
info: 'Obelisk.FortyFive.witness_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.witness_gt_one

/--
info: Obelisk.FortyFive.witness_gt_one {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) (hp : 0 < s) : 1 < s
-/
#guard_msgs in
#check Obelisk.FortyFive.witness_gt_one

/--
info: def Obelisk.FortyFive.interiorShare : {α : Type} → [Lean.Grind.Field α] → α → α :=
fun {α : Type} [Lean.Grind.Field α] (c : α) => 1 - c
-/
#guard_msgs in
#print Obelisk.FortyFive.interiorShare

/--
info: def Obelisk.FortyFive.exteriorShare : {α : Type} → α → α :=
fun {α : Type} (c : α) => c
-/
#guard_msgs in
#print Obelisk.FortyFive.exteriorShare

/--
info: 'Obelisk.FortyFive.hemisphere_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.hemisphere_split

/--
info: Obelisk.FortyFive.hemisphere_split {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) :
  Obelisk.FortyFive.interiorShare c + Obelisk.FortyFive.exteriorShare c = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.hemisphere_split

/--
info: 'Obelisk.FortyFive.contact_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.contact_reflection

/--
info: Obelisk.FortyFive.contact_reflection {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) :
  (Obelisk.FortyFive.interiorShare c - Obelisk.FortyFive.exteriorShare c) /
      (Obelisk.FortyFive.interiorShare c + Obelisk.FortyFive.exteriorShare c) =
    1 - 2 * c
-/
#guard_msgs in
#check Obelisk.FortyFive.contact_reflection

/--
info: 'Obelisk.FortyFive.fortyfive_units' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_units

/--
info: Obelisk.FortyFive.fortyfive_units {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
  2 * Obelisk.FortyFive.interiorShare c = 2 - s ∧ 2 * Obelisk.FortyFive.exteriorShare c = s
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_units

/--
info: 'Obelisk.FortyFive.fortyfive_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_ratio

/--
info: Obelisk.FortyFive.fortyfive_ratio {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
  Obelisk.FortyFive.exteriorShare c / Obelisk.FortyFive.interiorShare c = s + 1
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_ratio

/--
info: 'Obelisk.FortyFive.fortyfive_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_reflection

/--
info: Obelisk.FortyFive.fortyfive_reflection {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
  (Obelisk.FortyFive.interiorShare c - Obelisk.FortyFive.exteriorShare c) /
        (Obelisk.FortyFive.interiorShare c + Obelisk.FortyFive.exteriorShare c) =
      1 - s ∧
    (Obelisk.FortyFive.exteriorShare c - Obelisk.FortyFive.interiorShare c) /
        (Obelisk.FortyFive.interiorShare c + Obelisk.FortyFive.exteriorShare c) =
      s - 1
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_reflection

/--
info: 'Obelisk.FortyFive.sixty_degree_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.sixty_degree_reflection

/--
info: Obelisk.FortyFive.sixty_degree_reflection {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] :
  (Obelisk.FortyFive.interiorShare (1 / 2) - Obelisk.FortyFive.exteriorShare (1 / 2)) /
      (Obelisk.FortyFive.interiorShare (1 / 2) + Obelisk.FortyFive.exteriorShare (1 / 2)) =
    0
-/
#guard_msgs in
#check Obelisk.FortyFive.sixty_degree_reflection

/--
info: 'Obelisk.FortyFive.smooth_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.smooth_wall

/--
info: Obelisk.FortyFive.smooth_wall {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (Ω : α) (hΩ : Ω ≠ 0) :
  Ω / Ω = 1 ∧ (Ω - Ω) / (Ω + Ω) = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.smooth_wall

/--
info: 'Obelisk.FortyFive.fortyfive_transmission' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_transmission

/--
info: Obelisk.FortyFive.fortyfive_transmission {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
  4 * Obelisk.FortyFive.interiorShare c * Obelisk.FortyFive.exteriorShare c = 2 * s - 2
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_transmission

/--
info: def Obelisk.FortyFive.normalTurn : {α : Type} → [Lean.Grind.Field α] → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (m t : α) => 1 - m / t
-/
#guard_msgs in
#print Obelisk.FortyFive.normalTurn

/--
info: def Obelisk.FortyFive.generatorTurn : {α : Type} → [Lean.Grind.Field α] → α → α :=
fun {α : Type} [Lean.Grind.Field α] (t : α) => 1 - 1 / t
-/
#guard_msgs in
#print Obelisk.FortyFive.generatorTurn

/--
info: 'Obelisk.FortyFive.direction_cosines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.direction_cosines

/--
info: Obelisk.FortyFive.direction_cosines {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m t : α) (ht : t ≠ 0)
  (hyp : t * t = 1 + m * m) : (m / t) ^ 2 + (1 / t) ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.direction_cosines

/--
info: 'Obelisk.FortyFive.axles_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.axles_agree_iff

/--
info: Obelisk.FortyFive.axles_agree_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m t : α) (ht : t ≠ 0) :
  Obelisk.FortyFive.normalTurn m t = Obelisk.FortyFive.generatorTurn t ↔ m = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.axles_agree_iff

/--
info: 'Obelisk.FortyFive.fortyfive_axles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_axles

/--
info: Obelisk.FortyFive.fortyfive_axles {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) :
  Obelisk.FortyFive.normalTurn 1 s = Obelisk.FortyFive.generatorTurn s ∧ Obelisk.FortyFive.normalTurn 1 s = 1 - 1 / s
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_axles

/--
info: 'Obelisk.FortyFive.normal_axle_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.normal_axle_alias

/--
info: Obelisk.FortyFive.normal_axle_alias {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) :
  1 - 1 / s + 1 / s = 1 ∧ 1 - 1 / s ≠ 1 / s
-/
#guard_msgs in
#check Obelisk.FortyFive.normal_axle_alias

/--
info: 'Obelisk.FortyFive.alias_sine_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.alias_sine_bounds

/--
info: Obelisk.FortyFive.alias_sine_bounds {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) (hp : 0 < s) :
  0 < 1 - 1 / s ∧ 1 - 1 / s < 1
-/
#guard_msgs in
#check Obelisk.FortyFive.alias_sine_bounds

/--
info: 'Obelisk.FortyFive.pos_square_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.pos_square_unique

/--
info: Obelisk.FortyFive.pos_square_unique {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (ha : 0 < a) (hb : 0 < b)
  (h : a * a = b * b) : a = b
-/
#guard_msgs in
#check Obelisk.FortyFive.pos_square_unique

/--
info: 'Obelisk.FortyFive.alias_axles_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.alias_axles_differ

/--
info: Obelisk.FortyFive.alias_axles_differ {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m t s : α) (ht : 0 < t) (hs : s * s = 2)
  (hp : 0 < s) (hyp : t * t = 1 + m * m) (hsi : m / t = 1 - 1 / s) :
  Obelisk.FortyFive.normalTurn m t ≠ Obelisk.FortyFive.generatorTurn t
-/
#guard_msgs in
#check Obelisk.FortyFive.alias_axles_differ

/--
info: 'Obelisk.FortyFive.outer_wall_two_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.outer_wall_two_radii

/--
info: Obelisk.FortyFive.outer_wall_two_radii {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (A C r1 r2 : α) (hr : r1 ≠ r2)
  (h : C + A * r1 = C + A * r2) : A = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.outer_wall_two_radii

/--
info: 'Obelisk.FortyFive.radial_three_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_three_radii

/--
info: Obelisk.FortyFive.radial_three_radii {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c t1 t2 t3 v : α) (h12 : t1 ≠ t2)
  (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) (e1 : a + b * t1 + c * t1 ^ 2 = v) (e2 : a + b * t2 + c * t2 ^ 2 = v)
  (e3 : a + b * t3 + c * t3 ^ 2 = v) : b = 0 ∧ c = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_three_radii

/--
info: def Obelisk.FortyFive.sheetResidual : {α : Type} → [Lean.Grind.Field α] → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (x y : α) => (x ^ 2 - y ^ 2) / (4 * x ^ 2 * y ^ 2)
-/
#guard_msgs in
#print Obelisk.FortyFive.sheetResidual

/--
info: 'Obelisk.FortyFive.sqrt_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.sqrt_chain

/--
info: Obelisk.FortyFive.sqrt_chain {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (φ : α) (hφ : φ ≠ 0) :
  -1 / (2 * φ * φ) * (1 / (2 * φ)) = -1 / (4 * φ * φ * φ)
-/
#guard_msgs in
#check Obelisk.FortyFive.sqrt_chain

/--
info: 'Obelisk.FortyFive.sqrt_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.sqrt_potential

/--
info: Obelisk.FortyFive.sqrt_potential {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (y φ : α) (h : φ * φ = y) (hφ : φ ≠ 0) :
  -1 / (4 * φ * φ * φ) / φ = -1 / (4 * y * y)
-/
#guard_msgs in
#check Obelisk.FortyFive.sqrt_potential

/--
info: 'Obelisk.FortyFive.sheet_potentials' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.sheet_potentials

/--
info: Obelisk.FortyFive.sheet_potentials {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x y : α) (hx : x ≠ 0) (hy : y ≠ 0) :
  -1 / (4 * x * x) - -1 / (4 * y * y) = Obelisk.FortyFive.sheetResidual x y
-/
#guard_msgs in
#check Obelisk.FortyFive.sheet_potentials

/--
info: 'Obelisk.FortyFive.residual_not_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.residual_not_constant

/--
info: Obelisk.FortyFive.residual_not_constant {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) :
  ¬∀ (x y : α), x ≠ 0 → y ≠ 0 → Obelisk.FortyFive.sheetResidual x y = c
-/
#guard_msgs in
#check Obelisk.FortyFive.residual_not_constant

/--
info: def Obelisk.FortyFive.pairInvariant : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (a b x y : α) => a * (x ^ 2 + y ^ 2) - 2 * b * x * y
-/
#guard_msgs in
#print Obelisk.FortyFive.pairInvariant

/--
info: 'Obelisk.FortyFive.pair_invariant_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.pair_invariant_eigen

/--
info: Obelisk.FortyFive.pair_invariant_eigen {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b x y : α) :
  (a - b) / 2 * (x + y) ^ 2 + (a + b) / 2 * (x - y) ^ 2 = Obelisk.FortyFive.pairInvariant a b x y
-/
#guard_msgs in
#check Obelisk.FortyFive.pair_invariant_eigen

/--
info: def Obelisk.FortyFive.hiddenJet : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (a b x y Fx Fy : α) => a * (x * Fy - y * Fx) + b * (x * Fx - y * Fy)
-/
#guard_msgs in
#print Obelisk.FortyFive.hiddenJet

/--
info: 'Obelisk.FortyFive.invariant_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.invariant_stationary

/--
info: Obelisk.FortyFive.invariant_stationary {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b x y : α) :
  Obelisk.FortyFive.hiddenJet a b x y (2 * a * x - 2 * b * y) (2 * a * y - 2 * b * x) = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.invariant_stationary

/--
info: 'Obelisk.FortyFive.chain_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.chain_rule

/--
info: Obelisk.FortyFive.chain_rule {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b u v Fu Fv : α) :
  Obelisk.FortyFive.hiddenJet a b ((u + v) / 2) ((u - v) / 2) (Fu + Fv) (Fu - Fv) = (a + b) * v * Fu + (b - a) * u * Fv
-/
#guard_msgs in
#check Obelisk.FortyFive.chain_rule

/--
info: 'Obelisk.FortyFive.eigenvalue_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.eigenvalue_scale

/--
info: Obelisk.FortyFive.eigenvalue_scale {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b : α) :
  a + b = 2 * ((a + b) / 2) ∧ b - a = 2 * ((b - a) / 2)
-/
#guard_msgs in
#check Obelisk.FortyFive.eigenvalue_scale

/--
info: 'Obelisk.FortyFive.slope_metric_mirror_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.slope_metric_mirror_iff

/--
info: Obelisk.FortyFive.slope_metric_mirror_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k : α) :
  (∀ (x y : α), x ^ 2 + k * y ^ 2 = y ^ 2 + k * x ^ 2) ↔ k = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.slope_metric_mirror_iff

/--
info: def Obelisk.FortyFive.clearedGenerator : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (k x y Fx Fy Fxx Fyy : α) => (1 - k) * x * y * (Fxx - Fyy) + k * (x * Fy - y * Fx)
-/
#guard_msgs in
#print Obelisk.FortyFive.clearedGenerator

/--
info: 'Obelisk.FortyFive.generator_at_unit_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.generator_at_unit_slope

/--
info: Obelisk.FortyFive.generator_at_unit_slope {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
  (x y Fx Fy Fxx Fyy : α) : Obelisk.FortyFive.clearedGenerator 1 x y Fx Fy Fxx Fyy = x * Fy - y * Fx
-/
#guard_msgs in
#check Obelisk.FortyFive.generator_at_unit_slope

/--
info: 'Obelisk.FortyFive.wave_piece_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.wave_piece_iff

/--
info: Obelisk.FortyFive.wave_piece_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k : α) :
  (∀ (ξ η : α), (1 - k) * (ξ ^ 2 - η ^ 2) = 0) ↔ k = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.wave_piece_iff

/--
info: 'Obelisk.FortyFive.radial_quadratic_bulk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_quadratic_bulk

/--
info: Obelisk.FortyFive.radial_quadratic_bulk {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k A B x y : α) :
  Obelisk.FortyFive.clearedGenerator k x y (2 * A * x + B * y) (2 * A * y + B * x) (2 * A) (2 * A) =
    k * B * (x ^ 2 - y ^ 2)
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_quadratic_bulk

/--
info: 'Obelisk.FortyFive.radial_quadratic_survives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_quadratic_survives

/--
info: Obelisk.FortyFive.radial_quadratic_survives {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k A x y : α) :
  Obelisk.FortyFive.clearedGenerator k x y (2 * A * x) (2 * A * y) (2 * A) (2 * A) = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_quadratic_survives

/--
info: 'Obelisk.FortyFive.cross_term_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.cross_term_iff

/--
info: Obelisk.FortyFive.cross_term_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k B : α) (hk : k ≠ 0) :
  (∀ (x y : α), k * B * (x ^ 2 - y ^ 2) = 0) ↔ B = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.cross_term_iff

/--
info: 'Obelisk.FortyFive.radial_quartic_bulk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_quartic_bulk

/--
info: Obelisk.FortyFive.radial_quartic_bulk {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k x y : α) :
  Obelisk.FortyFive.clearedGenerator k x y (4 * x * (x ^ 2 + y ^ 2)) (4 * y * (x ^ 2 + y ^ 2)) (12 * x ^ 2 + 4 * y ^ 2)
      (4 * x ^ 2 + 12 * y ^ 2) =
    (1 - k) * x * y * 8 * (x ^ 2 - y ^ 2)
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_quartic_bulk

/--
info: 'Obelisk.FortyFive.natCast_two_ne_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.natCast_two_ne_zero

/--
info: Obelisk.FortyFive.natCast_two_ne_zero {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] : 2 ≠ 0
-/
#guard_msgs in
#check Obelisk.FortyFive.natCast_two_ne_zero

/--
info: 'Obelisk.FortyFive.radial_quartic_not_bulk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_quartic_not_bulk

/--
info: Obelisk.FortyFive.radial_quartic_not_bulk {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k : α)
  (hk : k ≠ 1) :
  Obelisk.FortyFive.clearedGenerator k 2 1 (4 * 2 * (2 ^ 2 + 1 ^ 2)) (4 * 1 * (2 ^ 2 + 1 ^ 2)) (12 * 2 ^ 2 + 4 * 1 ^ 2)
      (4 * 2 ^ 2 + 12 * 1 ^ 2) ≠
    0
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_quartic_not_bulk

/--
info: 'Obelisk.FortyFive.pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.pow_ne_zero

/--
info: Obelisk.FortyFive.pow_ne_zero {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] {a : α} (ha : a ≠ 0) (n : Nat) :
  a ^ n ≠ 0
-/
#guard_msgs in
#check Obelisk.FortyFive.pow_ne_zero

/--
info: 'Obelisk.FortyFive.weighted_series_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.weighted_series_of_kernel

/--
info: Obelisk.FortyFive.weighted_series_of_kernel {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] {A B : α}
  {e : Nat → Nat → α} (h : ∀ (i j : Nat), A * e i (j + 1) = B * e (i + 1) j) (i j : Nat) :
  e i j * A ^ j = e (i + j) 0 * B ^ j
-/
#guard_msgs in
#check Obelisk.FortyFive.weighted_series_of_kernel

/--
info: 'Obelisk.FortyFive.weighted_kernel_of_series' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.weighted_kernel_of_series

/--
info: Obelisk.FortyFive.weighted_kernel_of_series {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] {A B : α}
  (hA : A ≠ 0) {e : Nat → Nat → α} (h : ∀ (i j : Nat), e i j * A ^ j = e (i + j) 0 * B ^ j) (i j : Nat) :
  A * e i (j + 1) = B * e (i + 1) j
-/
#guard_msgs in
#check Obelisk.FortyFive.weighted_kernel_of_series

/--
info: 'Obelisk.FortyFive.weighted_fold_kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.weighted_fold_kernel_iff

/--
info: Obelisk.FortyFive.weighted_fold_kernel_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] {A B : α}
  (hA : A ≠ 0) (e : Nat → Nat → α) :
  (∀ (i j : Nat), A * e i (j + 1) = B * e (i + 1) j) ↔ ∀ (i j : Nat), e i j * A ^ j = e (i + j) 0 * B ^ j
-/
#guard_msgs in
#check Obelisk.FortyFive.weighted_fold_kernel_iff
