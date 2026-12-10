import ObeliskV6.Bridges.Exchange

/-! # Guard entries for `ObeliskV6.Bridges.Exchange`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Bridges: the exchange of `Forms.Orthogonal` and the swap of the two setpoints (joins `Obelisk` to `Forms`) — `ObeliskV6/Bridges/Exchange.lean` -/

/--
info: 'ObeliskV6.Bridges.Exchange.iota_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.iota_injective

/--
info: ObeliskV6.Bridges.Exchange.iota_injective {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a b a' b' : Nat} (ha : a < n) (hb : b < n) (ha' : a' < n) (hb' : b' < n)
  (h : ObeliskV6.Bridges.Meridian.gridPt x θ a b = ObeliskV6.Bridges.Meridian.gridPt x θ a' b') : a = a' ∧ b = b'
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.iota_injective

/--
info: 'ObeliskV6.Bridges.Exchange.exch_is_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.exch_is_swap

/--
info: ObeliskV6.Bridges.Exchange.exch_is_swap {α Θ : Type} [Lean.Grind.CommRing α] (x : Nat → α) (θ : Θ) (v : Nat × Nat) :
  Obelisk.swap (ObeliskV6.Bridges.Meridian.gridPt x θ v.fst v.snd) =
    ObeliskV6.Bridges.Meridian.gridPt x θ (ObeliskV6.Forms.Orthogonal.exch v).fst
      (ObeliskV6.Forms.Orthogonal.exch v).snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.exch_is_swap

/--
info: 'ObeliskV6.Bridges.Exchange.exch_fixed_iff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.exch_fixed_iff_boundary

/--
info: ObeliskV6.Bridges.Exchange.exch_fixed_iff_boundary {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat}
  (L : ObeliskV6.Bridges.Meridian.Levels x n) (θ : Θ) (v : Nat × Nat) (h1 : v.fst < n) (h2 : v.snd < n) :
  ObeliskV6.Forms.Orthogonal.exch v = v ↔ Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ v.fst v.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.exch_fixed_iff_boundary

/--
info: 'ObeliskV6.Bridges.Exchange.boundary_is_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.boundary_is_diagonal

/--
info: ObeliskV6.Bridges.Exchange.boundary_is_diagonal {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α} {n : Nat} (L : ObeliskV6.Bridges.Meridian.Levels x n)
  (θ : Θ) {a b : Nat} (ha : a < n) (hb : b < n) :
  Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ a b) ↔ a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.boundary_is_diagonal

/--
info: 'ObeliskV6.Bridges.Exchange.lagrangians_on_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.lagrangians_on_meridian

/--
info: ObeliskV6.Bridges.Exchange.lagrangians_on_meridian {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : Nat → α}
  (L : ObeliskV6.Bridges.Meridian.Levels x 2) (θ : Θ) :
  ObeliskV6.Forms.Hyperbolic.lagrangians 2 = [[(0, 0), (0, 1)], [(0, 0), (1, 0)]] ∧
    Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ 0 0) ∧
      Obelisk.InStrictExterior (ObeliskV6.Bridges.Meridian.gridPt x θ 0 1) ∧
        Obelisk.InStrictInterior (ObeliskV6.Bridges.Meridian.gridPt x θ 1 0) ∧
          ¬Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ 0 1) ∧
            ¬Obelisk.OnLateralInterface (ObeliskV6.Bridges.Meridian.gridPt x θ 1 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.lagrangians_on_meridian

/--
info: 'ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian

/--
info: ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian :
  List.filter (fun (v : Nat × Nat) => v.fst == v.snd) (ObeliskV6.Forms.allPairs 2) = [(0, 0), (1, 1)] ∧
    [(0, 0), (1, 1)] ∈ ObeliskV6.Forms.Bilinear.bilinearIsotropic2 ∧
      ¬[(0, 0), (1, 1)] ∈ ObeliskV6.Forms.Hyperbolic.lagrangians 2 ∧ ObeliskV6.Forms.isoQ 2 (1, 1) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.diagonal_not_lagrangian

/--
info: 'ObeliskV6.Bridges.Exchange.diagonal_closed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.diagonal_closed

/--
info: ObeliskV6.Bridges.Exchange.diagonal_closed (n a b : Nat) :
  ObeliskV6.Forms.addP n (a, a) (b, b) = ((a + b) % n, (a + b) % n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.diagonal_closed

/--
info: 'ObeliskV6.Bridges.Exchange.diagonal_not_isotropic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.diagonal_not_isotropic

/--
info: ObeliskV6.Bridges.Exchange.diagonal_not_isotropic (n : Nat) (hn : 2 ≤ n) : ObeliskV6.Forms.isoQ n (1, 1) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.diagonal_not_isotropic

/--
info: 'ObeliskV6.Bridges.Exchange.swap_Ld' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.swap_Ld

/--
info: ObeliskV6.Bridges.Exchange.swap_Ld (n d : Nat) (hn : 0 < n) (hd : d ∣ n) (v : Nat × Nat) :
  ObeliskV6.Forms.Hyperbolic.inL n d (ObeliskV6.Forms.Orthogonal.exch v) ↔ ObeliskV6.Forms.Hyperbolic.inL n (n / d) v
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.swap_Ld

/--
info: 'ObeliskV6.Bridges.Exchange.swap_fixes_Ld_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.swap_fixes_Ld_iff

/--
info: ObeliskV6.Bridges.Exchange.swap_fixes_Ld_iff (n d : Nat) (hn : 0 < n) (hd : d ∣ n) :
  (∀ (v : Nat × Nat),
      v.fst < n →
        v.snd < n →
          (ObeliskV6.Forms.Hyperbolic.inL n d (ObeliskV6.Forms.Orthogonal.exch v) ↔
            ObeliskV6.Forms.Hyperbolic.inL n d v)) ↔
    d = n / d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.swap_fixes_Ld_iff

/--
info: 'ObeliskV6.Bridges.Exchange.swap_fixes_no_Ld_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.swap_fixes_no_Ld_two

/--
info: ObeliskV6.Bridges.Exchange.swap_fixes_no_Ld_two (d : Nat) (hd : d ∣ 2) : d ≠ 2 / d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.swap_fixes_no_Ld_two

/--
info: 'ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian

/--
info: ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian :
  List.filter (fun (v : Nat × Nat) => v.fst == v.snd) (ObeliskV6.Forms.allPairs 2) = [(0, 0), (1, 1)] ∧
    ObeliskV6.Forms.Bilinear.spinLagrangians 2 =
      [List.filter (fun (v : Nat × Nat) => v.fst == v.snd) (ObeliskV6.Forms.allPairs 2)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian
