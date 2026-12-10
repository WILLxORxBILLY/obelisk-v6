import ObeliskV6.Bridges.Information.FoldDefect

/-! # Guard entries for `ObeliskV6.Bridges.Information.FoldDefect`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.FoldDefect — `ObeliskV6/Bridges/Information/FoldDefect.lean` -/

/--
info: def ObeliskV6.Bridges.Information.FoldDefect.C : Nat → Nat → Nat → Int :=
fun (N s' s : Nat) => ObeliskV6.Fusion.KramersWannier.one s' s + ObeliskV6.Fusion.KramersWannier.eta N s' s
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.FoldDefect.C

/--
info: 'ObeliskV6.Bridges.Information.FoldDefect.cond_sq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldDefect.cond_sq_three

/--
info: ObeliskV6.Bridges.Information.FoldDefect.cond_sq_three :
  (ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Bridges.Information.FoldDefect.C 3)
        (ObeliskV6.Bridges.Information.FoldDefect.C 3))
      fun (i k : Nat) => 2 * ObeliskV6.Bridges.Information.FoldDefect.C 3 i k) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldDefect.cond_sq_three

/--
info: 'ObeliskV6.Bridges.Information.FoldDefect.cond_sq_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldDefect.cond_sq_four

/--
info: ObeliskV6.Bridges.Information.FoldDefect.cond_sq_four :
  (ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Bridges.Information.FoldDefect.C 4)
        (ObeliskV6.Bridges.Information.FoldDefect.C 4))
      fun (i k : Nat) => 2 * ObeliskV6.Bridges.Information.FoldDefect.C 4 i k) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldDefect.cond_sq_four

/--
info: 'ObeliskV6.Bridges.Information.FoldDefect.local_action_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldDefect.local_action_three

/--
info: ObeliskV6.Bridges.Information.FoldDefect.local_action_three : ObeliskV6.Cited.OkadaTachikawa.LocalAction 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldDefect.local_action_three

/--
info: 'ObeliskV6.Bridges.Information.FoldDefect.local_action_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldDefect.local_action_four

/--
info: ObeliskV6.Bridges.Information.FoldDefect.local_action_four : ObeliskV6.Cited.OkadaTachikawa.LocalAction 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldDefect.local_action_four

/--
info: 'ObeliskV6.Bridges.Information.FoldDefect.erases_Z_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldDefect.erases_Z_three

/--
info: ObeliskV6.Bridges.Information.FoldDefect.erases_Z_three (j : Nat) :
  j < 3 →
    (ObeliskV6.Fusion.KramersWannier.allEq 8
        (ObeliskV6.Fusion.KramersWannier.mul 8
          (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
            (ObeliskV6.Cited.OkadaTachikawa.Zop j))
          (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 3)))
        fun (x x_1 : Nat) => 0) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldDefect.erases_Z_three

/--
info: 'ObeliskV6.Bridges.Information.FoldDefect.erases_Z_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldDefect.erases_Z_four

/--
info: ObeliskV6.Bridges.Information.FoldDefect.erases_Z_four (j : Nat) :
  j < 4 →
    (ObeliskV6.Fusion.KramersWannier.allEq 16
        (ObeliskV6.Fusion.KramersWannier.mul 16
          (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
            (ObeliskV6.Cited.OkadaTachikawa.Zop j))
          (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 4)))
        fun (x x_1 : Nat) => 0) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldDefect.erases_Z_four

/--
info: 'ObeliskV6.Bridges.Information.FoldDefect.eta_same_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldDefect.eta_same_three

/--
info: ObeliskV6.Bridges.Information.FoldDefect.eta_same_three :
  ObeliskV6.Fusion.KramersWannier.allEq 8
      (ObeliskV6.Fusion.KramersWannier.mul 8
        (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
          (ObeliskV6.Fusion.KramersWannier.eta 3))
        (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 3)))
      (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
        (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 3))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldDefect.eta_same_three

/--
info: 'ObeliskV6.Bridges.Information.FoldDefect.eta_same_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.FoldDefect.eta_same_four

/--
info: ObeliskV6.Bridges.Information.FoldDefect.eta_same_four :
  ObeliskV6.Fusion.KramersWannier.allEq 16
      (ObeliskV6.Fusion.KramersWannier.mul 16
        (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
          (ObeliskV6.Fusion.KramersWannier.eta 4))
        (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 4)))
      (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
        (ObeliskV6.Fusion.KramersWannier.tr (ObeliskV6.Fusion.KramersWannier.D 4))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.FoldDefect.eta_same_four
