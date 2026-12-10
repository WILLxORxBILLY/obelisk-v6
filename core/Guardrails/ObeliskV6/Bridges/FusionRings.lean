import ObeliskV6.Bridges.FusionRings

/-! # Guard entries for `ObeliskV6.Bridges.FusionRings`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.FusionRings — `ObeliskV6/Bridges/FusionRings.lean` -/

/--
info: def ObeliskV6.Bridges.FusionRings.toRules : ObeliskV6.Fusion.FusionRing → Obelisk.Sandwich.FusionRules :=
fun (F : ObeliskV6.Fusion.FusionRing) => { rank := F.size - 1, N := F.N, dual := F.dual, unit_once := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionRings.toRules

/--
info: 'ObeliskV6.Bridges.FusionRings.sumBelow_eq_sumTo' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionRings.sumBelow_eq_sumTo

/--
info: ObeliskV6.Bridges.FusionRings.sumBelow_eq_sumTo (g : Nat → Nat) (m : Nat) :
  Obelisk.Sandwich.sumBelow g m = ObeliskV6.Fusion.sumTo g m
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionRings.sumBelow_eq_sumTo

/--
info: 'ObeliskV6.Bridges.FusionRings.pairingDim_eq_one_iff_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionRings.pairingDim_eq_one_iff_invertible

/--
info: ObeliskV6.Bridges.FusionRings.pairingDim_eq_one_iff_invertible (F : ObeliskV6.Fusion.FusionRing) {a : Nat}
  (ha : a < F.size) : (ObeliskV6.Bridges.FusionRings.toRules F).pairingDim a = 1 ↔ F.Invertible a
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionRings.pairingDim_eq_one_iff_invertible

/--
info: def ObeliskV6.Bridges.FusionRings.swapLabel : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 1 => 2
  | 2 => 1
  | a => a
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionRings.swapLabel

/--
info: 'ObeliskV6.Bridges.FusionRings.ising_two_encodings' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionRings.ising_two_encodings

/--
info: ObeliskV6.Bridges.FusionRings.ising_two_encodings (a : Nat) :
  a < 3 →
    ∀ (b : Nat),
      b < 3 →
        ∀ (c : Nat),
          c < 3 →
            Obelisk.Sandwich.ising.N a b c =
              ObeliskV6.Fusion.ising.N (ObeliskV6.Bridges.FusionRings.swapLabel a)
                (ObeliskV6.Bridges.FusionRings.swapLabel b) (ObeliskV6.Bridges.FusionRings.swapLabel c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionRings.ising_two_encodings
