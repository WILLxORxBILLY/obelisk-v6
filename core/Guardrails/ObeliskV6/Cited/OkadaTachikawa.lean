import ObeliskV6.Cited.OkadaTachikawa

/-! # Guard entries for `ObeliskV6.Cited.OkadaTachikawa`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.OkadaTachikawa — `ObeliskV6/Cited/OkadaTachikawa.lean` -/

/--
info: def ObeliskV6.Cited.OkadaTachikawa.Xop : Nat → Nat → Nat → Int :=
fun (j s' s : Nat) => if s' = s ^^^ 2 ^ j then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Cited.OkadaTachikawa.Xop

/--
info: def ObeliskV6.Cited.OkadaTachikawa.Zop : Nat → Nat → Nat → Int :=
fun (j s' s : Nat) => if s' = s then 1 - 2 * (↑(ObeliskV6.Fusion.KramersWannier.bit s j) : Int) else 0
-/
#guard_msgs in
#print ObeliskV6.Cited.OkadaTachikawa.Zop

/--
info: def ObeliskV6.Cited.OkadaTachikawa.ZZ : Nat → Nat → Nat → Nat → Int :=
fun (a b s' s : Nat) =>
  if s' = s then
    (1 - 2 * (↑(ObeliskV6.Fusion.KramersWannier.bit s a) : Int)) *
      (1 - 2 * (↑(ObeliskV6.Fusion.KramersWannier.bit s b) : Int))
  else 0
-/
#guard_msgs in
#print ObeliskV6.Cited.OkadaTachikawa.ZZ

/--
info: def ObeliskV6.Cited.OkadaTachikawa.LocalAction : Nat → Prop :=
fun (N : Nat) =>
  ∀ (j : Nat),
    j < N →
      ObeliskV6.Fusion.KramersWannier.allEq (2 ^ N)
            (ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Fusion.KramersWannier.D N)
              (ObeliskV6.Cited.OkadaTachikawa.Xop j))
            (ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Cited.OkadaTachikawa.ZZ ((j + N - 1) % N) j)
              (ObeliskV6.Fusion.KramersWannier.D N)) =
          true ∧
        ObeliskV6.Fusion.KramersWannier.allEq (2 ^ N)
            (ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Fusion.KramersWannier.D N)
              (ObeliskV6.Cited.OkadaTachikawa.ZZ j ((j + 1) % N)))
            (ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Cited.OkadaTachikawa.Xop j)
              (ObeliskV6.Fusion.KramersWannier.D N)) =
          true
-/
#guard_msgs in
#print ObeliskV6.Cited.OkadaTachikawa.LocalAction
