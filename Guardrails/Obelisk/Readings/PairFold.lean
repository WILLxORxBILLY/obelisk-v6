import Obelisk.Readings.PairFold

/-! # Guard entries for `Obelisk.Readings.PairFold`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/PairFold.lean` -/

/--
info: def Obelisk.PairFold.nb : Nat → (Nat → Rat) → Nat → Rat :=
fun (n : Nat) (g : Nat → Rat) (i : Nat) =>
  (if i + 1 < n then g (i + 1) - g i else 0) + if 0 < i then g (i - 1) - g i else 0
-/
#guard_msgs in
#print Obelisk.PairFold.nb

/--
info: def Obelisk.PairFold.prodL : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (m : Nat → Nat → Rat) (i j : Nat) =>
  Obelisk.PairFold.nb n (fun (a : Nat) => m a j) i + Obelisk.PairFold.nb n (fun (b : Nat) => m i b) j
-/
#guard_msgs in
#print Obelisk.PairFold.prodL

/--
info: def Obelisk.PairFold.fold : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (m : Nat → Nat → Rat) (i j : Nat) => if i = j then m i i else m i j + m j i
-/
#guard_msgs in
#print Obelisk.PairFold.fold

/--
info: def Obelisk.PairFold.temp : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (M : Nat → Nat → Rat) (i j : Nat) => if i = j then 2 * M i i else M i j
-/
#guard_msgs in
#print Obelisk.PairFold.temp

/--
info: def Obelisk.PairFold.sealedL : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (M : Nat → Nat → Rat) (i j : Nat) =>
  (((if 0 < i then Obelisk.PairFold.temp M (i - 1) j - Obelisk.PairFold.temp M i j else 0) +
        if i < j then Obelisk.PairFold.temp M (i + 1) j - Obelisk.PairFold.temp M i j else 0) +
      if j + 1 < n then Obelisk.PairFold.temp M i (j + 1) - Obelisk.PairFold.temp M i j else 0) +
    if i < j then Obelisk.PairFold.temp M i (j - 1) - Obelisk.PairFold.temp M i j else 0
-/
#guard_msgs in
#print Obelisk.PairFold.sealedL

/--
info: 'Obelisk.PairFold.fold_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PairFold.fold_intertwines

/--
info: Obelisk.PairFold.fold_intertwines (n : Nat) (m : Nat → Nat → Rat) (i j : Nat) (hij : i ≤ j) (hj : j < n) :
  Obelisk.PairFold.sealedL n (Obelisk.PairFold.fold m) i j = Obelisk.PairFold.fold (Obelisk.PairFold.prodL n m) i j
-/
#guard_msgs in
#check Obelisk.PairFold.fold_intertwines

/--
info: 'Obelisk.PairFold.contact_sectors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PairFold.contact_sectors

/--
info: Obelisk.PairFold.contact_sectors (lam kap fE fI : Rat) :
  have jE := lam * fE + kap * (fE - fI);
  have jI := lam * fI + kap * (fI - fE);
  jE + jI = lam * (fE + fI) ∧ jE - jI = (lam + 2 * kap) * (fE - fI)
-/
#guard_msgs in
#check Obelisk.PairFold.contact_sectors

/--
info: 'Obelisk.PairFold.squared_departure_monge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PairFold.squared_departure_monge

/--
info: Obelisk.PairFold.squared_departure_monge (a1 a2 b1 b2 : Rat) :
  (b2 - a1) ^ 2 + (b1 - a2) ^ 2 - ((b1 - a1) ^ 2 + (b2 - a2) ^ 2) = 2 * (a2 - a1) * (b2 - b1)
-/
#guard_msgs in
#check Obelisk.PairFold.squared_departure_monge

/--
info: 'Obelisk.PairFold.quadratic_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PairFold.quadratic_split

/--
info: Obelisk.PairFold.quadratic_split (x y : Rat) :
  x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 ∧ y ^ 2 - x ^ 2 = (y - x) * (y + x) ∧ (y - x) ^ 2 = x ^ 2 + y ^ 2 - 2 * (x * y)
-/
#guard_msgs in
#check Obelisk.PairFold.quadratic_split
