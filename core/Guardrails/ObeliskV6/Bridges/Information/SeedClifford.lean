import ObeliskV6.Bridges.Information.SeedClifford

/-! # Guard entries for `ObeliskV6.Bridges.Information.SeedClifford`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.SeedClifford — `core/ObeliskV6/Bridges/Information/SeedClifford.lean` -/

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.ma' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.ma

/--
info: ObeliskV6.Bridges.Information.SeedClifford.ma {R : Type} [Lean.Grind.Ring R] (a b c : R) : a * b * c = a * (b * c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.ma

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.seed

/--
info: ObeliskV6.Bridges.Information.SeedClifford.seed {R : Type} [Lean.Grind.Ring R] (P Q V : R) (h : P + Q = 1)
  (hP : P * V * P = 0) (hQ : Q * V * Q = 0) : (P - Q) * V + V * (P - Q) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.seed

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.balance

/--
info: ObeliskV6.Bridges.Information.SeedClifford.balance {R : Type} [Lean.Grind.Ring R] (P Q V : R) (h : P + Q = 1)
  (hV : V * V = 1) (two : ∀ (x y : R), x + x = y + y → x = y) (hac : (P - Q) * V + V * (P - Q) = 0) : V * P * V = Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.balance

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.spread

/--
info: ObeliskV6.Bridges.Information.SeedClifford.spread {R : Type} [Lean.Grind.Ring R] (P Q V W : R) (h : P + Q = 1)
  (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0) (hV : V * V = 1) (hbal : V * P * V = Q)
  (fin : ∀ (x y : R), Q * x * Q = x → Q * y * Q = y → y * x = Q → x * y = Q) (hW : W * W = 1) (hPW : P * W * P = 0) :
  Q * W * Q = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.spread

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.one_bit_clifford' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.one_bit_clifford

/--
info: ObeliskV6.Bridges.Information.SeedClifford.one_bit_clifford {R : Type} [Lean.Grind.Ring R] (n : Nat) (U P Q : Nat → R)
  (hsum : ∀ (i : Nat), P i + Q i = 1) (hPP : ∀ (i : Nat), P i * P i = P i) (hQQ : ∀ (i : Nat), Q i * Q i = Q i)
  (hPQ : ∀ (i : Nat), P i * Q i = 0) (hQP : ∀ (i : Nat), Q i * P i = 0) (hU : ∀ (i : Nat), U i = P i - Q i)
  (hinv : ∀ (i : Nat), U i * U i = 1)
  (fin : ∀ (i : Nat) (x y : R), Q i * x * Q i = x → Q i * y * Q i = y → y * x = Q i → x * y = Q i)
  (two : ∀ (x y : R), x + x = y + y → x = y) (plus : ∀ (i j : Nat), i < j → j < n → P i * U j * P i = 0)
  (seedQ : Q 0 * U 1 * Q 0 = 0) (hn : 2 ≤ n) (i j : Nat) : i < j → j < n → U i * U j + U j * U i = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.one_bit_clifford

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.all_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.all_balanced

/--
info: ObeliskV6.Bridges.Information.SeedClifford.all_balanced {R : Type} [Lean.Grind.Ring R] (n : Nat) (U P Q : Nat → R)
  (hsum : ∀ (i : Nat), P i + Q i = 1) (hU : ∀ (i : Nat), U i = P i - Q i) (hinv : ∀ (i : Nat), U i * U i = 1)
  (two : ∀ (x y : R), x + x = y + y → x = y) (ac : ∀ (i j : Nat), i < j → j < n → U i * U j + U j * U i = 0)
  (hn : 2 ≤ n) : U 1 * P 0 * U 1 = Q 0 ∧ ∀ (i : Nat), 0 < i → i < n → U 0 * P i * U 0 = Q i
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.all_balanced

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.lsum : {R : Type} → [Lean.Grind.Ring R] → List (R × R) → R :=
fun {R : Type} [Lean.Grind.Ring R] (x : List (R × R)) =>
  List.brecOn x ObeliskV6.Bridges.Information.SeedClifford.lsum._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.lsum

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.csq : {R : Type} → [Lean.Grind.Ring R] → List (R × R) → R :=
fun {R : Type} [Lean.Grind.Ring R] (x : List (R × R)) => List.brecOn x ObeliskV6.Bridges.Information.SeedClifford.csq._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.csq

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.anticomm_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.anticomm_sum

/--
info: ObeliskV6.Bridges.Information.SeedClifford.anticomm_sum {R : Type} [Lean.Grind.Ring R] (u : R) (l : List (R × R))
  (hc : ∀ (p : R × R), p ∈ l → ∀ (x : R), p.fst * x = x * p.fst)
  (ha : ∀ (p : R × R), p ∈ l → u * p.snd + p.snd * u = 0) :
  u * ObeliskV6.Bridges.Information.SeedClifford.lsum l + ObeliskV6.Bridges.Information.SeedClifford.lsum l * u = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.anticomm_sum

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.square_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.square_law

/--
info: ObeliskV6.Bridges.Information.SeedClifford.square_law {R : Type} [Lean.Grind.Ring R] (l : List (R × R))
  (hc : ∀ (p : R × R), p ∈ l → ∀ (x : R), p.fst * x = x * p.fst) (hu : ∀ (p : R × R), p ∈ l → p.snd * p.snd = 1)
  (hpair : List.Pairwise (fun (p q : R × R) => p.snd * q.snd + q.snd * p.snd = 0) l) :
  ObeliskV6.Bridges.Information.SeedClifford.lsum l * ObeliskV6.Bridges.Information.SeedClifford.lsum l =
    ObeliskV6.Bridges.Information.SeedClifford.csq l
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.square_law

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.mul3 : (Nat → Nat → Int) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (A B : Nat → Nat → Int) (r c : Nat) => A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.mul3

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.eq3 : (Nat → Nat → Int) → (Nat → Nat → Int) → Bool :=
fun (A B : Nat → Nat → Int) => [0, 1, 2].all fun (r : Nat) => [0, 1, 2].all fun (c : Nat) => A r c == B r c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.eq3

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.U3 : Nat → Nat → Int :=
fun (r c : Nat) => if r = c then if r = 0 then 1 else -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.U3

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.V3 : Nat → Nat → Int :=
fun (r c : Nat) => if r = 0 ∧ c = 1 ∨ r = 1 ∧ c = 0 then 1 else if r = 2 ∧ c = 2 then -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.V3

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.P3 : Nat → Nat → Int :=
fun (r c : Nat) => if r = c ∧ r = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.P3

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.Q3 : Nat → Nat → Int :=
fun (r c : Nat) => if r = c ∧ r ≠ 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.Q3

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.I3 : Nat → Nat → Int :=
fun (r c : Nat) => if r = c then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.I3

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.Z3 : Nat → Nat → Int :=
fun (x x_1 : Nat) => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.Z3

/--
info: def ObeliskV6.Bridges.Information.SeedClifford.anti : (Nat → Nat → Int) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (A B : Nat → Nat → Int) (r c : Nat) =>
  ObeliskV6.Bridges.Information.SeedClifford.mul3 A B r c + ObeliskV6.Bridges.Information.SeedClifford.mul3 B A r c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.SeedClifford.anti

/--
info: 'ObeliskV6.Bridges.Information.SeedClifford.untested_sector_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.SeedClifford.untested_sector_witness

/--
info: ObeliskV6.Bridges.Information.SeedClifford.untested_sector_witness :
  ObeliskV6.Bridges.Information.SeedClifford.eq3
        (ObeliskV6.Bridges.Information.SeedClifford.mul3 ObeliskV6.Bridges.Information.SeedClifford.V3
          ObeliskV6.Bridges.Information.SeedClifford.V3)
        ObeliskV6.Bridges.Information.SeedClifford.I3 =
      true ∧
    ObeliskV6.Bridges.Information.SeedClifford.eq3
          (ObeliskV6.Bridges.Information.SeedClifford.mul3
            (ObeliskV6.Bridges.Information.SeedClifford.mul3 ObeliskV6.Bridges.Information.SeedClifford.P3
              ObeliskV6.Bridges.Information.SeedClifford.V3)
            ObeliskV6.Bridges.Information.SeedClifford.P3)
          ObeliskV6.Bridges.Information.SeedClifford.Z3 =
        true ∧
      ObeliskV6.Bridges.Information.SeedClifford.eq3
            (ObeliskV6.Bridges.Information.SeedClifford.mul3
              (ObeliskV6.Bridges.Information.SeedClifford.mul3 ObeliskV6.Bridges.Information.SeedClifford.Q3
                ObeliskV6.Bridges.Information.SeedClifford.V3)
              ObeliskV6.Bridges.Information.SeedClifford.Q3)
            ObeliskV6.Bridges.Information.SeedClifford.Z3 =
          false ∧
        ObeliskV6.Bridges.Information.SeedClifford.anti ObeliskV6.Bridges.Information.SeedClifford.U3
              ObeliskV6.Bridges.Information.SeedClifford.V3 0 0 =
            0 ∧
          ObeliskV6.Bridges.Information.SeedClifford.anti ObeliskV6.Bridges.Information.SeedClifford.U3
                ObeliskV6.Bridges.Information.SeedClifford.V3 2 2 =
              2 ∧
            (List.map (fun (i : Nat) => ObeliskV6.Bridges.Information.SeedClifford.P3 i i) [0, 1, 2]).sum = 1 ∧
              (List.map (fun (i : Nat) => ObeliskV6.Bridges.Information.SeedClifford.Q3 i i) [0, 1, 2]).sum = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.SeedClifford.untested_sector_witness
