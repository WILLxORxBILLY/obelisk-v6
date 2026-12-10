import Obelisk.Readings.Dynamics.MemoryCost

/-! # Guard entries for `Obelisk.Readings.Dynamics.MemoryCost`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.MemoryCost — `core/Obelisk/Readings/Dynamics/MemoryCost.lean` -/

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.turn : Rat → Rat × Rat → Rat × Rat :=
fun (r : Rat) (v : Rat × Rat) => (-r * v.snd, r * v.fst)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.turn

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.turns : Rat → Nat → Rat × Rat → Rat × Rat :=
fun (r : Rat) (x : Nat) (x_1 : Rat × Rat) =>
  Nat.brecOn (motive := fun (x : Nat) => Rat × Rat → Rat × Rat) x (Obelisk.Readings.Dynamics.MemoryCost.turns._f r) x_1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.turns

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.turnX : Rat → Rat → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (l r : Rat) (k : Nat) => Obelisk.Readings.Dynamics.sym2 (Obelisk.Readings.Dynamics.MemoryCost.turns r k (l, 0)).fst
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.turnX

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.turnX_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.turnX_indivisible

/--
info: Obelisk.Readings.Dynamics.MemoryCost.turnX_indivisible (l r : Rat) (hl : l ≠ 0) (hr : r ≠ 0) :
  Obelisk.Readings.Dynamics.Indivisible 2 (Obelisk.Readings.Dynamics.MemoryCost.turnX l r)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.turnX_indivisible

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.Holds : Nat → (Nat → Rat) → (Nat → Rat) → Rat × Rat → Prop :=
fun (n : Nat) (x z : Nat → Rat) (v : Rat × Rat) =>
  ∃ (w : Nat → Rat),
    (∀ (i : Nat), i < n → 0 ≤ w i) ∧
      Obelisk.sumTo n w = 1 ∧
        (Obelisk.sumTo n fun (i : Nat) => w i * x i) = v.fst ∧ (Obelisk.sumTo n fun (i : Nat) => w i * z i) = v.snd
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.Holds

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.TurnModel : Nat →
  Rat → Rat → (Nat → Rat) → (Nat → Rat) → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (n : Nat) (r l : Rat) (x z : Nat → Rat) (P : Obelisk.Readings.Dynamics.ChanceTable) =>
  Obelisk.Readings.Dynamics.Stochastic n P ∧
    (∀ (i : Nat), i < n → -1 ≤ x i ∧ x i ≤ 1 ∧ -1 ≤ z i ∧ z i ≤ 1) ∧
      (∀ (j : Nat),
          j < n →
            (Obelisk.sumTo n fun (i : Nat) => x i * P i j) = -r * z j ∧
              (Obelisk.sumTo n fun (i : Nat) => z i * P i j) = r * x j) ∧
        Obelisk.Readings.Dynamics.MemoryCost.Holds n x z (l, 0) ∧
          Obelisk.Readings.Dynamics.MemoryCost.Holds n x z (-l, 0) ∧
            Obelisk.Readings.Dynamics.MemoryCost.Holds n x z (0, l) ∧
              Obelisk.Readings.Dynamics.MemoryCost.Holds n x z (0, -l)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.TurnModel

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.model_tracks_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.model_tracks_three

/--
info: Obelisk.Readings.Dynamics.MemoryCost.model_tracks_three (r l : Rat) (x z : Nat → Rat)
  (P : Obelisk.Readings.Dynamics.ChanceTable) (h : Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 r l x z P)
  (p : Nat → Rat) :
  (Obelisk.sumTo 3 fun (i : Nat) => x i * Obelisk.Readings.Dynamics.stepV 3 P p i,
      Obelisk.sumTo 3 fun (i : Nat) => z i * Obelisk.Readings.Dynamics.stepV 3 P p i) =
    Obelisk.Readings.Dynamics.MemoryCost.turn r
      (Obelisk.sumTo 3 fun (j : Nat) => x j * p j, Obelisk.sumTo 3 fun (j : Nat) => z j * p j)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.model_tracks_three

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.det3 : Rat → Rat → Rat → Rat → Rat → Rat → Rat → Rat → Rat → Rat :=
fun (a b c d e f g h i : Rat) => a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.det3

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.diamond_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.diamond_nondegenerate

/--
info: Obelisk.Readings.Dynamics.MemoryCost.diamond_nondegenerate (x0 x1 x2 z0 z1 z2 l a0 a1 a2 b0 b1 b2 c0 c1 c2 : Rat)
  (ha : a0 + a1 + a2 = 1) (hax : x0 * a0 + x1 * a1 + x2 * a2 = l) (haz : z0 * a0 + z1 * a1 + z2 * a2 = 0)
  (hb : b0 + b1 + b2 = 1) (hbx : x0 * b0 + x1 * b1 + x2 * b2 = -l) (hbz : z0 * b0 + z1 * b1 + z2 * b2 = 0)
  (hc : c0 + c1 + c2 = 1) (hcx : x0 * c0 + x1 * c1 + x2 * c2 = 0) (hcz : z0 * c0 + z1 * c1 + z2 * c2 = l) :
  Obelisk.Readings.Dynamics.MemoryCost.det3 1 1 1 x0 x1 x2 z0 z1 z2 *
      Obelisk.Readings.Dynamics.MemoryCost.det3 a0 b0 c0 a1 b1 c1 a2 b2 c2 =
    -2 * l * l
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.diamond_nondegenerate

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.trace_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.trace_one

/--
info: Obelisk.Readings.Dynamics.MemoryCost.trace_one (p00 p01 p02 p10 p11 p12 p20 p21 p22 x0 x1 x2 z0 z1 z2 r : Rat)
  (c0 : p00 + p10 + p20 = 1) (c1 : p01 + p11 + p21 = 1) (c2 : p02 + p12 + p22 = 1)
  (gx0 : x0 * p00 + x1 * p10 + x2 * p20 = -r * z0) (gx1 : x0 * p01 + x1 * p11 + x2 * p21 = -r * z1)
  (gx2 : x0 * p02 + x1 * p12 + x2 * p22 = -r * z2) (gz0 : z0 * p00 + z1 * p10 + z2 * p20 = r * x0)
  (gz1 : z0 * p01 + z1 * p11 + z2 * p21 = r * x1) (gz2 : z0 * p02 + z1 * p12 + z2 * p22 = r * x2) :
  Obelisk.Readings.Dynamics.MemoryCost.det3 1 1 1 x0 x1 x2 z0 z1 z2 * (p00 + p11 + p22) =
    Obelisk.Readings.Dynamics.MemoryCost.det3 1 1 1 x0 x1 x2 z0 z1 z2
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.trace_one

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.trace_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.trace_sq

/--
info: Obelisk.Readings.Dynamics.MemoryCost.trace_sq (p00 p01 p02 p10 p11 p12 p20 p21 p22 x0 x1 x2 z0 z1 z2 r : Rat)
  (c0 : p00 + p10 + p20 = 1) (c1 : p01 + p11 + p21 = 1) (c2 : p02 + p12 + p22 = 1)
  (gx0 : x0 * p00 + x1 * p10 + x2 * p20 = -r * z0) (gx1 : x0 * p01 + x1 * p11 + x2 * p21 = -r * z1)
  (gx2 : x0 * p02 + x1 * p12 + x2 * p22 = -r * z2) (gz0 : z0 * p00 + z1 * p10 + z2 * p20 = r * x0)
  (gz1 : z0 * p01 + z1 * p11 + z2 * p21 = r * x1) (gz2 : z0 * p02 + z1 * p12 + z2 * p22 = r * x2) :
  Obelisk.Readings.Dynamics.MemoryCost.det3 1 1 1 x0 x1 x2 z0 z1 z2 *
      (p00 * p00 + p11 * p11 + p22 * p22 + 2 * (p01 * p10 + p02 * p20 + p12 * p21)) =
    Obelisk.Readings.Dynamics.MemoryCost.det3 1 1 1 x0 x1 x2 z0 z1 z2 * (1 - 2 * r * r)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.trace_sq

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.trace_sq_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.trace_sq_ge

/--
info: Obelisk.Readings.Dynamics.MemoryCost.trace_sq_ge (p00 p11 p22 p01 p10 p02 p20 p12 p21 r : Rat) (h0 : 0 ≤ p01 * p10)
  (h1 : 0 ≤ p02 * p20) (h2 : 0 ≤ p12 * p21) (t1 : p00 + p11 + p22 = 1)
  (t2 : p00 * p00 + p11 * p11 + p22 * p22 + 2 * (p01 * p10 + p02 * p20 + p12 * p21) = 1 - 2 * r * r) : 3 * (r * r) ≤ 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.trace_sq_ge

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.three_states_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.three_states_bound

/--
info: Obelisk.Readings.Dynamics.MemoryCost.three_states_bound (r l : Rat) (x z : Nat → Rat)
  (P : Obelisk.Readings.Dynamics.ChanceTable) (hl : l ≠ 0)
  (h : Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 r l x z P) : 3 * (r * r) ≤ 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.three_states_bound

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.triX : Nat → Rat :=
fun (i : Nat) => if i = 0 then -1 else if i = 1 then 1 else -1 / 3
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.triX

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.triZ : Nat → Rat :=
fun (i : Nat) => if i = 0 then -1 else if i = 1 then -1 / 3 else 1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.triZ

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.halfW : Nat → Nat → Rat :=
fun (i j : Nat) =>
  if j = 0 then if i = 0 then 1 / 4 else if i = 1 then 3 / 4 else 0
  else
    if j = 1 then if i = 0 then 0 else if i = 1 then 3 / 8 else 5 / 8
    else if i = 0 then 1 / 2 else if i = 1 then 1 / 8 else 3 / 8
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.halfW

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.centreW : Nat → Rat :=
fun (i : Nat) => if i = 0 then 1 / 4 else 3 / 8
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.centreW

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.triGate : Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (r : Rat) (i j : Nat) =>
  if i < 3 ∧ j < 3 then
    2 * r * Obelisk.Readings.Dynamics.MemoryCost.halfW i j +
      (1 - 2 * r) * Obelisk.Readings.Dynamics.MemoryCost.centreW i
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.triGate

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.three_states_suffice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.three_states_suffice

/--
info: Obelisk.Readings.Dynamics.MemoryCost.three_states_suffice (r : Rat) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
  Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 r (2 / 3) Obelisk.Readings.Dynamics.MemoryCost.triX
    Obelisk.Readings.Dynamics.MemoryCost.triZ (Obelisk.Readings.Dynamics.MemoryCost.triGate r)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.three_states_suffice

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.sqX : Nat → Rat :=
fun (i : Nat) => if i = 0 then 1 else if i = 2 then -1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.sqX

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.sqZ : Nat → Rat :=
fun (i : Nat) => if i = 1 then 1 else if i = 3 then -1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.sqZ

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.sqGate : Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (r : Rat) (i j : Nat) => if i < 4 ∧ j < 4 then (r * if i = (j + 1) % 4 then 1 else 0) + (1 - r) / 4 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.sqGate

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.sqW : Rat → Nat → Nat → Rat :=
fun (l : Rat) (k i : Nat) => (l * if i = k then 1 else 0) + (1 - l) / 4
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.sqW

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.four_states_suffice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.four_states_suffice

/--
info: Obelisk.Readings.Dynamics.MemoryCost.four_states_suffice (r l : Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl0 : 0 ≤ l)
  (hl1 : l ≤ 1) :
  Obelisk.Readings.Dynamics.MemoryCost.TurnModel 4 r l Obelisk.Readings.Dynamics.MemoryCost.sqX
    Obelisk.Readings.Dynamics.MemoryCost.sqZ (Obelisk.Readings.Dynamics.MemoryCost.sqGate r)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.four_states_suffice

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.w3 : Rat → Rat → Rat → Nat → Rat :=
fun (u v w : Rat) (i : Nat) => if i = 0 then u else if i = 1 then v else w
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.w3

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.cols3 : (Nat → Rat) →
  (Nat → Rat) → (Nat → Rat) → Obelisk.Readings.Dynamics.ChanceTable :=
fun (c0 c1 c2 : Nat → Rat) (i j : Nat) =>
  if i < 3 ∧ j < 3 then if j = 0 then c0 i else if j = 1 then c1 i else c2 i else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.cols3

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.isoX : Rat → Nat → Rat :=
fun (a : Rat) => Obelisk.Readings.Dynamics.MemoryCost.w3 0 (-a) a
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.isoX

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.isoZ : Nat → Rat :=
Obelisk.Readings.Dynamics.MemoryCost.w3 1 (-1 / 2) (-1 / 2)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.isoZ

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.narrowGate : Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (r : Rat) =>
  Obelisk.Readings.Dynamics.MemoryCost.cols3
    (Obelisk.Readings.Dynamics.MemoryCost.w3 (1 / 3) ((2 + 3 * r) / 6) ((2 - 3 * r) / 6))
    (Obelisk.Readings.Dynamics.MemoryCost.w3 ((1 - 2 * r) / 3) ((r + 4) / 12) ((7 * r + 4) / 12))
    (Obelisk.Readings.Dynamics.MemoryCost.w3 ((2 * r + 1) / 3) ((4 - 7 * r) / 12) ((4 - r) / 12))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.narrowGate

/--
info: def Obelisk.Readings.Dynamics.MemoryCost.wideGate : Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (r : Rat) =>
  Obelisk.Readings.Dynamics.MemoryCost.cols3
    (Obelisk.Readings.Dynamics.MemoryCost.w3 (1 / 3) ((3 * r * r + 1) / 3) ((1 - 3 * r * r) / 3))
    (Obelisk.Readings.Dynamics.MemoryCost.w3 0 ((1 - r * r) / 2) ((r * r + 1) / 2))
    (Obelisk.Readings.Dynamics.MemoryCost.w3 (2 / 3) ((1 - 3 * r * r) / 6) ((3 * r * r + 1) / 6))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.MemoryCost.wideGate

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.narrow_suffices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.narrow_suffices

/--
info: Obelisk.Readings.Dynamics.MemoryCost.narrow_suffices (r : Rat) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
  Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 r (1 / 2) (Obelisk.Readings.Dynamics.MemoryCost.isoX 1)
    Obelisk.Readings.Dynamics.MemoryCost.isoZ (Obelisk.Readings.Dynamics.MemoryCost.narrowGate r)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.narrow_suffices

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.wide_suffices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.wide_suffices

/--
info: Obelisk.Readings.Dynamics.MemoryCost.wide_suffices (r a : Rat) (ha : 2 * a * r = 1) (h1 : 1 / 2 ≤ r)
  (h2 : 3 * (r * r) ≤ 1) :
  Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 r (1 / 2) (Obelisk.Readings.Dynamics.MemoryCost.isoX a)
    Obelisk.Readings.Dynamics.MemoryCost.isoZ (Obelisk.Readings.Dynamics.MemoryCost.wideGate r)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.wide_suffices

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.three_states_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.three_states_iff

/--
info: Obelisk.Readings.Dynamics.MemoryCost.three_states_iff (r : Rat) (h0 : 0 ≤ r) :
  (∃ (x : Nat → Rat),
      ∃ (z : Nat → Rat),
        ∃ (P : Obelisk.Readings.Dynamics.ChanceTable),
          Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 r (1 / 2) x z P) ↔
    3 * (r * r) ≤ 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.three_states_iff

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.turnX_no_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.turnX_no_join

/--
info: Obelisk.Readings.Dynamics.MemoryCost.turnX_no_join (l r : Rat) (hl : l ≠ 0) (hr : r ≠ 0) :
  ¬Obelisk.Readings.Dynamics.DividesFrom 2 (Obelisk.Readings.Dynamics.MemoryCost.turnX l r 1)
      (Obelisk.Readings.Dynamics.MemoryCost.turnX l r 2)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.turnX_no_join

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.turnX_not_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.turnX_not_chain

/--
info: Obelisk.Readings.Dynamics.MemoryCost.turnX_not_chain (l r : Rat) (hl : l ≠ 0) (hr : r ≠ 0) :
  ¬∃ (P : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Stochastic 2 P ∧
        ∀ (k : Nat),
          Obelisk.Readings.Dynamics.TEq 2 (Obelisk.Readings.Dynamics.MemoryCost.turnX l r k)
            (Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.iter 2 P k)
              (Obelisk.Readings.Dynamics.MemoryCost.turnX l r 0))
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.turnX_not_chain

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.two_states_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.two_states_fail

/--
info: Obelisk.Readings.Dynamics.MemoryCost.two_states_fail (r l : Rat) (hl : l ≠ 0) (x z : Nat → Rat)
  (P : Obelisk.Readings.Dynamics.ChanceTable) : ¬Obelisk.Readings.Dynamics.MemoryCost.TurnModel 2 r l x z P
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.two_states_fail

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility_at_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility_at_half

/--
info: Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility_at_half :
  Obelisk.Readings.Dynamics.Indivisible 2 (Obelisk.Readings.Dynamics.MemoryCost.turnX (2 / 3) (1 / 2)) ∧
    (∀ (x z : Nat → Rat) (P : Obelisk.Readings.Dynamics.ChanceTable),
        ¬Obelisk.Readings.Dynamics.MemoryCost.TurnModel 2 (1 / 2) (2 / 3) x z P) ∧
      Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 (1 / 2) (2 / 3) Obelisk.Readings.Dynamics.MemoryCost.triX
        Obelisk.Readings.Dynamics.MemoryCost.triZ (Obelisk.Readings.Dynamics.MemoryCost.triGate (1 / 2))
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility_at_half

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.cost_exceeds_indivisibility_at_three_quarters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.cost_exceeds_indivisibility_at_three_quarters

/--
info: Obelisk.Readings.Dynamics.MemoryCost.cost_exceeds_indivisibility_at_three_quarters :
  Obelisk.Readings.Dynamics.Indivisible 2 (Obelisk.Readings.Dynamics.MemoryCost.turnX (2 / 3) (3 / 4)) ∧
    (∀ (x z : Nat → Rat) (P : Obelisk.Readings.Dynamics.ChanceTable),
        ¬Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 (3 / 4) (2 / 3) x z P) ∧
      Obelisk.Readings.Dynamics.MemoryCost.TurnModel 4 (3 / 4) (2 / 3) Obelisk.Readings.Dynamics.MemoryCost.sqX
        Obelisk.Readings.Dynamics.MemoryCost.sqZ (Obelisk.Readings.Dynamics.MemoryCost.sqGate (3 / 4))
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.cost_exceeds_indivisibility_at_three_quarters

/--
info: 'Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility

/--
info: Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility (r : Rat) (h0 : 0 < r) :
  Obelisk.Readings.Dynamics.Indivisible 2 (Obelisk.Readings.Dynamics.MemoryCost.turnX (1 / 2) r) ∧
    (¬∃ (x : Nat → Rat),
          ∃ (z : Nat → Rat),
            ∃ (P : Obelisk.Readings.Dynamics.ChanceTable),
              Obelisk.Readings.Dynamics.MemoryCost.TurnModel 2 r (1 / 2) x z P) ∧
      ((∃ (x : Nat → Rat),
          ∃ (z : Nat → Rat),
            ∃ (P : Obelisk.Readings.Dynamics.ChanceTable),
              Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 r (1 / 2) x z P) ↔
        3 * (r * r) ≤ 1)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.MemoryCost.cost_is_indivisibility
