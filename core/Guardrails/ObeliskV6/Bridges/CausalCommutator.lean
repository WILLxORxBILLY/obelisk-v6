import ObeliskV6.Bridges.CausalCommutator

/-! # Guard entries for `ObeliskV6.Bridges.CausalCommutator`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.CausalCommutator — `core/ObeliskV6/Bridges/CausalCommutator.lean` -/

/--
info: 'ObeliskV6.Bridges.CausalCommutator.in_F_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.in_F_iff

/--
info: ObeliskV6.Bridges.CausalCommutator.in_F_iff (e1 e2 : Rat) : ¬(0 < e1 ∧ 0 < e2 ∨ e1 < 0 ∧ e2 < 0) ↔ e1 * e2 ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.in_F_iff

/--
info: 'ObeliskV6.Bridges.CausalCommutator.lagrangian_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.lagrangian_one

/--
info: ObeliskV6.Bridges.CausalCommutator.lagrangian_one (a b : Rat) :
  ObeliskV6.Cited.CausalFermion.lagrangian 1 [a, b] = (a - b) * (a - b) / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.lagrangian_one

/--
info: def ObeliskV6.Bridges.CausalCommutator.det : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a * M.d - M.b * M.c
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.det

/--
info: def ObeliskV6.Bridges.CausalCommutator.tr : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a + M.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.tr

/--
info: def ObeliskV6.Bridges.CausalCommutator.adj : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => { a := M.d, b := -M.b, c := -M.c, d := M.a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.adj

/--
info: def ObeliskV6.Bridges.CausalCommutator.Jm : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := -1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.Jm

/--
info: def ObeliskV6.Bridges.CausalCommutator.sym : Rat → Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (x h z : Rat) => { a := x, b := h, c := h, d := z }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.sym

/--
info: def ObeliskV6.Bridges.CausalCommutator.comm : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := (M.mul N).a - (N.mul M).a, b := (M.mul N).b - (N.mul M).b, c := (M.mul N).c - (N.mul M).c,
    d := (M.mul N).d - (N.mul M).d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.comm

/--
info: def ObeliskV6.Bridges.CausalCommutator.q : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (C : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => -ObeliskV6.Bridges.CausalCommutator.det C
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.q

/--
info: 'ObeliskV6.Bridges.CausalCommutator.bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.bridge

/--
info: ObeliskV6.Bridges.CausalCommutator.bridge (x1 h1 z1 x2 h2 z2 : Rat) :
  ObeliskV6.Bridges.CausalCommutator.tr
        ((ObeliskV6.Bridges.CausalCommutator.Jm.mul (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1)).mul
          (ObeliskV6.Bridges.CausalCommutator.Jm.mul (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2))) =
      -ObeliskV6.Bridges.CausalCommutator.tr
          ((ObeliskV6.Bridges.CausalCommutator.adj (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1)).mul
            (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2)) ∧
    ObeliskV6.Bridges.CausalCommutator.det
          ((ObeliskV6.Bridges.CausalCommutator.adj (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1)).mul
            (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2)) =
        ObeliskV6.Bridges.CausalCommutator.det (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1) *
          ObeliskV6.Bridges.CausalCommutator.det (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2) ∧
      ObeliskV6.Bridges.CausalCommutator.q
          (ObeliskV6.Bridges.CausalCommutator.comm
            (ObeliskV6.Bridges.CausalCommutator.Jm.mul (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1))
            (ObeliskV6.Bridges.CausalCommutator.Jm.mul (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2))) =
        ObeliskV6.Bridges.CausalCommutator.tr
              ((ObeliskV6.Bridges.CausalCommutator.adj (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1)).mul
                (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2)) *
            ObeliskV6.Bridges.CausalCommutator.tr
              ((ObeliskV6.Bridges.CausalCommutator.adj (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1)).mul
                (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2)) -
          4 *
            ObeliskV6.Bridges.CausalCommutator.det
              ((ObeliskV6.Bridges.CausalCommutator.adj (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1)).mul
                (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2))
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.bridge

/--
info: 'ObeliskV6.Bridges.CausalCommutator.lagrangian_same_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.lagrangian_same_sign

/--
info: ObeliskV6.Bridges.CausalCommutator.lagrangian_same_sign (a b t d : Rat) (hs : a + b = t ∨ a + b = -t) (hp : a * b = d) :
  ObeliskV6.Cited.CausalFermion.lagrangian 1 [a, b] = (t * t - 4 * d) / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.lagrangian_same_sign

/--
info: 'ObeliskV6.Bridges.CausalCommutator.lagrangian_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.lagrangian_conjugate

/--
info: ObeliskV6.Bridges.CausalCommutator.lagrangian_conjugate (a : Rat) :
  ObeliskV6.Cited.CausalFermion.lagrangian 1 [a, a] = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.lagrangian_conjugate

/--
info: def ObeliskV6.Bridges.CausalCommutator.lagrangianOf : Rat → Rat → Rat :=
fun (t d : Rat) => if 0 < t * t - 4 * d then (t * t - 4 * d) / 2 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.lagrangianOf

/--
info: 'ObeliskV6.Bridges.CausalCommutator.lagrangian_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.lagrangian_commutator

/--
info: ObeliskV6.Bridges.CausalCommutator.lagrangian_commutator (x1 h1 z1 x2 h2 z2 : Rat) :
  have Mx :=
    (ObeliskV6.Bridges.CausalCommutator.adj (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1)).mul
      (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2);
  ObeliskV6.Bridges.CausalCommutator.lagrangianOf (ObeliskV6.Bridges.CausalCommutator.tr Mx)
      (ObeliskV6.Bridges.CausalCommutator.det Mx) =
    if
        0 <
          ObeliskV6.Bridges.CausalCommutator.q
            (ObeliskV6.Bridges.CausalCommutator.comm
              (ObeliskV6.Bridges.CausalCommutator.Jm.mul (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1))
              (ObeliskV6.Bridges.CausalCommutator.Jm.mul (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2))) then
      ObeliskV6.Bridges.CausalCommutator.q
          (ObeliskV6.Bridges.CausalCommutator.comm
            (ObeliskV6.Bridges.CausalCommutator.Jm.mul (ObeliskV6.Bridges.CausalCommutator.sym x1 h1 z1))
            (ObeliskV6.Bridges.CausalCommutator.Jm.mul (ObeliskV6.Bridges.CausalCommutator.sym x2 h2 z2))) /
        2
    else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.lagrangian_commutator

/--
info: 'ObeliskV6.Bridges.CausalCommutator.involution_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.involution_q

/--
info: ObeliskV6.Bridges.CausalCommutator.involution_q (a b c a' b' c' : Rat) (hA : a * a + b * c = 1)
  (hB : a' * a' + b' * c' = 1) :
  ObeliskV6.Bridges.CausalCommutator.q
      (ObeliskV6.Bridges.CausalCommutator.comm { a := a, b := b, c := c, d := -a }
        { a := a', b := b', c := c', d := -a' }) =
    4 *
      (ObeliskV6.Bridges.CausalCommutator.tr
              ({ a := a, b := b, c := c, d := -a }.mul { a := a', b := b', c := c', d := -a' }) /
            2 *
          (ObeliskV6.Bridges.CausalCommutator.tr
              ({ a := a, b := b, c := c, d := -a }.mul { a := a', b := b', c := c', d := -a' }) /
            2) -
        1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.involution_q

/--
info: 'ObeliskV6.Bridges.CausalCommutator.collision_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.collision_form

/--
info: ObeliskV6.Bridges.CausalCommutator.collision_form (a b : Rat) (hW : a + b ≠ 0) :
  ObeliskV6.Cited.CausalFermion.lagrangian 1 [a, b] / ((a + b) * (a + b)) =
    (a * a + b * b) / ((a + b) * (a + b)) - 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.collision_form

/--
info: def ObeliskV6.Bridges.CausalCommutator.reflOneMinusK : Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (k : Rat) => { a := (1 - k) / (1 + k), b := 2 * k / (1 + k), c := 2 / (1 + k), d := (k - 1) / (1 + k) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.reflOneMinusK

/--
info: def ObeliskV6.Bridges.CausalCommutator.Zr : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.Zr

/--
info: def ObeliskV6.Bridges.CausalCommutator.reflInfOne : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := -2, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.reflInfOne

/--
info: def ObeliskV6.Bridges.CausalCommutator.reflZeroMinusK : Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (k : Rat) => { a := 1, b := 0, c := -2 / k, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.reflZeroMinusK

/--
info: def ObeliskV6.Bridges.CausalCommutator.reflInfMinusK : Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (k : Rat) => { a := 1, b := 2 * k, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.reflInfMinusK

/--
info: def ObeliskV6.Bridges.CausalCommutator.reflZeroOne : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 2, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.reflZeroOne

/--
info: 'ObeliskV6.Bridges.CausalCommutator.four_port_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.four_port_g

/--
info: ObeliskV6.Bridges.CausalCommutator.four_port_g (k : Rat) (hk : 0 < k) :
  ObeliskV6.Bridges.CausalCommutator.tr
          (ObeliskV6.Bridges.CausalCommutator.Zr.mul (ObeliskV6.Bridges.CausalCommutator.reflOneMinusK k)) /
        2 =
      (1 - k) / (1 + k) ∧
    ObeliskV6.Bridges.CausalCommutator.tr
            (ObeliskV6.Bridges.CausalCommutator.reflInfOne.mul (ObeliskV6.Bridges.CausalCommutator.reflZeroMinusK k)) /
          2 =
        1 + 2 / k ∧
      ObeliskV6.Bridges.CausalCommutator.tr
              ((ObeliskV6.Bridges.CausalCommutator.reflInfMinusK k).mul
                ObeliskV6.Bridges.CausalCommutator.reflZeroOne) /
            2 =
          1 + 2 * k ∧
        (1 + 2 / k - 1) * (1 + 2 * k - 1) = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.four_port_g

/--
info: 'ObeliskV6.Bridges.CausalCommutator.inv_pos'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.inv_pos'

/--
info: ObeliskV6.Bridges.CausalCommutator.inv_pos' (k : Rat) (hk : 0 < k) : 0 < 1 / k
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.inv_pos'

/--
info: 'ObeliskV6.Bridges.CausalCommutator.sq_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.sq_nonneg'

/--
info: ObeliskV6.Bridges.CausalCommutator.sq_nonneg' (x : Rat) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.sq_nonneg'

/--
info: def ObeliskV6.Bridges.CausalCommutator.act : Rat → Rat :=
fun (g : Rat) => if 0 < g * g - 1 then 2 * (g * g - 1) else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.CausalCommutator.act

/--
info: 'ObeliskV6.Bridges.CausalCommutator.four_port_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.four_port_action

/--
info: ObeliskV6.Bridges.CausalCommutator.four_port_action (k : Rat) (hk : 0 < k) :
  ObeliskV6.Bridges.CausalCommutator.act ((1 - k) / (1 + k)) + ObeliskV6.Bridges.CausalCommutator.act (1 + 2 / k) +
      ObeliskV6.Bridges.CausalCommutator.act (1 + 2 * k) =
    8 * (k + 1 / k + k * k + 1 / k * (1 / k))
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.four_port_action

/--
info: 'ObeliskV6.Bridges.CausalCommutator.action_min_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.action_min_iff

/--
info: ObeliskV6.Bridges.CausalCommutator.action_min_iff (k : Rat) (hk : 0 < k) :
  32 ≤ 8 * (k + 1 / k + k * k + 1 / k * (1 / k)) ∧ (8 * (k + 1 / k + k * k + 1 / k * (1 / k)) = 32 ↔ k = 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.action_min_iff

/--
info: 'ObeliskV6.Bridges.CausalCommutator.lightlike_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.lightlike_empty

/--
info: ObeliskV6.Bridges.CausalCommutator.lightlike_empty (t d : Rat) (_hd : 0 < d) : t * t - 4 * d < 0 ∨ 0 ≤ t * t - 4 * d
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.lightlike_empty

/--
info: 'ObeliskV6.Bridges.CausalCommutator.border_is_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.CausalCommutator.border_is_shared

/--
info: ObeliskV6.Bridges.CausalCommutator.border_is_shared (a b c a' b' c' : Rat) (hA : a * a + b * c = 1)
  (hB : a' * a' + b' * c' = 1)
  (h :
    ObeliskV6.Bridges.CausalCommutator.q
        (ObeliskV6.Bridges.CausalCommutator.comm { a := a, b := b, c := c, d := -a }
          { a := a', b := b', c := c', d := -a' }) =
      0) :
  ObeliskV6.Bridges.CausalCommutator.tr
          ({ a := a, b := b, c := c, d := -a }.mul { a := a', b := b', c := c', d := -a' }) /
        2 *
      (ObeliskV6.Bridges.CausalCommutator.tr
          ({ a := a, b := b, c := c, d := -a }.mul { a := a', b := b', c := c', d := -a' }) /
        2) =
    1
-/
#guard_msgs in
#check ObeliskV6.Bridges.CausalCommutator.border_is_shared
