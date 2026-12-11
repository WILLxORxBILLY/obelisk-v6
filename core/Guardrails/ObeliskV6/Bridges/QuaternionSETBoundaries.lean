import ObeliskV6.Bridges.QuaternionSETBoundaries

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionSETBoundaries`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionSETBoundaries — `core/ObeliskV6/Bridges/QuaternionSETBoundaries.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionSETBoundaries.eta : Fin 4 →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (e : Fin 4) (g h : ObeliskV6.Bridges.QuaternionClass.Q) =>
  match (↑e : Nat) with
  | 0 => 0
  | 1 => ObeliskV6.Bridges.QuaternionClass.x g * ObeliskV6.Bridges.QuaternionClass.x h
  | 2 => ObeliskV6.Bridges.QuaternionClass.x g * ObeliskV6.Bridges.QuaternionClass.y h
  | x => ObeliskV6.Bridges.QuaternionClass.y g * ObeliskV6.Bridges.QuaternionClass.y h
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSETBoundaries.eta

/--
info: 'ObeliskV6.Bridges.QuaternionSETBoundaries.eta_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSETBoundaries.eta_cocycle

/--
info: ObeliskV6.Bridges.QuaternionSETBoundaries.eta_cocycle (e : Fin 4) (g h k : ObeliskV6.Bridges.QuaternionClass.Q) :
  (ObeliskV6.Bridges.QuaternionSETBoundaries.eta e h k +
            ObeliskV6.Bridges.QuaternionSETBoundaries.eta e (ObeliskV6.Bridges.QuaternionClass.mul g h) k +
          ObeliskV6.Bridges.QuaternionSETBoundaries.eta e g (ObeliskV6.Bridges.QuaternionClass.mul h k) +
        ObeliskV6.Bridges.QuaternionSETBoundaries.eta e g h) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSETBoundaries.eta_cocycle

/--
info: def ObeliskV6.Bridges.QuaternionSETBoundaries.sbit : ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => (↑g : Nat) / 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSETBoundaries.sbit

/--
info: 'ObeliskV6.Bridges.QuaternionSETBoundaries.eta_blind' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSETBoundaries.eta_blind

/--
info: ObeliskV6.Bridges.QuaternionSETBoundaries.eta_blind (e : Fin 4) :
  ([ObeliskV6.Bridges.QuaternionClass.ci, ObeliskV6.Bridges.QuaternionClass.cj,
          ObeliskV6.Bridges.QuaternionClass.ck].all
      fun (M : ObeliskV6.Bridges.QuaternionClass.Q → Bool) =>
      [0, 1].any fun (b : Nat) =>
        (List.finRange 8).all fun (g : Fin 8) =>
          (List.finRange 8).all fun (h : Fin 8) =>
            !(M g && M h) ||
              (ObeliskV6.Bridges.QuaternionSETBoundaries.eta e g h +
                        b * ObeliskV6.Bridges.QuaternionSETBoundaries.sbit h +
                      b * ObeliskV6.Bridges.QuaternionSETBoundaries.sbit (ObeliskV6.Bridges.QuaternionClass.mul g h) +
                    b * ObeliskV6.Bridges.QuaternionSETBoundaries.sbit g) %
                  2 ==
                0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSETBoundaries.eta_blind

/--
info: def ObeliskV6.Bridges.QuaternionSETBoundaries.cupPair : Fin 4 →
  Fin 4 → ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int :=
fun (c e : Fin 4) (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
  (List.map
        (fun
            (t :
              Int ×
                ObeliskV6.Bridges.QuaternionClass.Q ×
                  ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
          t.fst *
            (↑(ObeliskV6.Bridges.QuaternionBoundaries.chi c t.snd.fst *
                  ObeliskV6.Bridges.QuaternionSETBoundaries.eta e
                    (ObeliskV6.Bridges.QuaternionBoundaries.ext p t.snd.snd.fst)
                    (ObeliskV6.Bridges.QuaternionBoundaries.ext p t.snd.snd.snd)) :
              Int))
        ObeliskV6.Bridges.QuaternionClass.cyc).sum %
    2
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSETBoundaries.cupPair

/--
info: def ObeliskV6.Bridges.QuaternionSETBoundaries.W : Fin 4 →
  ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int :=
fun (e : Fin 4) (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
  (List.map (fun (c : Fin 4) => if ObeliskV6.Bridges.QuaternionSETBoundaries.cupPair c e p = 0 then 1 else -1)
      (List.finRange 4)).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSETBoundaries.W

/--
info: def ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 : Fin 4 →
  (ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int) → Int :=
fun (e : Fin 4) (Ω : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int) =>
  (List.map
      (fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
        ObeliskV6.Bridges.QuaternionSETBoundaries.W e p * (1 + Ω p))
      ObeliskV6.Bridges.QuaternionBoundaries.homs).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3

/--
info: def ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum : Fin 4 →
  (ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int) → Int :=
fun (e : Fin 4) (Ω : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int) =>
  have a := (List.map (ObeliskV6.Bridges.QuaternionSETBoundaries.W e) ObeliskV6.Bridges.QuaternionBoundaries.homs).sum;
  have b :=
    (List.map
        (fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
          ObeliskV6.Bridges.QuaternionSETBoundaries.W e p * Ω p)
        ObeliskV6.Bridges.QuaternionBoundaries.homs).sum;
  a * a + b * b
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum

/--
info: 'ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_S3Q8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_S3Q8

/--
info: ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_S3Q8 :
  [ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 0
          fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 1
          fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 2
          fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 3
          fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1] =
      [224, 32, 32, 32] ∧
    [ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 0 ObeliskV6.Bridges.QuaternionBoundaries.bsign,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 1 ObeliskV6.Bridges.QuaternionBoundaries.bsign,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 2 ObeliskV6.Bridges.QuaternionBoundaries.bsign,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairS3 3 ObeliskV6.Bridges.QuaternionBoundaries.bsign] =
      [32, 32, 32, 32]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_S3Q8

/--
info: 'ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_connected_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_connected_sum

/--
info: ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_connected_sum :
  [ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum 0
          fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum 1
          fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum 2
          fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum 3
          fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1] =
      [25088, 512, 512, 512] ∧
    [ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum 0 ObeliskV6.Bridges.QuaternionBoundaries.bsign,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum 1 ObeliskV6.Bridges.QuaternionBoundaries.bsign,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum 2 ObeliskV6.Bridges.QuaternionBoundaries.bsign,
        ObeliskV6.Bridges.QuaternionSETBoundaries.pairSum 3 ObeliskV6.Bridges.QuaternionBoundaries.bsign] =
      [18944, 512, 512, 512]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSETBoundaries.pairing_connected_sum

/--
info: 'ObeliskV6.Bridges.QuaternionSETBoundaries.abelian_sector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionSETBoundaries.abelian_sector

/--
info: ObeliskV6.Bridges.QuaternionSETBoundaries.abelian_sector (e : Fin 4) :
  (List.map (ObeliskV6.Bridges.QuaternionSETBoundaries.W e)
        (List.filter
          (fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
            ObeliskV6.Bridges.QuaternionClass.mul p.fst p.snd == ObeliskV6.Bridges.QuaternionClass.mul p.snd p.fst)
          ObeliskV6.Bridges.QuaternionBoundaries.homs)).sum =
    16
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionSETBoundaries.abelian_sector
