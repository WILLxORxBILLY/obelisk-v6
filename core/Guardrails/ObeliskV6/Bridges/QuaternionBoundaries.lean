import ObeliskV6.Bridges.QuaternionBoundaries

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionBoundaries`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionBoundaries — `core/ObeliskV6/Bridges/QuaternionBoundaries.lean` -/

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.ext : ObeliskV6.Bridges.QuaternionClass.Q ×
    ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q :=
fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q)
    (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  have k := ObeliskV6.Bridges.QuaternionClass.mul p.fst p.snd;
  have m := ObeliskV6.Bridges.QuaternionClass.mul p.fst p.fst;
  match (↑q : Nat) with
  | 0 => 0
  | 1 => p.fst
  | 2 => p.snd
  | 3 => k
  | 4 => m
  | 5 => ObeliskV6.Bridges.QuaternionClass.mul m p.fst
  | 6 => ObeliskV6.Bridges.QuaternionClass.mul m p.snd
  | x => ObeliskV6.Bridges.QuaternionClass.mul m k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.ext

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.isHom : ObeliskV6.Bridges.QuaternionClass.Q ×
    ObeliskV6.Bridges.QuaternionClass.Q →
  Bool :=
fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
  (List.finRange 8).all fun (g : Fin 8) =>
    (List.finRange 8).all fun (h : Fin 8) =>
      ObeliskV6.Bridges.QuaternionBoundaries.ext p (ObeliskV6.Bridges.QuaternionClass.mul g h) ==
        ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.QuaternionBoundaries.ext p g)
          (ObeliskV6.Bridges.QuaternionBoundaries.ext p h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.isHom

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.homs : List
  (ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) :=
List.filter ObeliskV6.Bridges.QuaternionBoundaries.isHom
  (List.flatMap (fun (a : Fin 8) => List.map (fun (b : Fin 8) => (a, b)) (List.finRange 8)) (List.finRange 8))
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.homs

/--
info: 'ObeliskV6.Bridges.QuaternionBoundaries.homs_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionBoundaries.homs_length

/--
info: ObeliskV6.Bridges.QuaternionBoundaries.homs_length : ObeliskV6.Bridges.QuaternionBoundaries.homs.length = 28
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionBoundaries.homs_length

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.bval : ObeliskV6.Bridges.QuaternionClass.Q ×
    ObeliskV6.Bridges.QuaternionClass.Q →
  Rat :=
fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
  ObeliskV6.Bridges.QuaternionClass.pair3
    (ObeliskV6.Bridges.QuaternionClass.half fun (g h k : Fin 8) =>
      ObeliskV6.Bridges.QuaternionClass.c3 (ObeliskV6.Bridges.QuaternionBoundaries.ext p g)
        (ObeliskV6.Bridges.QuaternionBoundaries.ext p h) (ObeliskV6.Bridges.QuaternionBoundaries.ext p k))
    ObeliskV6.Bridges.QuaternionClass.cyc
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.bval

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.bsign : ObeliskV6.Bridges.QuaternionClass.Q ×
    ObeliskV6.Bridges.QuaternionClass.Q →
  Int :=
fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
  if (ObeliskV6.Bridges.QuaternionBoundaries.bval p).den = 1 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.bsign

/--
info: 'ObeliskV6.Bridges.QuaternionBoundaries.sum_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionBoundaries.sum_beta

/--
info: ObeliskV6.Bridges.QuaternionBoundaries.sum_beta :
  (List.map ObeliskV6.Bridges.QuaternionBoundaries.bsign ObeliskV6.Bridges.QuaternionBoundaries.homs).sum = -20
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionBoundaries.sum_beta

/--
info: 'ObeliskV6.Bridges.QuaternionBoundaries.abelian_image_trivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionBoundaries.abelian_image_trivial

/--
info: ObeliskV6.Bridges.QuaternionBoundaries.abelian_image_trivial :
  (ObeliskV6.Bridges.QuaternionBoundaries.homs.all
      fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
      !ObeliskV6.Bridges.QuaternionClass.mul p.fst p.snd == ObeliskV6.Bridges.QuaternionClass.mul p.snd p.fst ||
        ObeliskV6.Bridges.QuaternionBoundaries.bsign p == 1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionBoundaries.abelian_image_trivial

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.pairing : (ObeliskV6.Bridges.QuaternionClass.Q ×
      ObeliskV6.Bridges.QuaternionClass.Q →
    Int) →
  (ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int) →
    (ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int) → Int :=
fun (s₁ s₂ Ω : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q → Int) =>
  (List.map
      (fun (p : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) =>
        s₁ p * s₂ p + s₁ p * s₂ p * Ω p)
      ObeliskV6.Bridges.QuaternionBoundaries.homs).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.pairing

/--
info: 'ObeliskV6.Bridges.QuaternionBoundaries.untwisted_pairings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionBoundaries.untwisted_pairings

/--
info: ObeliskV6.Bridges.QuaternionBoundaries.untwisted_pairings :
  (ObeliskV6.Bridges.QuaternionBoundaries.pairing
        (fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1)
        (fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1)
        fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1) =
      56 ∧
    (ObeliskV6.Bridges.QuaternionBoundaries.pairing
        (fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1)
        ObeliskV6.Bridges.QuaternionBoundaries.bsign
        fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1) =
      -40
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionBoundaries.untwisted_pairings

/--
info: 'ObeliskV6.Bridges.QuaternionBoundaries.twisted_pairings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionBoundaries.twisted_pairings

/--
info: ObeliskV6.Bridges.QuaternionBoundaries.twisted_pairings :
  ObeliskV6.Bridges.QuaternionBoundaries.pairing
        (fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1)
        (fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1)
        ObeliskV6.Bridges.QuaternionBoundaries.bsign =
      8 ∧
    ObeliskV6.Bridges.QuaternionBoundaries.pairing
        (fun (x : ObeliskV6.Bridges.QuaternionClass.Q × ObeliskV6.Bridges.QuaternionClass.Q) => 1)
        ObeliskV6.Bridges.QuaternionBoundaries.bsign ObeliskV6.Bridges.QuaternionBoundaries.bsign =
      8
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionBoundaries.twisted_pairings

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.chi : Fin 4 → ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (c : Fin 4) (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  match (↑c : Nat) with
  | 0 => 0
  | 1 => ObeliskV6.Bridges.QuaternionClass.x q
  | 2 => ObeliskV6.Bridges.QuaternionClass.y q
  | x => (ObeliskV6.Bridges.QuaternionClass.x q + ObeliskV6.Bridges.QuaternionClass.y q) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.chi

/--
info: 'ObeliskV6.Bridges.QuaternionBoundaries.chi_le' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionBoundaries.chi_le

/--
info: ObeliskV6.Bridges.QuaternionBoundaries.chi_le (c : Fin 4) (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionBoundaries.chi c q ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionBoundaries.chi_le

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.emb : Fin 4 →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionFourClass.G :=
fun (c : Fin 4) (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  ⟨8 * ObeliskV6.Bridges.QuaternionBoundaries.chi c q + (↑q : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.emb

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.slant : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun
    (w :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat)
    (p q r : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  w ObeliskV6.Bridges.QuaternionFourClass.tt p q r + w p ObeliskV6.Bridges.QuaternionFourClass.tt q r +
      w p q ObeliskV6.Bridges.QuaternionFourClass.tt r +
    w p q r ObeliskV6.Bridges.QuaternionFourClass.tt
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.slant

/--
info: 'ObeliskV6.Bridges.QuaternionBoundaries.slant_om' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionBoundaries.slant_om

/--
info: ObeliskV6.Bridges.QuaternionBoundaries.slant_om (c : Fin 4) (p q r : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionBoundaries.slant ObeliskV6.Bridges.QuaternionFourClass.om
        (ObeliskV6.Bridges.QuaternionBoundaries.emb c p) (ObeliskV6.Bridges.QuaternionBoundaries.emb c q)
        (ObeliskV6.Bridges.QuaternionBoundaries.emb c r) %
      2 =
    ObeliskV6.Bridges.QuaternionClass.c3 p q r % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionBoundaries.slant_om

/--
info: def ObeliskV6.Bridges.QuaternionBoundaries.slantPair : (ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat) →
  Fin 4 → Rat :=
fun
    (w :
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat)
    (c : Fin 4) =>
  ObeliskV6.Bridges.QuaternionClass.pair3
    (ObeliskV6.Bridges.QuaternionClass.half fun (p q r : Fin 8) =>
      ObeliskV6.Bridges.QuaternionBoundaries.slant w (ObeliskV6.Bridges.QuaternionBoundaries.emb c p)
        (ObeliskV6.Bridges.QuaternionBoundaries.emb c q) (ObeliskV6.Bridges.QuaternionBoundaries.emb c r))
    ObeliskV6.Bridges.QuaternionClass.cyc
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionBoundaries.slantPair

/--
info: 'ObeliskV6.Bridges.QuaternionBoundaries.slant_pairings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionBoundaries.slant_pairings

/--
info: ObeliskV6.Bridges.QuaternionBoundaries.slant_pairings :
  [ObeliskV6.Bridges.QuaternionBoundaries.slantPair ObeliskV6.Bridges.QuaternionFourClass.om 0,
        ObeliskV6.Bridges.QuaternionBoundaries.slantPair ObeliskV6.Bridges.QuaternionFourClass.om 1,
        ObeliskV6.Bridges.QuaternionBoundaries.slantPair ObeliskV6.Bridges.QuaternionFourClass.om 2,
        ObeliskV6.Bridges.QuaternionBoundaries.slantPair ObeliskV6.Bridges.QuaternionFourClass.om 3] =
      [-3 / 2, -3 / 2, -3 / 2, -3 / 2] ∧
    [ObeliskV6.Bridges.QuaternionBoundaries.slantPair
            (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) 0,
          ObeliskV6.Bridges.QuaternionBoundaries.slantPair
            (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) 1,
          ObeliskV6.Bridges.QuaternionBoundaries.slantPair
            (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) 2,
          ObeliskV6.Bridges.QuaternionBoundaries.slantPair
            (fun (x x_1 x_2 x_3 : ObeliskV6.Bridges.QuaternionFourClass.G) => 0) 3] =
        [0, 0, 0, 0] ∧
      [ObeliskV6.Bridges.QuaternionBoundaries.slantPair ObeliskV6.Bridges.QuaternionFourClass.xa3 0,
          ObeliskV6.Bridges.QuaternionBoundaries.slantPair ObeliskV6.Bridges.QuaternionFourClass.xa3 1,
          ObeliskV6.Bridges.QuaternionBoundaries.slantPair ObeliskV6.Bridges.QuaternionFourClass.xa3 2,
          ObeliskV6.Bridges.QuaternionBoundaries.slantPair ObeliskV6.Bridges.QuaternionFourClass.xa3 3] =
        [0, 0, -9 / 2, -9 / 2]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionBoundaries.slant_pairings
