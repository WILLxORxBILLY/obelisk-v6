import ObeliskV6.Bridges.PairingOperationalJoin

/-! # Guard entries for `ObeliskV6.Bridges.PairingOperationalJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingOperationalJoin — `core/ObeliskV6/Bridges/PairingOperationalJoin.lean` -/

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.evenHeight : (m : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → Nat → Nat :=
fun (m : Nat) (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) (v : Nat) =>
  if h : 0 < v ∧ v < m then if x ⟨v - 1, ⋯⟩ = true then 2 else 0 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.evenHeight

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.pathHeight : (m : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → Nat → Nat :=
fun (m : Nat) (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) (k : Nat) =>
  if k % 2 = 0 then ObeliskV6.Bridges.PairingOperationalJoin.evenHeight m x (k / 2) else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.pathHeight

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.arcCompatible : (m : Nat) →
  ObeliskV6.Bridges.PairingGram.Pairing → Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → Nat → Bool :=
fun (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing) (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1))
    (i : Nat) =>
  if i < ObeliskV6.Bridges.PairingGram.partner p i then
    ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x i ==
        ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x (ObeliskV6.Bridges.PairingGram.partner p i + 1) &&
      ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x (i + 1) ==
        ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x (ObeliskV6.Bridges.PairingGram.partner p i)
  else true
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.arcCompatible

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.compatible : (m : Nat) →
  ObeliskV6.Bridges.PairingGram.Pairing → Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → Bool :=
fun (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing) (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
  (List.range (List.length p)).all (ObeliskV6.Bridges.PairingOperationalJoin.arcCompatible m p x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.compatible

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.evenLeftCount : ObeliskV6.Bridges.PairingGram.Pairing → Nat :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) =>
  (List.filter (fun (i : Nat) => decide (i < ObeliskV6.Bridges.PairingGram.partner p i) && i % 2 == 0)
      (List.range (List.length p))).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.evenLeftCount

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.pairingState : (m : Nat) →
  ObeliskV6.Bridges.PairingGram.Pairing →
    Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing) (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
  if ObeliskV6.Bridges.PairingOperationalJoin.compatible m p x = true then
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingOperationalJoin.evenLeftCount p
  else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.pairingState

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.pairingGram : Nat →
  ObeliskV6.Bridges.PairingGram.Pairing →
    ObeliskV6.Bridges.PairingGram.Pairing → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (m : Nat) (p q : ObeliskV6.Bridges.PairingGram.Pairing) =>
  Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight m *
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum (m - 1)
      fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
      ObeliskV6.Bridges.PairingOperationalJoin.pairingState m p x *
        ObeliskV6.Bridges.PairingOperationalJoin.pairingState m q x
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.pairingGram

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.coordinateGramTable : Nat →
  List ObeliskV6.Bridges.PairingGram.Pairing → List (List Obelisk.Readings.Pairing.PairingIsing.Scalar) :=
fun (m : Nat) (ps : List ObeliskV6.Bridges.PairingGram.Pairing) =>
  List.map
    (fun (p : ObeliskV6.Bridges.PairingGram.Pairing) =>
      List.map
        (fun (q : ObeliskV6.Bridges.PairingGram.Pairing) => ObeliskV6.Bridges.PairingOperationalJoin.pairingGram m p q)
        ps)
    ps
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.coordinateGramTable

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.exactLoopGramTable : List ObeliskV6.Bridges.PairingGram.Pairing →
  List (List Obelisk.Readings.Pairing.PairingIsing.Scalar) :=
fun (ps : List ObeliskV6.Bridges.PairingGram.Pairing) =>
  List.map
    (fun (p : ObeliskV6.Bridges.PairingGram.Pairing) =>
      List.map
        (fun (q : ObeliskV6.Bridges.PairingGram.Pairing) =>
          Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops p q)
        ps)
    ps
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.exactLoopGramTable

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.vacuum_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.vacuum_gram

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.vacuum_gram : ObeliskV6.Bridges.PairingOperationalJoin.pairingGram 0 [] [] = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.vacuum_gram

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.two_cell_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.two_cell_gram

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.two_cell_gram :
  ObeliskV6.Bridges.PairingOperationalJoin.coordinateGramTable 2
      [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂] =
    ObeliskV6.Bridges.PairingOperationalJoin.exactLoopGramTable
      [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.two_cell_gram

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.three_cell_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.three_cell_gram

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.three_cell_gram :
  ObeliskV6.Bridges.PairingOperationalJoin.coordinateGramTable 3 (ObeliskV6.Bridges.PairingGram.ncPairings 6) =
    ObeliskV6.Bridges.PairingOperationalJoin.exactLoopGramTable (ObeliskV6.Bridges.PairingGram.ncPairings 6)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.three_cell_gram

/--
info: @[reducible] def ObeliskV6.Bridges.PairingOperationalJoin.Vec : Type :=
Obelisk.Readings.Pairing.PairingIsing.Scalar × Obelisk.Readings.Pairing.PairingIsing.Scalar
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.Vec

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.local₁ : ObeliskV6.Bridges.PairingOperationalJoin.Vec :=
(2, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.local₁

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.local₂ : ObeliskV6.Bridges.PairingOperationalJoin.Vec :=
(Obelisk.Readings.Pairing.PairingIsing.Scalar.delta, Obelisk.Readings.Pairing.PairingIsing.Scalar.delta)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.local₂

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.two_cell_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.two_cell_coordinates

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.two_cell_coordinates :
  (ObeliskV6.Bridges.PairingOperationalJoin.pairingState 2 ObeliskV6.Bridges.PairingGram.p₁ fun (x : Fin (2 - 1)) =>
          false,
        ObeliskV6.Bridges.PairingOperationalJoin.pairingState 2 ObeliskV6.Bridges.PairingGram.p₁
          fun (x : Fin (2 - 1)) => true) =
      ObeliskV6.Bridges.PairingOperationalJoin.local₁ ∧
    (ObeliskV6.Bridges.PairingOperationalJoin.pairingState 2 ObeliskV6.Bridges.PairingGram.p₂ fun (x : Fin (2 - 1)) =>
          false,
        ObeliskV6.Bridges.PairingOperationalJoin.pairingState 2 ObeliskV6.Bridges.PairingGram.p₂
          fun (x : Fin (2 - 1)) => true) =
      ObeliskV6.Bridges.PairingOperationalJoin.local₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.two_cell_coordinates

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.localForm : ObeliskV6.Bridges.PairingOperationalJoin.Vec →
  ObeliskV6.Bridges.PairingOperationalJoin.Vec → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (u v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) =>
  Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight 2 * (u.fst * v.fst + u.snd * v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.localForm

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.local_gram_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.local_gram_values

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.local_gram_values :
  ObeliskV6.Bridges.PairingOperationalJoin.localForm ObeliskV6.Bridges.PairingOperationalJoin.local₁
        ObeliskV6.Bridges.PairingOperationalJoin.local₁ =
      2 ∧
    ObeliskV6.Bridges.PairingOperationalJoin.localForm ObeliskV6.Bridges.PairingOperationalJoin.local₁
          ObeliskV6.Bridges.PairingOperationalJoin.local₂ =
        Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ∧
      ObeliskV6.Bridges.PairingOperationalJoin.localForm ObeliskV6.Bridges.PairingOperationalJoin.local₂
          ObeliskV6.Bridges.PairingOperationalJoin.local₂ =
        2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.local_gram_values

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.projectZ : ObeliskV6.Bridges.PairingOperationalJoin.Vec →
  ObeliskV6.Bridges.PairingOperationalJoin.Vec :=
fun (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) => (v.fst, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.projectZ

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.projectX : ObeliskV6.Bridges.PairingOperationalJoin.Vec →
  ObeliskV6.Bridges.PairingOperationalJoin.Vec :=
fun (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) =>
  (Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat (1 / 2) * (v.fst + v.snd),
    Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat (1 / 2) * (v.fst + v.snd))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.projectX

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.channelZ : ObeliskV6.Bridges.PairingOperationalJoin.Vec →
  ObeliskV6.Bridges.PairingOperationalJoin.Vec :=
fun (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) => (v.fst, -v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.channelZ

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.channelX : ObeliskV6.Bridges.PairingOperationalJoin.Vec →
  ObeliskV6.Bridges.PairingOperationalJoin.Vec :=
fun (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) => (v.snd, v.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.channelX

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.recouple : ObeliskV6.Bridges.PairingOperationalJoin.Vec →
  ObeliskV6.Bridges.PairingOperationalJoin.Vec :=
fun (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) =>
  (Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * (v.fst + v.snd),
    Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * (v.fst - v.snd))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.recouple

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.recouple_involution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.recouple_involution

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.recouple_involution (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) :
  ObeliskV6.Bridges.PairingOperationalJoin.recouple (ObeliskV6.Bridges.PairingOperationalJoin.recouple v) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.recouple_involution

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.recouple_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.recouple_isometry

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.recouple_isometry (u v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) :
  ObeliskV6.Bridges.PairingOperationalJoin.localForm (ObeliskV6.Bridges.PairingOperationalJoin.recouple u)
      (ObeliskV6.Bridges.PairingOperationalJoin.recouple v) =
    ObeliskV6.Bridges.PairingOperationalJoin.localForm u v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.recouple_isometry

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.recouple_channels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.recouple_channels

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.recouple_channels (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) :
  ObeliskV6.Bridges.PairingOperationalJoin.recouple
      (ObeliskV6.Bridges.PairingOperationalJoin.channelZ (ObeliskV6.Bridges.PairingOperationalJoin.recouple v)) =
    ObeliskV6.Bridges.PairingOperationalJoin.channelX v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.recouple_channels

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.local_anticommutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.local_anticommutator

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.local_anticommutator (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) :
  ((ObeliskV6.Bridges.PairingOperationalJoin.channelZ (ObeliskV6.Bridges.PairingOperationalJoin.channelX v)).fst +
        (ObeliskV6.Bridges.PairingOperationalJoin.channelX (ObeliskV6.Bridges.PairingOperationalJoin.channelZ v)).fst,
      (ObeliskV6.Bridges.PairingOperationalJoin.channelZ (ObeliskV6.Bridges.PairingOperationalJoin.channelX v)).snd +
        (ObeliskV6.Bridges.PairingOperationalJoin.channelX (ObeliskV6.Bridges.PairingOperationalJoin.channelZ v)).snd) =
    (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.local_anticommutator

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.Z : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.Z

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.X : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.X

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.PZ : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.PZ

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.PX : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1 / 2, b := 1 / 2, c := 1 / 2, d := 1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.PX

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.matrixAction : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Bridges.PairingOperationalJoin.Vec → ObeliskV6.Bridges.PairingOperationalJoin.Vec :=
fun (A : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) =>
  (Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat A.a * v.fst +
      Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat A.b * v.snd,
    Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat A.c * v.fst +
      Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat A.d * v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.matrixAction

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.rational_sign_actions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.rational_sign_actions

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.rational_sign_actions (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) :
  ObeliskV6.Bridges.PairingOperationalJoin.matrixAction ObeliskV6.Bridges.PairingOperationalJoin.Z v =
      ObeliskV6.Bridges.PairingOperationalJoin.channelZ v ∧
    ObeliskV6.Bridges.PairingOperationalJoin.matrixAction ObeliskV6.Bridges.PairingOperationalJoin.X v =
      ObeliskV6.Bridges.PairingOperationalJoin.channelX v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.rational_sign_actions

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.rational_projector_actions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.rational_projector_actions

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.rational_projector_actions (v : ObeliskV6.Bridges.PairingOperationalJoin.Vec) :
  ObeliskV6.Bridges.PairingOperationalJoin.matrixAction ObeliskV6.Bridges.PairingOperationalJoin.PZ v =
      ObeliskV6.Bridges.PairingOperationalJoin.projectZ v ∧
    ObeliskV6.Bridges.PairingOperationalJoin.matrixAction ObeliskV6.Bridges.PairingOperationalJoin.PX v =
      ObeliskV6.Bridges.PairingOperationalJoin.projectX v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.rational_projector_actions

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.channel_signs_from_projectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.channel_signs_from_projectors

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.channel_signs_from_projectors :
  ObeliskV6.Bridges.Information.MemoryInvariant.shift 2 (-1) ObeliskV6.Bridges.PairingOperationalJoin.PZ =
      ObeliskV6.Bridges.PairingOperationalJoin.Z ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.shift 2 (-1) ObeliskV6.Bridges.PairingOperationalJoin.PX =
      ObeliskV6.Bridges.PairingOperationalJoin.X
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.channel_signs_from_projectors

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.channels_are_dualities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.channels_are_dualities

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.channels_are_dualities :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.PairingOperationalJoin.Z ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.PairingOperationalJoin.X
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.channels_are_dualities

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.channel_memory_ising' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.channel_memory_ising

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.channel_memory_ising :
  ObeliskV6.Bridges.Information.MemoryInvariant.g ObeliskV6.Bridges.PairingOperationalJoin.Z
        ObeliskV6.Bridges.PairingOperationalJoin.X =
      0 ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.PairingOperationalJoin.Z
        ObeliskV6.Bridges.PairingOperationalJoin.X =
      2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.channel_memory_ising

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.memory_matches_loop_parameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.memory_matches_loop_parameter

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.memory_matches_loop_parameter :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat
          (ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.PairingOperationalJoin.Z
            ObeliskV6.Bridges.PairingOperationalJoin.X) *
        Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta =
    4
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.memory_matches_loop_parameter

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.tangent : Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (a b : Rat) => { a := a, b := b, c := b, d := -a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.tangent

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.tangent_spanned_by_channels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.tangent_spanned_by_channels

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.tangent_spanned_by_channels (a b : Rat) :
  ObeliskV6.Bridges.PairingOperationalJoin.tangent a b =
    ObeliskV6.Bridges.Information.MemoryInvariant.add
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.PairingOperationalJoin.Z)
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift b 0 ObeliskV6.Bridges.PairingOperationalJoin.X)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.tangent_spanned_by_channels

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.tangent_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.tangent_complete

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.tangent_complete (A : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hSymm : A.b = A.c) (hTrace : ObeliskV6.Bridges.Information.MemoryInvariant.trace A = 0) :
  A = ObeliskV6.Bridges.PairingOperationalJoin.tangent A.a A.b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.tangent_complete

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.jordan : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  ObeliskV6.Bridges.Information.MemoryInvariant.shift (1 / 2) 0
    (ObeliskV6.Bridges.Information.MemoryInvariant.add (A.mul B) (B.mul A))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.jordan

/--
info: def ObeliskV6.Bridges.PairingOperationalJoin.observable : Rat → Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (t a b : Rat) => { a := t + a, b := b, c := b, d := t - a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingOperationalJoin.observable

/--
info: 'ObeliskV6.Bridges.PairingOperationalJoin.observable_jordan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingOperationalJoin.observable_jordan

/--
info: ObeliskV6.Bridges.PairingOperationalJoin.observable_jordan (t a b s c d : Rat) :
  ObeliskV6.Bridges.PairingOperationalJoin.jordan (ObeliskV6.Bridges.PairingOperationalJoin.observable t a b)
      (ObeliskV6.Bridges.PairingOperationalJoin.observable s c d) =
    ObeliskV6.Bridges.PairingOperationalJoin.observable (t * s + a * c + b * d) (t * c + s * a) (t * d + s * b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingOperationalJoin.observable_jordan
