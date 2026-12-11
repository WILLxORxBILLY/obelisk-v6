import ObeliskV6.Bridges.AdaptiveMajorana

/-! # Guard entries for `ObeliskV6.Bridges.AdaptiveMajorana`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.AdaptiveMajorana — `core/ObeliskV6/Bridges/AdaptiveMajorana.lean` -/

/--
info: structure ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow (Θ : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow.c₀ : Obelisk.Pt Rat Θ
  ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow.c₁ : Obelisk.Pt Rat Θ
  ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow.cell₀ : Obelisk.IsCell self.c₀
  ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow.cell₁ : Obelisk.IsCell self.c₁
constructor:
  ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow.mk {Θ : Type} (c₀ c₁ : Obelisk.Pt Rat Θ) (cell₀ : Obelisk.IsCell c₀)
    (cell₁ : Obelisk.IsCell c₁) : ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow Θ
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow.setpoint : {Θ : Type} →
  ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow Θ → Fin 4 → Obelisk.Pt Rat Θ :=
fun {Θ : Type} (row : ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow Θ) (x : Fin 4) =>
  match x with
  | ⟨0, isLt⟩ => Obelisk.radialSetpoint row.c₀
  | ⟨1, isLt⟩ => Obelisk.verticalSetpoint row.c₀
  | ⟨2, isLt⟩ => Obelisk.radialSetpoint row.c₁
  | ⟨3, isLt⟩ => Obelisk.verticalSetpoint row.c₁
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow.setpoint

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.twoCellRow_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.twoCellRow_nonempty

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.twoCellRow_nonempty :
  ∃ (row : ObeliskV6.Bridges.AdaptiveMajorana.TwoCellRow Unit), ∀ (i : Fin 4), Obelisk.InCone (row.setpoint i)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.twoCellRow_nonempty

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.p1_factors_give_A4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.p1_factors_give_A4

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.p1_factors_give_A4 (L : Fin 16) :
  ObeliskPairing.Majorana.Majorana.gprod 4
      (ObeliskPairing.Majorana.Majorana.pairF 0
        (ObeliskV6.Bridges.PairingGram.partner ObeliskV6.Bridges.PairingGram.p₁ 0) 1)
      (ObeliskPairing.Majorana.Majorana.pairF 2
        (ObeliskV6.Bridges.PairingGram.partner ObeliskV6.Bridges.PairingGram.p₁ 2) 1)
      (↑L : Nat) =
    ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.A4 (↑L : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.p1_factors_give_A4

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.p2_factors_give_C4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.p2_factors_give_C4

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.p2_factors_give_C4 (L : Fin 16) :
  ObeliskPairing.Majorana.Majorana.gprod 4
      (ObeliskPairing.Majorana.Majorana.pairF 0
        (ObeliskV6.Bridges.PairingGram.partner ObeliskV6.Bridges.PairingGram.p₂ 0) 1)
      (ObeliskPairing.Majorana.Majorana.pairF 1
        (ObeliskV6.Bridges.PairingGram.partner ObeliskV6.Bridges.PairingGram.p₂ 1) 1)
      (↑L : Nat) =
    ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.C4 (↑L : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.p2_factors_give_C4

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.ising_loops_eq_majorana_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.ising_loops_eq_majorana_overlap

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.ising_loops_eq_majorana_overlap :
  have D := (↑(ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.N) : Rat);
  D = 2 ∧
    D ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂ /
          D ^
            ((ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ +
                ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂) /
              2) =
        (↑(ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4
                  ObeliskPairing.Majorana.Majorana.C4).fst :
            Rat) /
          (↑(ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4
                  ObeliskPairing.Majorana.Majorana.A4).fst :
            Rat) ∧
      (↑(ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4
                    ObeliskPairing.Majorana.Majorana.C4).fst :
              Rat) /
            (↑(ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4
                    ObeliskPairing.Majorana.Majorana.A4).fst :
              Rat) =
          1 / 2 ∧
        2 *
              (D ^
                  ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁
                    ObeliskV6.Bridges.PairingGram.p₂ /
                D ^
                  ((ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁
                        ObeliskV6.Bridges.PairingGram.p₁ +
                      ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂
                        ObeliskV6.Bridges.PairingGram.p₂) /
                    2)) -
            1 =
          0
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.ising_loops_eq_majorana_overlap

/--
info: @[reducible] def ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 : Type :=
Fin 16 → Int × Int
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.Carrier4

/--
info: @[reducible] def ObeliskV6.Bridges.AdaptiveMajorana.Boundary4 : Type :=
Int × Int × Int
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.Boundary4

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.ofMSt : ObeliskPairing.Majorana.Majorana.MSt →
  ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (ψ : ObeliskPairing.Majorana.Majorana.MSt) (L : Fin 16) => ObeliskPairing.Majorana.Majorana.coefC ψ (↑L : Nat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.ofMSt

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.embed4 : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4 → Fin 16 → Int × Int :=
fun (b : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4) (L : Fin 16) =>
  match (↑L : Nat) with
  | 0 => (b.fst, 0)
  | 3 => (0, b.snd.snd)
  | 6 => (0, b.snd.fst)
  | 9 => (0, b.snd.fst)
  | 12 => (0, b.snd.snd)
  | 15 => (-b.fst, 0)
  | x => (0, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.embed4

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.retract4 : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 →
  ObeliskV6.Bridges.AdaptiveMajorana.Boundary4 :=
fun (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) =>
  ((ψ ⟨0, ObeliskV6.Bridges.AdaptiveMajorana.retract4._proof_1⟩).fst,
    (ψ ⟨6, ObeliskV6.Bridges.AdaptiveMajorana.retract4._proof_2⟩).snd,
    (ψ ⟨3, ObeliskV6.Bridges.AdaptiveMajorana.retract4._proof_3⟩).snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.retract4

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.embed4_A4_C4' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.embed4_A4_C4

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.embed4_A4_C4 :
  ObeliskV6.Bridges.AdaptiveMajorana.embed4 (1, 0, 1) =
      ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.A4 ∧
    ObeliskV6.Bridges.AdaptiveMajorana.embed4 (1, 1, 0) =
      ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.C4
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.embed4_A4_C4

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.retract4_ofMSt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.retract4_ofMSt

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.retract4_ofMSt (ψ : ObeliskPairing.Majorana.Majorana.MSt) :
  ObeliskV6.Bridges.AdaptiveMajorana.retract4 (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ψ) =
    ((ObeliskPairing.Majorana.Majorana.readC 4 ψ 0).fst, (ObeliskPairing.Majorana.Majorana.pairVal 4 1 ψ 6).fst,
      (ObeliskPairing.Majorana.Majorana.pairVal 4 1 ψ 3).fst)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.retract4_ofMSt

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.addC : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 →
  ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (ψ φ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) (L : Fin 16) => ((ψ L).fst + (φ L).fst, (ψ L).snd + (φ L).snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.addC

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.scaleC : Int →
  ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (k : Int) (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) (L : Fin 16) => (k * (ψ L).fst, k * (ψ L).snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.scaleC

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.mulLeftMono : Int →
  Int → Fin 16 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (re im : Int) (M : Fin 16) (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) (L : Fin 16) =>
  have K := ⟨(↑M : Nat) ^^^ (↑L : Nat), ⋯⟩;
  have s := ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross 4 (↑M : Nat) (↑K : Nat));
  have c := ψ K;
  (s * (re * c.fst - im * c.snd), s * (re * c.snd + im * c.fst))
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.mulLeftMono

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.mulRightMono : Int →
  Int → Fin 16 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (re im : Int) (M : Fin 16) (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) (L : Fin 16) =>
  have K := ⟨(↑L : Nat) ^^^ (↑M : Nat), ⋯⟩;
  have s := ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross 4 (↑K : Nat) (↑M : Nat));
  have c := ψ K;
  (s * (c.fst * re - c.snd * im), s * (c.fst * im + c.snd * re))
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.mulRightMono

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.projConj : Fin 16 →
  Int → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (M : Fin 16) (s : Int) (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) =>
  have left := ObeliskV6.Bridges.AdaptiveMajorana.addC ψ (ObeliskV6.Bridges.AdaptiveMajorana.mulLeftMono 0 s M ψ);
  ObeliskV6.Bridges.AdaptiveMajorana.addC left (ObeliskV6.Bridges.AdaptiveMajorana.mulRightMono 0 s M left)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.projConj

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.braidConj : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 →
  ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) =>
  have M := ⟨5, ObeliskV6.Bridges.AdaptiveMajorana.braidConj._proof_1⟩;
  have left := ObeliskV6.Bridges.AdaptiveMajorana.addC ψ (ObeliskV6.Bridges.AdaptiveMajorana.mulLeftMono 1 0 M ψ);
  ObeliskV6.Bridges.AdaptiveMajorana.addC left (ObeliskV6.Bridges.AdaptiveMajorana.mulRightMono (-1) 0 M left)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.braidConj

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.pauliZConj : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 →
  ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) =>
  have M := ⟨3, ObeliskV6.Bridges.AdaptiveMajorana.retract4._proof_3⟩;
  ObeliskV6.Bridges.AdaptiveMajorana.mulRightMono 0 1 M (ObeliskV6.Bridges.AdaptiveMajorana.mulLeftMono 0 1 M ψ)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.pauliZConj

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.pauliXConj : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 →
  ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) =>
  have M := ⟨6, ObeliskV6.Bridges.AdaptiveMajorana.retract4._proof_2⟩;
  ObeliskV6.Bridges.AdaptiveMajorana.mulRightMono 0 1 M (ObeliskV6.Bridges.AdaptiveMajorana.mulLeftMono 0 1 M ψ)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.pauliXConj

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.byproductConj : Bool →
  Bool → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (a b : Bool) (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) =>
  match a, b with
  | false, false => ψ
  | false, true => ObeliskV6.Bridges.AdaptiveMajorana.pauliZConj ψ
  | true, false => ObeliskV6.Bridges.AdaptiveMajorana.pauliXConj ψ
  | true, true => ObeliskV6.Bridges.AdaptiveMajorana.pauliXConj (ObeliskV6.Bridges.AdaptiveMajorana.pauliZConj ψ)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.byproductConj

/--
info: inductive ObeliskV6.Bridges.AdaptiveMajorana.Action4 : Type
number of parameters: 0
constructors:
ObeliskV6.Bridges.AdaptiveMajorana.Action4.measP1 : ObeliskV6.Bridges.AdaptiveMajorana.Action4
ObeliskV6.Bridges.AdaptiveMajorana.Action4.measP2 : ObeliskV6.Bridges.AdaptiveMajorana.Action4
ObeliskV6.Bridges.AdaptiveMajorana.Action4.braidSwap : ObeliskV6.Bridges.AdaptiveMajorana.Action4
ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct : Bool → Bool → ObeliskV6.Bridges.AdaptiveMajorana.Action4
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.Action4

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.outSign : Bool → Int :=
fun (o : Bool) => if o = true then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.outSign

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4 : ObeliskV6.Bridges.AdaptiveMajorana.Action4 →
  Bool → ObeliskV6.Bridges.AdaptiveMajorana.Boundary4 → ObeliskV6.Bridges.AdaptiveMajorana.Boundary4 :=
fun (act : ObeliskV6.Bridges.AdaptiveMajorana.Action4) (o : Bool) (b : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4) =>
  match b with
  | (t, x, z) =>
    have s := ObeliskV6.Bridges.AdaptiveMajorana.outSign o;
    match act with
    | ObeliskV6.Bridges.AdaptiveMajorana.Action4.measP1 => (2 * (t + s * z), 0, 2 * (s * t + z))
    | ObeliskV6.Bridges.AdaptiveMajorana.Action4.measP2 => (2 * (t + s * x), 2 * (s * t + x), 0)
    | ObeliskV6.Bridges.AdaptiveMajorana.Action4.braidSwap => (2 * t, 2 * z, -2 * x)
    | ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct false false => (t, x, z)
    | ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct false true => (t, -x, z)
    | ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct true false => (t, x, -z)
    | ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct true true => (t, -x, -z)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4 : ObeliskV6.Bridges.AdaptiveMajorana.Action4 →
  Bool → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 :=
fun (act : ObeliskV6.Bridges.AdaptiveMajorana.Action4) (o : Bool) (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) =>
  have s := ObeliskV6.Bridges.AdaptiveMajorana.outSign o;
  match act with
  | ObeliskV6.Bridges.AdaptiveMajorana.Action4.measP1 =>
    ObeliskV6.Bridges.AdaptiveMajorana.projConj ⟨3, ObeliskV6.Bridges.AdaptiveMajorana.retract4._proof_3⟩ s ψ
  | ObeliskV6.Bridges.AdaptiveMajorana.Action4.measP2 =>
    ObeliskV6.Bridges.AdaptiveMajorana.projConj ⟨6, ObeliskV6.Bridges.AdaptiveMajorana.retract4._proof_2⟩ s ψ
  | ObeliskV6.Bridges.AdaptiveMajorana.Action4.braidSwap => ObeliskV6.Bridges.AdaptiveMajorana.braidConj ψ
  | ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct a c => ObeliskV6.Bridges.AdaptiveMajorana.byproductConj a c ψ
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4 : Fin 3 → ObeliskV6.Bridges.AdaptiveMajorana.Boundary4 → Int :=
fun (e : Fin 3) (b : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4) =>
  match e with
  | ⟨0, isLt⟩ => b.fst
  | ⟨1, isLt⟩ => b.snd.fst
  | ⟨2, isLt⟩ => b.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.carrierObserve4 : Fin 3 → ObeliskV6.Bridges.AdaptiveMajorana.Carrier4 → Int :=
fun (e : Fin 3) (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) =>
  ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4 e (ObeliskV6.Bridges.AdaptiveMajorana.retract4 ψ)
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.carrierObserve4

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.retract4_embed4' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.retract4_embed4

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.retract4_embed4 (b : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4) :
  ObeliskV6.Bridges.AdaptiveMajorana.retract4 (ObeliskV6.Bridges.AdaptiveMajorana.embed4 b) = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.retract4_embed4

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.embed4_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.embed4_step

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.embed4_step (act : ObeliskV6.Bridges.AdaptiveMajorana.Action4) (o : Bool)
  (b : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4) :
  ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4 act o (ObeliskV6.Bridges.AdaptiveMajorana.embed4 b) =
    ObeliskV6.Bridges.AdaptiveMajorana.embed4 (ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4 act o b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.embed4_step

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.retract4_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.retract4_step

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.retract4_step (act : ObeliskV6.Bridges.AdaptiveMajorana.Action4) (o : Bool)
  (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) :
  ObeliskV6.Bridges.AdaptiveMajorana.retract4 (ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4 act o ψ) =
    ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4 act o (ObeliskV6.Bridges.AdaptiveMajorana.retract4 ψ)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.retract4_step

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.majoranaRep : ObeliskV6.Forms.AdaptiveProtocol.Representation
  ObeliskV6.Bridges.AdaptiveMajorana.Boundary4 ObeliskV6.Bridges.AdaptiveMajorana.Carrier4
  ObeliskV6.Bridges.AdaptiveMajorana.Action4 Bool (Fin 3) Int :=
{ boundaryStep := ObeliskV6.Bridges.AdaptiveMajorana.boundaryStep4,
  carrierStep := ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4,
  boundaryObserve := ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4,
  carrierObserve := ObeliskV6.Bridges.AdaptiveMajorana.carrierObserve4,
  embed := ObeliskV6.Bridges.AdaptiveMajorana.embed4, retract := ObeliskV6.Bridges.AdaptiveMajorana.retract4,
  retract_embed := ObeliskV6.Bridges.AdaptiveMajorana.retract4_embed4,
  embed_step := ObeliskV6.Bridges.AdaptiveMajorana.embed4_step,
  retract_step := ObeliskV6.Bridges.AdaptiveMajorana.retract4_step,
  observe_retract := ObeliskV6.Bridges.AdaptiveMajorana.majoranaRep._proof_1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.majoranaRep

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4_separates' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4_separates

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4_separates
  (left right : ObeliskV6.Bridges.AdaptiveMajorana.Boundary4)
  (h :
    ∀ (e : Fin 3),
      ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4 e left =
        ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4 e right) :
  left = right
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.boundaryObserve4_separates

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.majorana_adaptive_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.majorana_adaptive_law

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.majorana_adaptive_law {n : Nat}
  (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol ObeliskV6.Bridges.AdaptiveMajorana.Action4 Bool (Fin 3) n)
  (record : List Bool) (ψ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) :
  ObeliskV6.Bridges.AdaptiveMajorana.majoranaRep.carrierLaw protocol record ψ =
    ObeliskV6.Bridges.AdaptiveMajorana.majoranaRep.boundaryLaw protocol record
      (ObeliskV6.Bridges.AdaptiveMajorana.retract4 ψ)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.majorana_adaptive_law

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.majorana_samePredictions_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.majorana_samePredictions_iff

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.majorana_samePredictions_iff (ψ φ : ObeliskV6.Bridges.AdaptiveMajorana.Carrier4) :
  ObeliskV6.Bridges.AdaptiveMajorana.majoranaRep.SamePredictions ψ φ ↔
    ObeliskV6.Bridges.AdaptiveMajorana.retract4 ψ = ObeliskV6.Bridges.AdaptiveMajorana.retract4 φ
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.majorana_samePredictions_iff

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.braidSwap_A4_eq_two_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.braidSwap_A4_eq_two_C4

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.braidSwap_A4_eq_two_C4 (o : Bool) :
  ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4 ObeliskV6.Bridges.AdaptiveMajorana.Action4.braidSwap o
      (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.A4) =
    ObeliskV6.Bridges.AdaptiveMajorana.scaleC 2
      (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.C4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.braidSwap_A4_eq_two_C4

/--
info: def ObeliskV6.Bridges.AdaptiveMajorana.teleportP1ToP2 : Fin 3 →
  ObeliskV6.Forms.AdaptiveProtocol.Protocol ObeliskV6.Bridges.AdaptiveMajorana.Action4 Bool (Fin 3) 2 :=
fun (e : Fin 3) =>
  ObeliskV6.Forms.AdaptiveProtocol.Protocol.branch ObeliskV6.Bridges.AdaptiveMajorana.Action4.measP2 fun (o : Bool) =>
    ObeliskV6.Forms.AdaptiveProtocol.Protocol.branch (ObeliskV6.Bridges.AdaptiveMajorana.Action4.byproduct false !o)
      fun (x : Bool) => ObeliskV6.Forms.AdaptiveProtocol.Protocol.finish e
-/
#guard_msgs in
#print ObeliskV6.Bridges.AdaptiveMajorana.teleportP1ToP2

/--
info: 'ObeliskV6.Bridges.AdaptiveMajorana.adaptive_p1_to_p2_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.AdaptiveMajorana.adaptive_p1_to_p2_terminal

/--
info: ObeliskV6.Bridges.AdaptiveMajorana.adaptive_p1_to_p2_terminal (e : Fin 3) (o o' : Bool) :
  ObeliskV6.Forms.AdaptiveProtocol.terminalState ObeliskV6.Bridges.AdaptiveMajorana.majoranaRep.carrierStep
      (ObeliskV6.Bridges.AdaptiveMajorana.teleportP1ToP2 e) [o, o']
      (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.A4) =
    some
      (ObeliskV6.Bridges.AdaptiveMajorana.scaleC 2
        (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.C4))
-/
#guard_msgs in
#check ObeliskV6.Bridges.AdaptiveMajorana.adaptive_p1_to_p2_terminal
