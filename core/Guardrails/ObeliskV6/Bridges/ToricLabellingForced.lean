import ObeliskV6.Bridges.ToricLabellingForced

/-! # Guard entries for `ObeliskV6.Bridges.ToricLabellingForced`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ToricLabellingForced — `core/ObeliskV6/Bridges/ToricLabellingForced.lean` -/

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.allMapsG : List (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) :=
List.flatMap
  (fun (a0 : ObeliskV6.Cocycles.Z2xZ2.G) =>
    List.flatMap
      (fun (a1 : ObeliskV6.Cocycles.Z2xZ2.G) =>
        List.flatMap
          (fun (a2 : ObeliskV6.Cocycles.Z2xZ2.G) =>
            List.map
              (fun (a3 g : ObeliskV6.Cocycles.Z2xZ2.G) =>
                match g with
                | (false, false) => a0
                | (false, true) => a1
                | (true, false) => a2
                | (true, true) => a3)
              ObeliskV6.Cocycles.Z2xZ2.allG)
          ObeliskV6.Cocycles.Z2xZ2.allG)
      ObeliskV6.Cocycles.Z2xZ2.allG)
  ObeliskV6.Cocycles.Z2xZ2.allG
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.allMapsG

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.isQfAut : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) → Bool :=
fun (φ : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) =>
  (decide (List.map φ ObeliskV6.Cocycles.Z2xZ2.allG).Nodup &&
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          φ (ObeliskV6.Cocycles.Z2xZ2.add a b) == ObeliskV6.Cocycles.Z2xZ2.add (φ a) (φ b)) &&
    ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Bridges.OneFormSandwich.qf (φ a) == ObeliskV6.Bridges.OneFormSandwich.qf a
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.isQfAut

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.eqMapG : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) →
  (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) → Bool :=
fun (φ ψ : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => φ a == ψ a
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.eqMapG

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.swapG : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => (a.snd, a.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.swapG

/--
info: 'ObeliskV6.Bridges.ToricLabellingForced.oneForm_aut_eq_id_or_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricLabellingForced.oneForm_aut_eq_id_or_swap

/--
info: ObeliskV6.Bridges.ToricLabellingForced.oneForm_aut_eq_id_or_swap :
  (List.filter ObeliskV6.Bridges.ToricLabellingForced.isQfAut ObeliskV6.Bridges.ToricLabellingForced.allMapsG).length =
      2 ∧
    (ObeliskV6.Bridges.ToricLabellingForced.allMapsG.all
          fun (φ : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) =>
          !ObeliskV6.Bridges.ToricLabellingForced.isQfAut φ ||
            (ObeliskV6.Bridges.ToricLabellingForced.eqMapG φ id ||
              ObeliskV6.Bridges.ToricLabellingForced.eqMapG φ ObeliskV6.Bridges.ToricLabellingForced.swapG)) =
        true ∧
      (ObeliskV6.Bridges.ToricLabellingForced.allMapsG.all
          fun (φ : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) =>
          !ObeliskV6.Bridges.ToricLabellingForced.isQfAut φ ||
            φ ObeliskV6.Bridges.LadderBoundaries.gXZ == ObeliskV6.Bridges.LadderBoundaries.gXZ) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricLabellingForced.oneForm_aut_eq_id_or_swap

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.allMaps4G : List (Nat → ObeliskV6.Cocycles.Z2xZ2.G) :=
List.flatMap
  (fun (a0 : ObeliskV6.Cocycles.Z2xZ2.G) =>
    List.flatMap
      (fun (a1 : ObeliskV6.Cocycles.Z2xZ2.G) =>
        List.flatMap
          (fun (a2 : ObeliskV6.Cocycles.Z2xZ2.G) =>
            List.map
              (fun (a3 : ObeliskV6.Cocycles.Z2xZ2.G) (x : Nat) =>
                match x % 4 with
                | 0 => a0
                | 1 => a1
                | 2 => a2
                | x => a3)
              ObeliskV6.Cocycles.Z2xZ2.allG)
          ObeliskV6.Cocycles.Z2xZ2.allG)
      ObeliskV6.Cocycles.Z2xZ2.allG)
  ObeliskV6.Cocycles.Z2xZ2.allG
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.allMaps4G

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.validOver : (Nat → ObeliskV6.Cocycles.Z2xZ2.G) → Bool :=
fun (f : Nat → ObeliskV6.Cocycles.Z2xZ2.G) =>
  (ObeliskV6.Bridges.FourStates.L4.all fun (x : Nat) =>
      f x != (false, false) && ObeliskV6.Bridges.OneFormSandwich.qf (f x) == 0) &&
    ObeliskV6.Bridges.FourStates.pairs4.all fun (p : Nat × Nat) =>
      (ObeliskV6.Bridges.FourStates.Bq (ObeliskV6.Bridges.FourStates.Bq p) == p) ==
        (ObeliskV6.Bridges.LadderSurface.chi (f p.fst) (f p.snd) == 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.validOver

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.eqMap4G : (Nat → ObeliskV6.Cocycles.Z2xZ2.G) →
  (Nat → ObeliskV6.Cocycles.Z2xZ2.G) → Bool :=
fun (f g : Nat → ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.FourStates.L4.all fun (x : Nat) => f x == g x
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.eqMap4G

/--
info: 'ObeliskV6.Bridges.ToricLabellingForced.over_forced_up_to_em' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricLabellingForced.over_forced_up_to_em

/--
info: ObeliskV6.Bridges.ToricLabellingForced.over_forced_up_to_em :
  (List.filter ObeliskV6.Bridges.ToricLabellingForced.validOver
          ObeliskV6.Bridges.ToricLabellingForced.allMaps4G).length =
      2 ∧
    (ObeliskV6.Bridges.ToricLabellingForced.allMaps4G.all fun (f : Nat → ObeliskV6.Cocycles.Z2xZ2.G) =>
        !ObeliskV6.Bridges.ToricLabellingForced.validOver f ||
          (ObeliskV6.Bridges.ToricLabellingForced.eqMap4G f ObeliskV6.Bridges.ToricDatum.over ||
            ObeliskV6.Bridges.ToricLabellingForced.eqMap4G f fun (x : Nat) =>
              ObeliskV6.Bridges.ToricLabellingForced.swapG (ObeliskV6.Bridges.ToricDatum.over x))) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricLabellingForced.over_forced_up_to_em

/--
info: 'ObeliskV6.Bridges.ToricLabellingForced.toric_action_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricLabellingForced.toric_action_forced

/--
info: ObeliskV6.Bridges.ToricLabellingForced.toric_action_forced :
  (ObeliskV6.Bridges.ToricLabellingForced.allMapsG.all
        fun (ρ_sy : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G) =>
        !(ObeliskV6.Bridges.ToricLabellingForced.isQfAut ρ_sy &&
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => ρ_sy (ρ_sy a) == a) ||
          (ObeliskV6.Bridges.ToricLabellingForced.eqMapG ρ_sy (ObeliskV6.Bridges.ToricAction.rho (false, true)) ||
            ObeliskV6.Bridges.ToricLabellingForced.eqMapG ρ_sy id)) =
      true ∧
    (!decide
          (ObeliskV6.Bridges.ToricLabellingForced.eqMapG (ObeliskV6.Bridges.ToricAction.rho (false, true)) id = true)) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricLabellingForced.toric_action_forced

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.perms4 : List (Nat × Nat × Nat × Nat) :=
have L := [0, 1, 2, 3];
List.filter
  (fun (x : Nat × Nat × Nat × Nat) =>
    match x with
    | (a, b, c, d) => decide [a, b, c, d].Nodup)
  (List.flatMap
    (fun (a : Nat) =>
      List.flatMap (fun (b : Nat) => List.flatMap (fun (c : Nat) => List.map (fun (d : Nat) => (a, b, c, d)) L) L) L)
    L)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.perms4

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.exchIsIdx : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | x => 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.exchIsIdx

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.exchBothIdx : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | x => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.exchBothIdx

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.railOfIdx : Nat → ObeliskV6.Bridges.FourStates.S :=
fun (x : Nat) =>
  match x with
  | 0 => ObeliskV6.Bridges.FourStates.neitherS
  | 1 => ObeliskV6.Bridges.FourStates.isS
  | 2 => ObeliskV6.Bridges.FourStates.isNotS
  | x => ObeliskV6.Bridges.FourStates.bothS
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.railOfIdx

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.applyPermRail : Nat × Nat × Nat × Nat →
  Nat → ObeliskV6.Bridges.FourStates.S :=
fun (π : Nat × Nat × Nat × Nat) (k : Nat) =>
  have idx :=
    match k with
    | 0 => π.fst
    | 1 => π.snd.fst
    | 2 => π.snd.snd.fst
    | x => π.snd.snd.snd;
  ObeliskV6.Bridges.ToricLabellingForced.railOfIdx idx
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.applyPermRail

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.quandleOfIdx : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | x => 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.quandleOfIdx

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle : Nat × Nat × Nat × Nat → Nat → Nat :=
fun (π : Nat × Nat × Nat × Nat) (k : Nat) =>
  have idx :=
    match k with
    | 0 => π.fst
    | 1 => π.snd.fst
    | 2 => π.snd.snd.fst
    | x => π.snd.snd.snd;
  ObeliskV6.Bridges.ToricLabellingForced.quandleOfIdx idx
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle

/--
info: 'ObeliskV6.Bridges.ToricLabellingForced.fourStates_rail_and_quandle_forced' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricLabellingForced.fourStates_rail_and_quandle_forced

/--
info: ObeliskV6.Bridges.ToricLabellingForced.fourStates_rail_and_quandle_forced :
  ObeliskV6.Bridges.ToricLabellingForced.perms4.length = 24 ∧
    (List.filter
            (fun (π : Nat × Nat × Nat × Nat) =>
              [0, 1, 2, 3].all fun (k : Nat) =>
                ObeliskV6.Bridges.ToricLabellingForced.applyPermRail π
                      (ObeliskV6.Bridges.ToricLabellingForced.exchIsIdx k) ==
                    ObeliskV6.Bridges.FourStates.d1 (ObeliskV6.Bridges.ToricLabellingForced.applyPermRail π k) &&
                  ObeliskV6.Bridges.ToricLabellingForced.applyPermRail π
                      (ObeliskV6.Bridges.ToricLabellingForced.exchBothIdx k) ==
                    ObeliskV6.Bridges.FourStates.d2 (ObeliskV6.Bridges.ToricLabellingForced.applyPermRail π k))
            ObeliskV6.Bridges.ToricLabellingForced.perms4).length =
        4 ∧
      (List.filter
              (fun (π : Nat × Nat × Nat × Nat) =>
                [0, 1, 2, 3].all fun (k : Nat) =>
                  ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π
                        (ObeliskV6.Bridges.ToricLabellingForced.exchIsIdx k) ==
                      ObeliskV6.Bridges.FourStates.q1 (ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π k) &&
                    ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π
                        (ObeliskV6.Bridges.ToricLabellingForced.exchBothIdx k) ==
                      ObeliskV6.Bridges.FourStates.q2 (ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π k))
              ObeliskV6.Bridges.ToricLabellingForced.perms4).length =
          4 ∧
        (ObeliskV6.Bridges.ToricLabellingForced.perms4.all fun (π : Nat × Nat × Nat × Nat) =>
            (![0, 1, 2, 3].all fun (k : Nat) =>
                  ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π
                        (ObeliskV6.Bridges.ToricLabellingForced.exchIsIdx k) ==
                      ObeliskV6.Bridges.FourStates.q1 (ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π k) &&
                    ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π
                        (ObeliskV6.Bridges.ToricLabellingForced.exchBothIdx k) ==
                      ObeliskV6.Bridges.FourStates.q2 (ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π k)) ||
              ObeliskV6.Bridges.FourStates.pairs4.all fun (p : Nat × Nat) =>
                have φ := fun (u : Nat) =>
                  ObeliskV6.Bridges.ToricLabellingForced.applyPermQuandle π
                    (ObeliskV6.Bridges.ToricLabellingForced.quandleOfIdx u);
                ObeliskV6.Bridges.FourStates.Bq (φ p.fst, φ p.snd) ==
                  (φ (ObeliskV6.Bridges.FourStates.Bq p).fst, φ (ObeliskV6.Bridges.FourStates.Bq p).snd)) =
          true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricLabellingForced.fourStates_rail_and_quandle_forced

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.swapWordXZ : ObeliskV6.Forms.HarmonicQuadruple.Word →
  ObeliskV6.Forms.HarmonicQuadruple.Word :=
fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) => { s := w.s ^^ w.i && w.j, i := w.j, j := w.i }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.swapWordXZ

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.candWordToSym : Obelisk.MeridianSymmetry.Sym →
  Obelisk.MeridianSymmetry.Sym →
    Obelisk.MeridianSymmetry.Sym → ObeliskV6.Forms.HarmonicQuadruple.Word → Obelisk.MeridianSymmetry.Sym :=
fun (imgM1 imgX imgZ : Obelisk.MeridianSymmetry.Sym) (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
  have m1 := if w.s = true then imgM1 else Obelisk.MeridianSymmetry.e;
  have mx := if w.i = true then imgX else Obelisk.MeridianSymmetry.e;
  have mz := if w.j = true then imgZ else Obelisk.MeridianSymmetry.e;
  (m1.mul mx).mul mz
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.candWordToSym

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.allCandWordHoms : List
  (Obelisk.MeridianSymmetry.Sym × Obelisk.MeridianSymmetry.Sym × Obelisk.MeridianSymmetry.Sym) :=
List.flatMap
  (fun (m1 : Obelisk.MeridianSymmetry.Sym) =>
    List.flatMap
      (fun (mx : Obelisk.MeridianSymmetry.Sym) =>
        List.map (fun (mz : Obelisk.MeridianSymmetry.Sym) => (m1, mx, mz))
          [Obelisk.MeridianSymmetry.s1, Obelisk.MeridianSymmetry.sy])
      [Obelisk.MeridianSymmetry.s1, Obelisk.MeridianSymmetry.sy])
  Obelisk.MeridianSymmetry.elts
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.allCandWordHoms

/--
info: def ObeliskV6.Bridges.ToricLabellingForced.isWordIso : Obelisk.MeridianSymmetry.Sym ×
    Obelisk.MeridianSymmetry.Sym × Obelisk.MeridianSymmetry.Sym →
  Bool :=
fun (t : Obelisk.MeridianSymmetry.Sym × Obelisk.MeridianSymmetry.Sym × Obelisk.MeridianSymmetry.Sym) =>
  have φ := ObeliskV6.Bridges.ToricLabellingForced.candWordToSym t.fst t.snd.fst t.snd.snd;
  decide (List.map φ ObeliskV6.Forms.HarmonicQuadruple.allWords).Nodup &&
    ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (u : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
      ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (v : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
        φ (u.mul v) == (φ u).mul (φ v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ToricLabellingForced.isWordIso

/--
info: 'ObeliskV6.Bridges.ToricLabellingForced.signedWords_sym_forced_up_to_swap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ToricLabellingForced.signedWords_sym_forced_up_to_swap

/--
info: ObeliskV6.Bridges.ToricLabellingForced.signedWords_sym_forced_up_to_swap :
  (ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (u : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
        ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (v : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
          ObeliskV6.Bridges.ToricLabellingForced.swapWordXZ (u.mul v) ==
            (ObeliskV6.Bridges.ToricLabellingForced.swapWordXZ u).mul
              (ObeliskV6.Bridges.ToricLabellingForced.swapWordXZ v)) =
      true ∧
    (List.filter ObeliskV6.Bridges.ToricLabellingForced.isWordIso
            ObeliskV6.Bridges.ToricLabellingForced.allCandWordHoms).length =
        2 ∧
      (ObeliskV6.Bridges.ToricLabellingForced.allCandWordHoms.all
          fun (t : Obelisk.MeridianSymmetry.Sym × Obelisk.MeridianSymmetry.Sym × Obelisk.MeridianSymmetry.Sym) =>
          !ObeliskV6.Bridges.ToricLabellingForced.isWordIso t ||
            ((ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
                ObeliskV6.Bridges.ToricLabellingForced.candWordToSym t.fst t.snd.fst t.snd.snd w ==
                  ObeliskV6.Bridges.SignedWords.toSym w) ||
              ObeliskV6.Forms.HarmonicQuadruple.allWords.all fun (w : ObeliskV6.Forms.HarmonicQuadruple.Word) =>
                ObeliskV6.Bridges.ToricLabellingForced.candWordToSym t.fst t.snd.fst t.snd.snd w ==
                  ObeliskV6.Bridges.SignedWords.toSym (ObeliskV6.Bridges.ToricLabellingForced.swapWordXZ w))) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ToricLabellingForced.signedWords_sym_forced_up_to_swap
