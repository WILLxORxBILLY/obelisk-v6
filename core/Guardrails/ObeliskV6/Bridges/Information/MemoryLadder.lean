import ObeliskV6.Bridges.Information.MemoryLadder

/-! # Guard entries for `ObeliskV6.Bridges.Information.MemoryLadder`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.MemoryLadder — `core/ObeliskV6/Bridges/Information/MemoryLadder.lean` -/

/--
info: def ObeliskV6.Bridges.Information.MemoryLadder.S0 : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryLadder.S0

/--
info: def ObeliskV6.Bridges.Information.MemoryLadder.S1 : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryLadder.S1

/--
info: 'ObeliskV6.Bridges.Information.MemoryLadder.bm004_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryLadder.bm004_inv

/--
info: ObeliskV6.Bridges.Information.MemoryLadder.bm004_inv (a b : Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift b 0 ObeliskV6.Bridges.Information.MemoryLadder.S1) =
    4 * (a * a) * (b * b) / (a * a + b * b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryLadder.bm004_inv

/--
info: 'ObeliskV6.Bridges.Information.MemoryLadder.nonneg_div_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryLadder.nonneg_div_iff

/--
info: ObeliskV6.Bridges.Information.MemoryLadder.nonneg_div_iff {t p : Rat} (hp : 0 < p) : 0 ≤ t / p ↔ 0 ≤ t
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryLadder.nonneg_div_iff

/--
info: 'ObeliskV6.Bridges.Information.MemoryLadder.bm004_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryLadder.bm004_boundary

/--
info: ObeliskV6.Bridges.Information.MemoryLadder.bm004_boundary (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
  4 ≤ 1 / (a * a) + 1 / (b * b) ↔
    ObeliskV6.Bridges.Information.MemoryInvariant.inv
        (ObeliskV6.Bridges.Information.MemoryInvariant.shift a 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
        (ObeliskV6.Bridges.Information.MemoryInvariant.shift b 0 ObeliskV6.Bridges.Information.MemoryLadder.S1) ≤
      1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryLadder.bm004_boundary

/--
info: 'ObeliskV6.Bridges.Information.MemoryLadder.same_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryLadder.same_holonomy

/--
info: ObeliskV6.Bridges.Information.MemoryLadder.same_holonomy :
  (ObeliskV6.Bridges.Information.MemoryInvariant.shift (3 / 4) 0 ObeliskV6.Bridges.Information.MemoryLadder.S0).mul
        (ObeliskV6.Bridges.Information.MemoryInvariant.shift (3 / 4) 0 ObeliskV6.Bridges.Information.MemoryLadder.S1) =
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift 1 0 ObeliskV6.Bridges.Information.MemoryLadder.S0).mul
        (ObeliskV6.Bridges.Information.MemoryInvariant.shift (9 / 16) 0 ObeliskV6.Bridges.Information.MemoryLadder.S1) ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.sqc
          (ObeliskV6.Bridges.Information.MemoryInvariant.shift (3 / 4) 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
          (ObeliskV6.Bridges.Information.MemoryInvariant.shift (3 / 4) 0
            ObeliskV6.Bridges.Information.MemoryLadder.S1) =
        -81 / 64 ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.sqc
            (ObeliskV6.Bridges.Information.MemoryInvariant.shift 1 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
            (ObeliskV6.Bridges.Information.MemoryInvariant.shift (9 / 16) 0
              ObeliskV6.Bridges.Information.MemoryLadder.S1) =
          -81 / 64 ∧
        ObeliskV6.Bridges.Information.MemoryInvariant.inv
              (ObeliskV6.Bridges.Information.MemoryInvariant.shift (3 / 4) 0
                ObeliskV6.Bridges.Information.MemoryLadder.S0)
              (ObeliskV6.Bridges.Information.MemoryInvariant.shift (3 / 4) 0
                ObeliskV6.Bridges.Information.MemoryLadder.S1) =
            9 / 8 ∧
          ObeliskV6.Bridges.Information.MemoryInvariant.inv
              (ObeliskV6.Bridges.Information.MemoryInvariant.shift 1 0 ObeliskV6.Bridges.Information.MemoryLadder.S0)
              (ObeliskV6.Bridges.Information.MemoryInvariant.shift (9 / 16) 0
                ObeliskV6.Bridges.Information.MemoryLadder.S1) =
            324 / 337
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryLadder.same_holonomy

/--
info: 'ObeliskV6.Bridges.Information.MemoryLadder.duality_order_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryLadder.duality_order_four

/--
info: ObeliskV6.Bridges.Information.MemoryLadder.duality_order_four {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1)
  (h2 : ObeliskV6.Bridges.Information.MemoryInvariant.inv A B = 2) :
  (A.mul B).mul (A.mul B) = ObeliskV6.Bridges.Information.MemoryInvariant.neg ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryLadder.duality_order_four

/--
info: 'ObeliskV6.Bridges.Information.MemoryLadder.duality_order_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryLadder.duality_order_six

/--
info: ObeliskV6.Bridges.Information.MemoryLadder.duality_order_six {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1)
  (h3 : ObeliskV6.Bridges.Information.MemoryInvariant.inv A B = 3) :
  ((A.mul B).mul (A.mul B)).mul (A.mul B) =
    ObeliskV6.Bridges.Information.MemoryInvariant.neg ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryLadder.duality_order_six

/--
info: def ObeliskV6.Bridges.Information.MemoryLadder.hexB : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1 / 2, b := 1, c := 3 / 4, d := -1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryLadder.hexB

/--
info: 'ObeliskV6.Bridges.Information.MemoryLadder.hex_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryLadder.hex_witness

/--
info: ObeliskV6.Bridges.Information.MemoryLadder.hex_witness :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.Information.MemoryLadder.S0 ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.Information.MemoryLadder.hexB ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.g ObeliskV6.Bridges.Information.MemoryLadder.S0
            ObeliskV6.Bridges.Information.MemoryLadder.hexB =
          1 / 2 ∧
        ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.Information.MemoryLadder.S0
              ObeliskV6.Bridges.Information.MemoryLadder.hexB =
            3 ∧
          (ObeliskV6.Bridges.Information.MemoryLadder.S0.mul ObeliskV6.Bridges.Information.MemoryLadder.hexB).mul
                (ObeliskV6.Bridges.Information.MemoryLadder.S0.mul ObeliskV6.Bridges.Information.MemoryLadder.hexB) ≠
              ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
            ((ObeliskV6.Bridges.Information.MemoryLadder.S0.mul ObeliskV6.Bridges.Information.MemoryLadder.hexB).mul
                    (ObeliskV6.Bridges.Information.MemoryLadder.S0.mul
                      ObeliskV6.Bridges.Information.MemoryLadder.hexB)).mul
                (ObeliskV6.Bridges.Information.MemoryLadder.S0.mul ObeliskV6.Bridges.Information.MemoryLadder.hexB) ≠
              ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryLadder.hex_witness

/--
info: 'ObeliskV6.Bridges.Information.MemoryLadder.square_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryLadder.square_witness

/--
info: ObeliskV6.Bridges.Information.MemoryLadder.square_witness :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.Information.MemoryLadder.S0
        ObeliskV6.Bridges.Information.MemoryLadder.S1 =
      2 ∧
    (ObeliskV6.Bridges.Information.MemoryLadder.S0.mul ObeliskV6.Bridges.Information.MemoryLadder.S1).mul
        (ObeliskV6.Bridges.Information.MemoryLadder.S0.mul ObeliskV6.Bridges.Information.MemoryLadder.S1) ≠
      ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryLadder.square_witness
