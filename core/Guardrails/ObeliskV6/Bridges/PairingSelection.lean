import ObeliskV6.Bridges.PairingSelection

/-! # Guard entries for `ObeliskV6.Bridges.PairingSelection`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingSelection — `core/ObeliskV6/Bridges/PairingSelection.lean` -/

/--
info: def ObeliskV6.Bridges.PairingSelection.nc8List : List ObeliskV6.Bridges.PairingGram.Pairing :=
[[1, 0, 3, 2, 5, 4, 7, 6], [1, 0, 3, 2, 7, 6, 5, 4], [1, 0, 5, 4, 3, 2, 7, 6], [1, 0, 7, 4, 3, 6, 5, 2],
  [1, 0, 7, 6, 5, 4, 3, 2], [3, 2, 1, 0, 5, 4, 7, 6], [3, 2, 1, 0, 7, 6, 5, 4], [5, 2, 1, 4, 3, 0, 7, 6],
  [5, 4, 3, 2, 1, 0, 7, 6], [7, 2, 1, 4, 3, 6, 5, 0], [7, 2, 1, 6, 5, 4, 3, 0], [7, 4, 3, 2, 1, 6, 5, 0],
  [7, 6, 3, 2, 5, 4, 1, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.nc8List

/--
info: def ObeliskV6.Bridges.PairingSelection.loopTable8 : List (List Nat) :=
[[4, 3, 3, 2, 3, 3, 2, 2, 3, 1, 2, 2, 3, 2], [3, 4, 2, 3, 2, 2, 3, 1, 2, 2, 1, 3, 2, 1],
  [3, 2, 4, 3, 2, 2, 1, 3, 2, 2, 1, 1, 2, 3], [2, 3, 3, 4, 3, 1, 2, 2, 1, 3, 2, 2, 1, 2],
  [3, 2, 2, 3, 4, 2, 1, 1, 2, 2, 3, 1, 2, 1], [3, 2, 2, 1, 2, 4, 3, 3, 2, 2, 3, 1, 2, 1],
  [2, 3, 1, 2, 1, 3, 4, 2, 1, 3, 2, 2, 1, 2], [2, 1, 3, 2, 1, 3, 2, 4, 3, 3, 2, 2, 1, 2],
  [3, 2, 2, 1, 2, 2, 1, 3, 4, 2, 1, 3, 2, 1], [1, 2, 2, 3, 2, 2, 3, 3, 2, 4, 3, 3, 2, 3],
  [2, 1, 1, 2, 3, 3, 2, 2, 1, 3, 4, 2, 3, 2], [2, 3, 1, 2, 1, 1, 2, 2, 3, 3, 2, 4, 3, 2],
  [3, 2, 2, 1, 2, 2, 1, 1, 2, 2, 3, 3, 4, 3], [2, 1, 3, 2, 1, 1, 2, 2, 1, 3, 2, 2, 3, 4]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.loopTable8

/--
info: 'ObeliskV6.Bridges.PairingSelection.ncPairings_eight' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.ncPairings_eight

/--
info: ObeliskV6.Bridges.PairingSelection.ncPairings_eight :
  (ObeliskV6.Bridges.PairingGram.pairings 8).length = 105 ∧
    ObeliskV6.Bridges.PairingGram.ncPairings 8 = ObeliskV6.Bridges.PairingSelection.nc8List ∧
      ObeliskV6.Bridges.PairingSelection.nc8List.length = 14
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.ncPairings_eight

/--
info: 'ObeliskV6.Bridges.PairingSelection.loops_table_eight' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.loops_table_eight

/--
info: ObeliskV6.Bridges.PairingSelection.loops_table_eight :
  ObeliskV6.Bridges.PairingGram.loopTable (ObeliskV6.Bridges.PairingGram.ncPairings 8) =
    ObeliskV6.Bridges.PairingSelection.loopTable8
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.loops_table_eight

/--
info: structure ObeliskV6.Bridges.PairingSelection.Vec14 (R : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.PairingSelection.Vec14.x0 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x1 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x2 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x3 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x4 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x5 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x6 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x7 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x8 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x9 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x10 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x11 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x12 : R
  ObeliskV6.Bridges.PairingSelection.Vec14.x13 : R
constructor:
  ObeliskV6.Bridges.PairingSelection.Vec14.mk {R : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : R) :
    ObeliskV6.Bridges.PairingSelection.Vec14 R
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.Vec14

/--
info: structure ObeliskV6.Bridges.PairingSelection.Vec5 (R : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.PairingSelection.Vec5.x0 : R
  ObeliskV6.Bridges.PairingSelection.Vec5.x1 : R
  ObeliskV6.Bridges.PairingSelection.Vec5.x2 : R
  ObeliskV6.Bridges.PairingSelection.Vec5.x3 : R
  ObeliskV6.Bridges.PairingSelection.Vec5.x4 : R
constructor:
  ObeliskV6.Bridges.PairingSelection.Vec5.mk {R : Type} (x0 x1 x2 x3 x4 : R) : ObeliskV6.Bridges.PairingSelection.Vec5 R
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.Vec5

/--
info: def ObeliskV6.Bridges.PairingSelection.Vec14.get : {R : Type} →
  [Zero R] → ObeliskV6.Bridges.PairingSelection.Vec14 R → Nat → R :=
fun {R : Type} [Zero R] (v : ObeliskV6.Bridges.PairingSelection.Vec14 R) (x : Nat) =>
  match x with
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | 3 => v.x3
  | 4 => v.x4
  | 5 => v.x5
  | 6 => v.x6
  | 7 => v.x7
  | 8 => v.x8
  | 9 => v.x9
  | 10 => v.x10
  | 11 => v.x11
  | 12 => v.x12
  | 13 => v.x13
  | x => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.Vec14.get

/--
info: def ObeliskV6.Bridges.PairingSelection.Vec5.get : {R : Type} →
  [Zero R] → ObeliskV6.Bridges.PairingSelection.Vec5 R → Nat → R :=
fun {R : Type} [Zero R] (v : ObeliskV6.Bridges.PairingSelection.Vec5 R) (x : Nat) =>
  match x with
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | 3 => v.x3
  | 4 => v.x4
  | x => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.Vec5.get

/--
info: def ObeliskV6.Bridges.PairingSelection.tableQuad : {R : Type} →
  [Lean.Grind.CommRing R] → List (List Nat) → R → (Nat → R) → R :=
fun {R : Type} [Lean.Grind.CommRing R] (T : List (List Nat)) (d : R) (get : Nat → R) =>
  List.foldr
    (fun (i : Nat) (acc : R) =>
      have row := T.getD i [];
      List.foldr (fun (j : Nat) (r : R) => get i * d ^ row.getD j 0 * get j + r) 0 (List.range row.length) + acc)
    0 (List.range T.length)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.tableQuad

/--
info: def ObeliskV6.Bridges.PairingSelection.gram2Quad : {R : Type} → [Lean.Grind.CommRing R] → R → R → R → R :=
fun {R : Type} [Lean.Grind.CommRing R] (d x0 x1 : R) =>
  ObeliskV6.Bridges.PairingSelection.tableQuad
    (ObeliskV6.Bridges.PairingGram.loopTable [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]) d
    fun (x : Nat) =>
    match x with
    | 0 => x0
    | 1 => x1
    | x => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.gram2Quad

/--
info: def ObeliskV6.Bridges.PairingSelection.gram3Quad : {R : Type} →
  [Lean.Grind.CommRing R] → R → ObeliskV6.Bridges.PairingSelection.Vec5 R → R :=
fun {R : Type} [Lean.Grind.CommRing R] (d : R) (v : ObeliskV6.Bridges.PairingSelection.Vec5 R) =>
  ObeliskV6.Bridges.PairingSelection.tableQuad
    (ObeliskV6.Bridges.PairingGram.loopTable (ObeliskV6.Bridges.PairingGram.ncPairings 6)) d v.get
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.gram3Quad

/--
info: def ObeliskV6.Bridges.PairingSelection.gram4Quad : {R : Type} →
  [Lean.Grind.CommRing R] → R → ObeliskV6.Bridges.PairingSelection.Vec14 R → R :=
fun {R : Type} [Lean.Grind.CommRing R] (d : R) (v : ObeliskV6.Bridges.PairingSelection.Vec14 R) =>
  ObeliskV6.Bridges.PairingSelection.tableQuad
    (ObeliskV6.Bridges.PairingGram.loopTable (ObeliskV6.Bridges.PairingGram.ncPairings 8)) d v.get
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.gram4Quad

/--
info: def ObeliskV6.Bridges.PairingSelection.gram4Explicit : {R : Type} →
  [Lean.Grind.CommRing R] → R → ObeliskV6.Bridges.PairingSelection.Vec14 R → R :=
fun {R : Type} [Lean.Grind.CommRing R] (d : R) (v : ObeliskV6.Bridges.PairingSelection.Vec14 R) =>
  ObeliskV6.Bridges.PairingSelection.tableQuad ObeliskV6.Bridges.PairingSelection.loopTable8 d v.get
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.gram4Explicit

/--
info: 'ObeliskV6.Bridges.PairingSelection.gram4Quad_eq_explicit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.gram4Quad_eq_explicit

/--
info: ObeliskV6.Bridges.PairingSelection.gram4Quad_eq_explicit {R : Type} [Lean.Grind.CommRing R] (d : R)
  (v : ObeliskV6.Bridges.PairingSelection.Vec14 R) :
  ObeliskV6.Bridges.PairingSelection.gram4Quad d v = ObeliskV6.Bridges.PairingSelection.gram4Explicit d v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.gram4Quad_eq_explicit

/--
info: def ObeliskV6.Bridges.PairingSelection.jw4Vec : {R : Type} →
  [Lean.Grind.CommRing R] → R → ObeliskV6.Bridges.PairingSelection.Vec14 R :=
fun {R : Type} [Lean.Grind.CommRing R] (d : R) =>
  have s := d ^ 2 - 1;
  { x0 := d ^ 3, x1 := -d ^ 2, x2 := -s ^ 2, x3 := d * s, x4 := -s, x5 := -d ^ 2, x6 := d, x7 := d * s, x8 := -s,
    x9 := -d ^ 2 * s, x10 := d * s, x11 := d * s, x12 := -s ^ 2, x13 := d * s * (d ^ 2 - 2) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.jw4Vec

/--
info: 'ObeliskV6.Bridges.PairingSelection.jw4_quadForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.jw4_quadForm

/--
info: ObeliskV6.Bridges.PairingSelection.jw4_quadForm {R : Type} [Lean.Grind.CommRing R] (d : R) :
  ObeliskV6.Bridges.PairingSelection.gram4Quad d (ObeliskV6.Bridges.PairingSelection.jw4Vec d) =
    d ^ 2 * (d ^ 2 - 1) ^ 2 * (d ^ 2 - 2) ^ 2 * (d ^ 2 - d - 1) * (d ^ 2 + d - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.jw4_quadForm

/--
info: 'ObeliskV6.Bridges.PairingSelection.four_cell_psd_selects_ising' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.four_cell_psd_selects_ising

/--
info: ObeliskV6.Bridges.PairingSelection.four_cell_psd_selects_ising {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0] (d : K) (hd1 : 1 < d)
  (hdphi : d ^ 2 < d + 1)
  (hpsd : ∀ (v : ObeliskV6.Bridges.PairingSelection.Vec14 K), 0 ≤ ObeliskV6.Bridges.PairingSelection.gram4Quad d v) :
  d ^ 2 = 2 ∧ 2 / d ^ 2 - 1 = 0 ∧ 4 / d ^ 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.four_cell_psd_selects_ising

/--
info: 'ObeliskV6.Bridges.PairingSelection.four_cell_c_window_selects_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.four_cell_c_window_selects_zero

/--
info: ObeliskV6.Bridges.PairingSelection.four_cell_c_window_selects_zero {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0] (d c : K)
  (hd0 : 0 < d) (hc : c = 2 / d ^ 2 - 1) (hc_upper : c < 1) (hc_lower : (2 - c) ^ 2 < 5)
  (hpsd : ∀ (v : ObeliskV6.Bridges.PairingSelection.Vec14 K), 0 ≤ ObeliskV6.Bridges.PairingSelection.gram4Quad d v) :
  c = 0 ∧ d ^ 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.four_cell_c_window_selects_zero

/--
info: def ObeliskV6.Bridges.PairingSelection.isingForms4 : {R : Type} →
  [Lean.Grind.CommRing R] → R → ObeliskV6.Bridges.PairingSelection.Vec14 R → R × R × R × R × R × R × R × R :=
fun {R : Type} [Lean.Grind.CommRing R] (d : R) (v : ObeliskV6.Bridges.PairingSelection.Vec14 R) =>
  (4 * v.x0 + 2 * d * v.x1 + 2 * d * v.x2 + 2 * v.x3 + 2 * d * v.x4 + 2 * d * v.x5 + 2 * v.x6 + 2 * v.x7 +
                2 * d * v.x8 +
              d * v.x9 +
            2 * v.x10 +
          2 * v.x11 +
        2 * d * v.x12 +
      2 * v.x13,
    4 * v.x1 + 2 * d * v.x3 + 2 * d * v.x6 + 2 * v.x9 + 2 * d * v.x11,
    4 * v.x2 + 2 * d * v.x3 + 2 * d * v.x7 + 2 * v.x9 + 2 * d * v.x13,
    4 * v.x3 + 4 * d * v.x4 + 2 * d * v.x9 + 4 * v.x10,
    4 * v.x5 + 2 * d * v.x6 + 2 * d * v.x7 + 2 * v.x9 + 2 * d * v.x10, 4 * v.x6 + 2 * d * v.x9 + 4 * v.x13,
    4 * v.x7 + 4 * d * v.x8 + 2 * d * v.x9 + 4 * v.x11,
    4 * v.x9 + 4 * d * v.x10 + 4 * d * v.x11 + 8 * v.x12 + 4 * d * v.x13)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.isingForms4

/--
info: 'ObeliskV6.Bridges.PairingSelection.gram4_ising_sos_cleared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.gram4_ising_sos_cleared

/--
info: ObeliskV6.Bridges.PairingSelection.gram4_ising_sos_cleared {R : Type} [Lean.Grind.CommRing R] (d : R) (hd : d ^ 2 = 2)
  (v : ObeliskV6.Bridges.PairingSelection.Vec14 R) :
  match ObeliskV6.Bridges.PairingSelection.isingForms4 d v with
  | (F0, F1, F2, F3, F4, F5, F6, F7) =>
    32 * ObeliskV6.Bridges.PairingSelection.gram4Explicit d v =
      8 * F0 ^ 2 + 4 * F1 ^ 2 + 4 * F2 ^ 2 + 2 * F3 ^ 2 + 4 * F4 ^ 2 + 2 * F5 ^ 2 + 2 * F6 ^ 2 + F7 ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.gram4_ising_sos_cleared

/--
info: def ObeliskV6.Bridges.PairingSelection.isingForms : {K : Type} →
  [Lean.Grind.Field K] → K → ObeliskV6.Bridges.PairingSelection.Vec14 K → K × K × K × K × K × K × K × K :=
fun {K : Type} [Lean.Grind.Field K] (d : K) (v : ObeliskV6.Bridges.PairingSelection.Vec14 K) =>
  (v.x0 + d / 2 * v.x1 + d / 2 * v.x2 + 1 / 2 * v.x3 + d / 2 * v.x4 + d / 2 * v.x5 + 1 / 2 * v.x6 + 1 / 2 * v.x7 +
                d / 2 * v.x8 +
              d / 4 * v.x9 +
            1 / 2 * v.x10 +
          1 / 2 * v.x11 +
        d / 2 * v.x12 +
      1 / 2 * v.x13,
    v.x1 + d / 2 * v.x3 + d / 2 * v.x6 + 1 / 2 * v.x9 + d / 2 * v.x11,
    v.x2 + d / 2 * v.x3 + d / 2 * v.x7 + 1 / 2 * v.x9 + d / 2 * v.x13, v.x3 + d * v.x4 + d / 2 * v.x9 + v.x10,
    v.x5 + d / 2 * v.x6 + d / 2 * v.x7 + 1 / 2 * v.x9 + d / 2 * v.x10, v.x6 + d / 2 * v.x9 + v.x13,
    v.x7 + d * v.x8 + d / 2 * v.x9 + v.x11, v.x9 + d * v.x10 + d * v.x11 + 2 * v.x12 + d * v.x13)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.isingForms

/--
info: 'ObeliskV6.Bridges.PairingSelection.gram4_ising_sos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.gram4_ising_sos

/--
info: ObeliskV6.Bridges.PairingSelection.gram4_ising_sos {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (d : K)
  (hd : d ^ 2 = 2) (v : ObeliskV6.Bridges.PairingSelection.Vec14 K) :
  match ObeliskV6.Bridges.PairingSelection.isingForms d v with
  | (f0, f1, f2, f3, f4, f5, f6, f7) =>
    ObeliskV6.Bridges.PairingSelection.gram4Quad d v =
      4 * f0 ^ 2 + 2 * f1 ^ 2 + 2 * f2 ^ 2 + f3 ^ 2 + 2 * f4 ^ 2 + f5 ^ 2 + f6 ^ 2 + 1 / 2 * f7 ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.gram4_ising_sos

/--
info: 'ObeliskV6.Bridges.PairingSelection.sq_nonneg_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.sq_nonneg_field

/--
info: ObeliskV6.Bridges.PairingSelection.sq_nonneg_field {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (x : K) : 0 ≤ x ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.sq_nonneg_field

/--
info: 'ObeliskV6.Bridges.PairingSelection.sq_eq_zero_iff_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.sq_eq_zero_iff_field

/--
info: ObeliskV6.Bridges.PairingSelection.sq_eq_zero_iff_field {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (x : K) : x ^ 2 = 0 ↔ x = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.sq_eq_zero_iff_field

/--
info: 'ObeliskV6.Bridges.PairingSelection.four_cell_ising_psd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.four_cell_ising_psd_iff

/--
info: ObeliskV6.Bridges.PairingSelection.four_cell_ising_psd_iff {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0] (d : K) (hd1 : 1 < d)
  (hdphi : d ^ 2 < d + 1) :
  (∀ (v : ObeliskV6.Bridges.PairingSelection.Vec14 K), 0 ≤ ObeliskV6.Bridges.PairingSelection.gram4Quad d v) ↔ d ^ 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.four_cell_ising_psd_iff

/--
info: def ObeliskV6.Bridges.PairingSelection.isingRadicalLift : {K : Type} →
  [Lean.Grind.Field K] → K → K → K → K → K → K → K → ObeliskV6.Bridges.PairingSelection.Vec14 K :=
fun {K : Type} [Lean.Grind.Field K] (d x4 x8 x10 x11 x12 x13 : K) =>
  have x9 := -(d * x10 + d * x11 + 2 * x12 + d * x13);
  have x7 := -(d * x8 + d / 2 * x9 + x11);
  have x6 := -(d / 2 * x9 + x13);
  have x5 := -(d / 2 * x6 + d / 2 * x7 + 1 / 2 * x9 + d / 2 * x10);
  have x3 := -(d * x4 + d / 2 * x9 + x10);
  have x2 := -(d / 2 * x3 + d / 2 * x7 + 1 / 2 * x9 + d / 2 * x13);
  have x1 := -(d / 2 * x3 + d / 2 * x6 + 1 / 2 * x9 + d / 2 * x11);
  have x0 :=
    -(d / 2 * x1 + d / 2 * x2 + 1 / 2 * x3 + d / 2 * x4 + d / 2 * x5 + 1 / 2 * x6 + 1 / 2 * x7 + d / 2 * x8 +
                d / 4 * x9 +
              1 / 2 * x10 +
            1 / 2 * x11 +
          d / 2 * x12 +
        1 / 2 * x13);
  { x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7, x8 := x8, x9 := x9, x10 := x10,
    x11 := x11, x12 := x12, x13 := x13 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.isingRadicalLift

/--
info: 'ObeliskV6.Bridges.PairingSelection.gram4_ising_radical_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.gram4_ising_radical_six

/--
info: ObeliskV6.Bridges.PairingSelection.gram4_ising_radical_six {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0] (d : K)
  (hd : d ^ 2 = 2) (v : ObeliskV6.Bridges.PairingSelection.Vec14 K) :
  ObeliskV6.Bridges.PairingSelection.gram4Quad d v = 0 ↔
    v = ObeliskV6.Bridges.PairingSelection.isingRadicalLift d v.x4 v.x8 v.x10 v.x11 v.x12 v.x13
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.gram4_ising_radical_six

/--
info: def ObeliskV6.Bridges.PairingSelection.witnessThreeHalves : ObeliskV6.Bridges.PairingSelection.Vec14 Rat :=
{ x0 := 108, x1 := -72, x2 := -50, x3 := 60, x4 := -40, x5 := -72, x6 := 48, x7 := 60, x8 := -40, x9 := -90, x10 := 60,
  x11 := 60, x12 := -50, x13 := 15 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingSelection.witnessThreeHalves

/--
info: 'ObeliskV6.Bridges.PairingSelection.three_halves_gram2_sos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.three_halves_gram2_sos

/--
info: ObeliskV6.Bridges.PairingSelection.three_halves_gram2_sos (x0 x1 : Rat) :
  ObeliskV6.Bridges.PairingSelection.gram2Quad (3 / 2) x0 x1 = 9 / 4 * (x0 + 2 / 3 * x1) ^ 2 + 5 / 4 * x1 ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.three_halves_gram2_sos

/--
info: 'ObeliskV6.Bridges.PairingSelection.three_halves_gram3_sos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.three_halves_gram3_sos

/--
info: ObeliskV6.Bridges.PairingSelection.three_halves_gram3_sos (v : ObeliskV6.Bridges.PairingSelection.Vec5 Rat) :
  ObeliskV6.Bridges.PairingSelection.gram3Quad (3 / 2) v =
    27 / 8 * (v.x0 + 2 / 3 * v.x1 + 2 / 3 * v.x2 + 4 / 9 * v.x3 + 2 / 3 * v.x4) ^ 2 +
            15 / 8 * (v.x1 + 2 / 3 * v.x3) ^ 2 +
          15 / 8 * (v.x2 + 2 / 3 * v.x3) ^ 2 +
        25 / 24 * (v.x3 + 6 / 5 * v.x4) ^ 2 +
      3 / 8 * v.x4 ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.three_halves_gram3_sos

/--
info: 'ObeliskV6.Bridges.PairingSelection.three_halves_separates_three_from_four_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.three_halves_separates_three_from_four_cells

/--
info: ObeliskV6.Bridges.PairingSelection.three_halves_separates_three_from_four_cells :
  (1 < 3 / 2 ∧ (3 / 2) ^ 2 < 3 / 2 + 1 ∧ ObeliskV6.Bridges.PairingGram.gramC (3 / 2) = -1 / 9) ∧
    (∀ (x0 x1 : Rat),
        0 ≤ ObeliskV6.Bridges.PairingSelection.gram2Quad (3 / 2) x0 x1 ∧
          (ObeliskV6.Bridges.PairingSelection.gram2Quad (3 / 2) x0 x1 = 0 ↔ x0 = 0 ∧ x1 = 0)) ∧
      (∀ (v : ObeliskV6.Bridges.PairingSelection.Vec5 Rat),
          0 ≤ ObeliskV6.Bridges.PairingSelection.gram3Quad (3 / 2) v ∧
            (ObeliskV6.Bridges.PairingSelection.gram3Quad (3 / 2) v = 0 ↔
              v = { x0 := 0, x1 := 0, x2 := 0, x3 := 0, x4 := 0 })) ∧
        ObeliskV6.Bridges.PairingSelection.gram4Quad (3 / 2) ObeliskV6.Bridges.PairingSelection.witnessThreeHalves =
          -2475 / 16
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.three_halves_separates_three_from_four_cells

/--
info: 'ObeliskV6.Bridges.PairingSelection.gram4_pivots_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingSelection.gram4_pivots_product

/--
info: ObeliskV6.Bridges.PairingSelection.gram4_pivots_product {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (d : K)
  (hd0 : d ≠ 0) (hd1 : d ^ 2 - 1 ≠ 0) :
  have s := d ^ 2 - 1;
  d ^ 4 * (d ^ 2 * s) * (d ^ 2 * s) * s ^ 2 * (d ^ 2 * (d ^ 2 - 2)) * (d ^ 2 * s) * s ^ 2 * s ^ 2 *
                (d ^ 2 * (d ^ 2 - 2)) *
              (s ^ 3 / d ^ 2) *
            (s * (d ^ 2 - 2)) *
          (s * (d ^ 2 - 2)) *
        (d ^ 2 * (d ^ 2 - 2) ^ 2 / s) *
      (d ^ 4 - 3 * d ^ 2 + 1) =
    d ^ 14 * (d ^ 2 - 1) ^ 13 * (d ^ 2 - 2) ^ 6 * (d ^ 4 - 3 * d ^ 2 + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingSelection.gram4_pivots_product
