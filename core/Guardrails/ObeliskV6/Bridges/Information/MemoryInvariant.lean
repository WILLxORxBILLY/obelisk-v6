import ObeliskV6.Bridges.Information.MemoryInvariant

/-! # Guard entries for `ObeliskV6.Bridges.Information.MemoryInvariant`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.MemoryInvariant — `core/ObeliskV6/Bridges/Information/MemoryInvariant.lean` -/

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.sub : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := M.a - N.a, b := M.b - N.b, c := M.c - N.c, d := M.d - N.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.sub

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.add : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := M.a + N.a, b := M.b + N.b, c := M.c + N.c, d := M.d + N.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.add

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.neg : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => { a := -M.a, b := -M.b, c := -M.c, d := -M.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.neg

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.trace : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a + M.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.trace

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.shift : Rat →
  Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (l m : Rat) (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := l * M.a + m, b := l * M.b, c := l * M.c, d := l * M.d + m }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.shift

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.comm : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  ObeliskV6.Bridges.Information.MemoryInvariant.sub (A.mul B) (B.mul A)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.comm

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.sqc : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  -ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.comm A B)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.sqc

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.inv : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  ObeliskV6.Bridges.Information.MemoryInvariant.trace
      ((ObeliskV6.Bridges.Information.MemoryInvariant.comm A B).mul
        (ObeliskV6.Bridges.Information.MemoryInvariant.comm A B)) /
    (2 * ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.sub B A))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.inv

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  ObeliskV6.Bridges.Information.MemoryInvariant.trace (A.mul B) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.g

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.comm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.comm_sq

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.comm_sq (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  (ObeliskV6.Bridges.Information.MemoryInvariant.comm A B).mul
      (ObeliskV6.Bridges.Information.MemoryInvariant.comm A B) =
    { a := ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B, b := 0, c := 0,
      d := ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.comm_sq

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.trace_comm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.trace_comm_sq

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.trace_comm_sq (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.trace
      ((ObeliskV6.Bridges.Information.MemoryInvariant.comm A B).mul
        (ObeliskV6.Bridges.Information.MemoryInvariant.comm A B)) =
    2 * ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.trace_comm_sq

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.inv_eq

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.inv_eq (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv A B =
    ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B /
      ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.sub B A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.inv_eq

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.sqc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.sqc_eq

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.sqc_eq (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h : ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.sub B A) ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B =
    ObeliskV6.Bridges.Information.MemoryInvariant.inv A B *
      ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.sub B A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.sqc_eq

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.inv_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.inv_shift

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.inv_shift (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (l m : Rat)
  (hl : l ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv (ObeliskV6.Bridges.Information.MemoryInvariant.shift l m A)
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift l m B) =
    l * l * ObeliskV6.Bridges.Information.MemoryInvariant.inv A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.inv_shift

/--
info: structure ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality (A : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) : Prop
number of parameters: 1
fields:
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality.traceless : A.d = -A.a
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality.square : A.a * A.a + A.b * A.c = 1
constructor:
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality.mk {A : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
    (traceless : A.d = -A.a) (square : A.a * A.a + A.b * A.c = 1) :
    ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_det_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_det_sub

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_det_sub {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B) :
  ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.sub B A) =
    2 * (ObeliskV6.Bridges.Information.MemoryInvariant.g A B - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_det_sub

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc_g

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc_g {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B) :
  ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B =
    4 * (ObeliskV6.Bridges.Information.MemoryInvariant.g A B * ObeliskV6.Bridges.Information.MemoryInvariant.g A B - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc_g

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv A B = 2 * (1 + ObeliskV6.Bridges.Information.MemoryInvariant.g A B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_det_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_det_add

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_det_add {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv A B =
    -ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.add A B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_det_add

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B =
    ObeliskV6.Bridges.Information.MemoryInvariant.inv A B * (ObeliskV6.Bridges.Information.MemoryInvariant.inv A B - 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_sqc

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.neg_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.neg_duality

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.neg_duality {B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B) :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality (ObeliskV6.Bridges.Information.MemoryInvariant.neg B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.neg_duality

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.g_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.g_neg

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.g_neg (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.g A (ObeliskV6.Bridges.Information.MemoryInvariant.neg B) =
    -ObeliskV6.Bridges.Information.MemoryInvariant.g A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.g_neg

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_add_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_add_neg

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_add_neg {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1)
  (h' : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ -1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv A B +
      ObeliskV6.Bridges.Information.MemoryInvariant.inv A (ObeliskV6.Bridges.Information.MemoryInvariant.neg B) =
    4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_add_neg

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_mul_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_mul_neg

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_mul_neg {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1)
  (h' : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ -1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv A B *
      ObeliskV6.Bridges.Information.MemoryInvariant.inv A (ObeliskV6.Bridges.Information.MemoryInvariant.neg B) =
    -ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_inv_mul_neg

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_elliptic_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_elliptic_iff

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_elliptic_iff {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B ≤ 0 ↔
    0 ≤ ObeliskV6.Bridges.Information.MemoryInvariant.inv A B ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.inv A B ≤ 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_elliptic_iff

/--
info: structure ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj (P : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  Prop
number of parameters: 1
fields:
  ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj.trace_one : P.a + P.d = 1
  ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj.idem : P.mul P = P
constructor:
  ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj.mk {P : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
    (trace_one : P.a + P.d = 1) (idem : P.mul P = P) : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj P
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.proj_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.proj_entry

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.proj_entry {P : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hP : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj P) : P.a * P.a + P.b * P.c = P.a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.proj_entry

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.proj_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.proj_duality

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.proj_duality {P : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hP : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj P) :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality (ObeliskV6.Bridges.Information.MemoryInvariant.shift 2 (-1) P)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.proj_duality

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.proj_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.proj_trace

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.proj_trace {P Q : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hP : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj P)
  (hQ : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj Q) :
  ObeliskV6.Bridges.Information.MemoryInvariant.g (ObeliskV6.Bridges.Information.MemoryInvariant.shift 2 (-1) P)
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift 2 (-1) Q) =
    2 * ObeliskV6.Bridges.Information.MemoryInvariant.trace (P.mul Q) - 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.proj_trace

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.proj_shift_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.proj_shift_back

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.proj_shift_back (P : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.shift (1 / 2) (1 / 2)
      (ObeliskV6.Bridges.Information.MemoryInvariant.shift 2 (-1) P) =
    P
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.proj_shift_back

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.proj_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.proj_inv

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.proj_inv {P Q : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hP : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj P)
  (hQ : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj Q)
  (h : ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.sub Q P) ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv P Q = ObeliskV6.Bridges.Information.MemoryInvariant.trace (P.mul Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.proj_inv

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.proj_sqc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.proj_sqc

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.proj_sqc {P Q : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hP : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj P)
  (hQ : ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj Q)
  (h : ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.sub Q P) ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.sqc P Q =
    -(ObeliskV6.Bridges.Information.MemoryInvariant.trace (P.mul Q) *
        (1 - ObeliskV6.Bridges.Information.MemoryInvariant.trace (P.mul Q)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.proj_sqc

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.duality_order_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.duality_order_three

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.duality_order_three {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1)
  (h1 : ObeliskV6.Bridges.Information.MemoryInvariant.inv A B = 1) :
  ((A.mul B).mul (A.mul B)).mul (A.mul B) = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.duality_order_three

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.t23 : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := -1, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.t23

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.t13 : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := -1, b := 0, c := -1, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.t13

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_dualities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_dualities

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_dualities :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.Information.MemoryInvariant.t23 ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.Information.MemoryInvariant.t13
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_dualities

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_inv

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_inv :
  ObeliskV6.Bridges.Information.MemoryInvariant.g ObeliskV6.Bridges.Information.MemoryInvariant.t23
        ObeliskV6.Bridges.Information.MemoryInvariant.t13 =
      -1 / 2 ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.Information.MemoryInvariant.t23
        ObeliskV6.Bridges.Information.MemoryInvariant.t13 =
      1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_inv

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_order_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_order_three

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_order_three :
  ObeliskV6.Bridges.Information.MemoryInvariant.t23.mul ObeliskV6.Bridges.Information.MemoryInvariant.t13 ≠
      ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
    ((ObeliskV6.Bridges.Information.MemoryInvariant.t23.mul ObeliskV6.Bridges.Information.MemoryInvariant.t13).mul
            (ObeliskV6.Bridges.Information.MemoryInvariant.t23.mul
              ObeliskV6.Bridges.Information.MemoryInvariant.t13)).mul
        (ObeliskV6.Bridges.Information.MemoryInvariant.t23.mul ObeliskV6.Bridges.Information.MemoryInvariant.t13) =
      ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_order_three

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.regime_elliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.regime_elliptic

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.regime_elliptic (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hd : ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.MemoryInvariant.sub B A) < 0)
  (hI : 0 < ObeliskV6.Bridges.Information.MemoryInvariant.inv A B) :
  ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.regime_elliptic

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.pathA : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1 / 2, b := -3 / 4, c := -1 / 4, d := -1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.pathA

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.pathB : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := -1 / 2, c := -1 / 2, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.pathB

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.path_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.path_witness

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.path_witness :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.Information.MemoryInvariant.pathA
        ObeliskV6.Bridges.Information.MemoryInvariant.pathB =
      1 ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.sqc ObeliskV6.Bridges.Information.MemoryInvariant.pathA
          ObeliskV6.Bridges.Information.MemoryInvariant.pathB =
        -3 / 16 ∧
      ObeliskV6.Forms.HarmonicQuadruple.det
          (ObeliskV6.Bridges.Information.MemoryInvariant.sub ObeliskV6.Bridges.Information.MemoryInvariant.pathB
            ObeliskV6.Bridges.Information.MemoryInvariant.pathA) =
        -3 / 16
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.path_witness

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.commuting_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.commuting_witness

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.commuting_witness :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv { a := 2, b := 1, c := 0, d := 3 }
        { a := 5, b := 5, c := 0, d := 10 } =
      0 ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.sqc { a := 2, b := 1, c := 0, d := 3 }
        { a := 5, b := 5, c := 0, d := 10 } =
      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.commuting_witness

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.pair : Rat × Rat → Rat × Rat → Rat :=
fun (φ x : Rat × Rat) => φ.fst * x.fst + φ.snd * x.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.pair

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.idem : Rat × Rat →
  Rat × Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (u φ : Rat × Rat) => { a := u.fst * φ.fst, b := u.fst * φ.snd, c := u.snd * φ.fst, d := u.snd * φ.snd }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.idem

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.idem_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.idem_proj

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.idem_proj {u φ : Rat × Rat}
  (h : ObeliskV6.Bridges.Information.MemoryInvariant.pair φ u = 1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj (ObeliskV6.Bridges.Information.MemoryInvariant.idem u φ)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.idem_proj

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.trace_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.trace_idem

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.trace_idem (u φ v ψ : Rat × Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.trace
      ((ObeliskV6.Bridges.Information.MemoryInvariant.idem u φ).mul
        (ObeliskV6.Bridges.Information.MemoryInvariant.idem v ψ)) =
    ObeliskV6.Bridges.Information.MemoryInvariant.pair φ v * ObeliskV6.Bridges.Information.MemoryInvariant.pair ψ u
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.trace_idem

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.along : Rat × Rat →
  Rat × Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (u k : Rat × Rat) =>
  ObeliskV6.Bridges.Information.MemoryInvariant.idem u
    (-k.snd / ObeliskV6.Forms.HarmonicQuadruple.bracket k u, k.fst / ObeliskV6.Forms.HarmonicQuadruple.bracket k u)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.along

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.along_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.along_proj

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.along_proj {u k : Rat × Rat}
  (h : ObeliskV6.Forms.HarmonicQuadruple.bracket k u ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj (ObeliskV6.Bridges.Information.MemoryInvariant.along u k)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.along_proj

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.trace_along' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.trace_along

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.trace_along {u v k l : Rat × Rat}
  (hk : ObeliskV6.Forms.HarmonicQuadruple.bracket k u ≠ 0) (hl : ObeliskV6.Forms.HarmonicQuadruple.bracket l v ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.trace
      ((ObeliskV6.Bridges.Information.MemoryInvariant.along u k).mul
        (ObeliskV6.Bridges.Information.MemoryInvariant.along v l)) =
    ObeliskV6.Forms.PortCrossRatio.crossRatio k l v u
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.trace_along

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.inv_along' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.inv_along

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.inv_along {u v k l : Rat × Rat}
  (hk : ObeliskV6.Forms.HarmonicQuadruple.bracket k u ≠ 0) (hl : ObeliskV6.Forms.HarmonicQuadruple.bracket l v ≠ 0)
  (h :
    ObeliskV6.Forms.HarmonicQuadruple.det
        (ObeliskV6.Bridges.Information.MemoryInvariant.sub (ObeliskV6.Bridges.Information.MemoryInvariant.along v l)
          (ObeliskV6.Bridges.Information.MemoryInvariant.along u k)) ≠
      0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv (ObeliskV6.Bridges.Information.MemoryInvariant.along u k)
      (ObeliskV6.Bridges.Information.MemoryInvariant.along v l) =
    ObeliskV6.Forms.PortCrossRatio.crossRatio k l v u
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.inv_along

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.gdot : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  Rat × Rat → Rat × Rat → Rat :=
fun (G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (u v : Rat × Rat) =>
  u.fst * (G.a * v.fst + G.b * v.snd) + u.snd * (G.c * v.fst + G.d * v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.gdot

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.gproj : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  Rat × Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (u : Rat × Rat) =>
  ObeliskV6.Bridges.Information.MemoryInvariant.idem u
    ((G.a * u.fst + G.c * u.snd) / ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u,
      (G.b * u.fst + G.d * u.snd) / ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.gproj

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.gproj_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.gproj_pair

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.gproj_pair (G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (u x : Rat × Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.pair
      ((G.a * u.fst + G.c * u.snd) / ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u,
        (G.b * u.fst + G.d * u.snd) / ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u)
      x =
    ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u x / ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.gproj_pair

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.gproj_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.gproj_proj

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.gproj_proj {G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat} {u : Rat × Rat}
  (hn : ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u ≠ 0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsRankOneProj (ObeliskV6.Bridges.Information.MemoryInvariant.gproj G u)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.gproj_proj

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.gproj_selfAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.gproj_selfAdjoint

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.gproj_selfAdjoint {G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  {u : Rat × Rat} (hG : G.b = G.c) :
  (G.mul (ObeliskV6.Bridges.Information.MemoryInvariant.gproj G u)).b =
    (G.mul (ObeliskV6.Bridges.Information.MemoryInvariant.gproj G u)).c
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.gproj_selfAdjoint

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.trace_gproj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.trace_gproj

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.trace_gproj {G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  {u v : Rat × Rat} (hG : G.b = G.c) :
  ObeliskV6.Bridges.Information.MemoryInvariant.trace
      ((ObeliskV6.Bridges.Information.MemoryInvariant.gproj G u).mul
        (ObeliskV6.Bridges.Information.MemoryInvariant.gproj G v)) =
    ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u v *
        ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u v /
      (ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u *
        ObeliskV6.Bridges.Information.MemoryInvariant.gdot G v v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.trace_gproj

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.gram_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.gram_gap

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.gram_gap {G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat} (hG : G.b = G.c)
  (u v : Rat × Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u * ObeliskV6.Bridges.Information.MemoryInvariant.gdot G v v -
      ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u v *
        ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u v =
    ObeliskV6.Forms.HarmonicQuadruple.det G *
      (ObeliskV6.Forms.HarmonicQuadruple.bracket u v * ObeliskV6.Forms.HarmonicQuadruple.bracket u v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.gram_gap

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.inv_gproj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.inv_gproj

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.inv_gproj {G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat} {u v : Rat × Rat}
  (hG : G.b = G.c) (hu : ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u ≠ 0)
  (hv : ObeliskV6.Bridges.Information.MemoryInvariant.gdot G v v ≠ 0)
  (h :
    ObeliskV6.Forms.HarmonicQuadruple.det
        (ObeliskV6.Bridges.Information.MemoryInvariant.sub (ObeliskV6.Bridges.Information.MemoryInvariant.gproj G v)
          (ObeliskV6.Bridges.Information.MemoryInvariant.gproj G u)) ≠
      0) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv (ObeliskV6.Bridges.Information.MemoryInvariant.gproj G u)
      (ObeliskV6.Bridges.Information.MemoryInvariant.gproj G v) =
    ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u v *
        ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u v /
      (ObeliskV6.Bridges.Information.MemoryInvariant.gdot G u u *
        ObeliskV6.Bridges.Information.MemoryInvariant.gdot G v v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.inv_gproj

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.gproj_euclid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.gproj_euclid

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.gproj_euclid (u v : Rat × Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.gdot ObeliskV6.Forms.HarmonicQuadruple.M2.one u v =
      u.fst * v.fst + u.snd * v.snd ∧
    (ObeliskV6.Bridges.Information.MemoryInvariant.gproj ObeliskV6.Forms.HarmonicQuadruple.M2.one u).b =
      (ObeliskV6.Bridges.Information.MemoryInvariant.gproj ObeliskV6.Forms.HarmonicQuadruple.M2.one u).c
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.gproj_euclid

/--
info: def ObeliskV6.Bridges.Information.MemoryInvariant.varUniform : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 2 / 9, b := -1 / 9, c := -1 / 9, d := 2 / 9 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.MemoryInvariant.varUniform

/--
info: 'ObeliskV6.Bridges.Information.MemoryInvariant.path_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.MemoryInvariant.path_gates

/--
info: ObeliskV6.Bridges.Information.MemoryInvariant.path_gates :
  ObeliskV6.Bridges.Information.MemoryInvariant.pathA.b ≠ ObeliskV6.Bridges.Information.MemoryInvariant.pathA.c ∧
    (ObeliskV6.Bridges.Information.MemoryInvariant.varUniform.mul
            ObeliskV6.Bridges.Information.MemoryInvariant.pathA).b =
        (ObeliskV6.Bridges.Information.MemoryInvariant.varUniform.mul
            ObeliskV6.Bridges.Information.MemoryInvariant.pathA).c ∧
      (ObeliskV6.Bridges.Information.MemoryInvariant.varUniform.mul
              ObeliskV6.Bridges.Information.MemoryInvariant.pathB).b =
          (ObeliskV6.Bridges.Information.MemoryInvariant.varUniform.mul
              ObeliskV6.Bridges.Information.MemoryInvariant.pathB).c ∧
        ObeliskV6.Bridges.Information.MemoryInvariant.sub
              (ObeliskV6.Bridges.Information.MemoryInvariant.sub ObeliskV6.Forms.HarmonicQuadruple.M2.one
                ObeliskV6.Bridges.Information.MemoryInvariant.pathA)
              (ObeliskV6.Bridges.Information.MemoryInvariant.shift (-1) 0
                (ObeliskV6.Bridges.Information.MemoryInvariant.sub ObeliskV6.Bridges.Information.MemoryInvariant.pathB
                  ObeliskV6.Bridges.Information.MemoryInvariant.pathA)) =
            ObeliskV6.Bridges.Information.MemoryInvariant.shift 2 0
              (ObeliskV6.Bridges.Information.MemoryInvariant.gproj
                ObeliskV6.Bridges.Information.MemoryInvariant.varUniform (1, 2)) ∧
          ObeliskV6.Bridges.Information.MemoryInvariant.sub
                (ObeliskV6.Bridges.Information.MemoryInvariant.sub ObeliskV6.Forms.HarmonicQuadruple.M2.one
                  ObeliskV6.Bridges.Information.MemoryInvariant.pathA)
                (ObeliskV6.Bridges.Information.MemoryInvariant.shift 3 0
                  (ObeliskV6.Bridges.Information.MemoryInvariant.sub ObeliskV6.Bridges.Information.MemoryInvariant.pathB
                    ObeliskV6.Bridges.Information.MemoryInvariant.pathA)) =
              ObeliskV6.Bridges.Information.MemoryInvariant.shift 2 0
                (ObeliskV6.Bridges.Information.MemoryInvariant.gproj
                  ObeliskV6.Bridges.Information.MemoryInvariant.varUniform (2, 1)) ∧
            ObeliskV6.Bridges.Information.MemoryInvariant.trace
                  ((ObeliskV6.Bridges.Information.MemoryInvariant.gproj
                        ObeliskV6.Bridges.Information.MemoryInvariant.varUniform (1, 2)).mul
                    (ObeliskV6.Bridges.Information.MemoryInvariant.gproj
                      ObeliskV6.Bridges.Information.MemoryInvariant.varUniform (2, 1))) =
                1 / 4 ∧
              ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.Information.MemoryInvariant.pathA
                  ObeliskV6.Bridges.Information.MemoryInvariant.pathB =
                2 * 2 * (1 / 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.MemoryInvariant.path_gates
