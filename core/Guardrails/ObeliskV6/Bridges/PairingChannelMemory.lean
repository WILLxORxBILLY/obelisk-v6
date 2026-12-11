import ObeliskV6.Bridges.PairingChannelMemory

/-! # Guard entries for `ObeliskV6.Bridges.PairingChannelMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingChannelMemory — `core/ObeliskV6/Bridges/PairingChannelMemory.lean` -/

/--
info: def ObeliskV6.Bridges.PairingChannelMemory.sub : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.HarmonicQuadruple.M2 K →
      ObeliskV6.Forms.HarmonicQuadruple.M2 K → ObeliskV6.Forms.HarmonicQuadruple.M2 K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K) =>
  { a := A.a - B.a, b := A.b - B.b, c := A.c - B.c, d := A.d - B.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingChannelMemory.sub

/--
info: def ObeliskV6.Bridges.PairingChannelMemory.add : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.HarmonicQuadruple.M2 K →
      ObeliskV6.Forms.HarmonicQuadruple.M2 K → ObeliskV6.Forms.HarmonicQuadruple.M2 K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K) =>
  { a := A.a + B.a, b := A.b + B.b, c := A.c + B.c, d := A.d + B.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingChannelMemory.add

/--
info: def ObeliskV6.Bridges.PairingChannelMemory.det : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.HarmonicQuadruple.M2 K → K :=
fun {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.HarmonicQuadruple.M2 K) => A.a * A.d - A.b * A.c
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingChannelMemory.det

/--
info: def ObeliskV6.Bridges.PairingChannelMemory.trace : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.HarmonicQuadruple.M2 K → K :=
fun {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.HarmonicQuadruple.M2 K) => A.a + A.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingChannelMemory.trace

/--
info: def ObeliskV6.Bridges.PairingChannelMemory.comm : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.HarmonicQuadruple.M2 K →
      ObeliskV6.Forms.HarmonicQuadruple.M2 K → ObeliskV6.Forms.HarmonicQuadruple.M2 K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K) =>
  ObeliskV6.Bridges.PairingChannelMemory.sub (A.mul B) (B.mul A)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingChannelMemory.comm

/--
info: def ObeliskV6.Bridges.PairingChannelMemory.invariant : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.HarmonicQuadruple.M2 K → ObeliskV6.Forms.HarmonicQuadruple.M2 K → K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K) =>
  ObeliskV6.Bridges.PairingChannelMemory.trace
      ((ObeliskV6.Bridges.PairingChannelMemory.comm A B).mul (ObeliskV6.Bridges.PairingChannelMemory.comm A B)) /
    (2 * ObeliskV6.Bridges.PairingChannelMemory.det (ObeliskV6.Bridges.PairingChannelMemory.sub B A))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingChannelMemory.invariant

/--
info: def ObeliskV6.Bridges.PairingChannelMemory.overlap : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.HarmonicQuadruple.M2 K → ObeliskV6.Forms.HarmonicQuadruple.M2 K → K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K) =>
  ObeliskV6.Bridges.PairingChannelMemory.trace (A.mul B) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingChannelMemory.overlap

/--
info: structure ObeliskV6.Bridges.PairingChannelMemory.Duality {K : Type} [Lean.Grind.Field K]
  (A : ObeliskV6.Forms.HarmonicQuadruple.M2 K) : Prop
number of parameters: 3
fields:
  ObeliskV6.Bridges.PairingChannelMemory.Duality.traceless : A.d = -A.a
  ObeliskV6.Bridges.PairingChannelMemory.Duality.square : A.a * A.a + A.b * A.c = 1
constructor:
  ObeliskV6.Bridges.PairingChannelMemory.Duality.mk {K : Type} [Lean.Grind.Field K]
    {A : ObeliskV6.Forms.HarmonicQuadruple.M2 K} (traceless : A.d = -A.a) (square : A.a * A.a + A.b * A.c = 1) :
    ObeliskV6.Bridges.PairingChannelMemory.Duality A
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingChannelMemory.Duality

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.duality_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.duality_square

/--
info: ObeliskV6.Bridges.PairingChannelMemory.duality_square {K : Type} [Lean.Grind.Field K]
  {A : ObeliskV6.Forms.HarmonicQuadruple.M2 K} (hA : ObeliskV6.Bridges.PairingChannelMemory.Duality A) :
  A.mul A = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.duality_square

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.trace_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.trace_comm

/--
info: ObeliskV6.Bridges.PairingChannelMemory.trace_comm {K : Type} [Lean.Grind.Field K]
  (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K) :
  ObeliskV6.Bridges.PairingChannelMemory.trace (A.mul B) = ObeliskV6.Bridges.PairingChannelMemory.trace (B.mul A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.trace_comm

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.comm_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.comm_square

/--
info: ObeliskV6.Bridges.PairingChannelMemory.comm_square {K : Type} [Lean.Grind.Field K]
  (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K) :
  (ObeliskV6.Bridges.PairingChannelMemory.comm A B).mul (ObeliskV6.Bridges.PairingChannelMemory.comm A B) =
    { a := -ObeliskV6.Bridges.PairingChannelMemory.det (ObeliskV6.Bridges.PairingChannelMemory.comm A B), b := 0,
      c := 0, d := -ObeliskV6.Bridges.PairingChannelMemory.det (ObeliskV6.Bridges.PairingChannelMemory.comm A B) }
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.comm_square

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.invariant_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.invariant_eq

/--
info: ObeliskV6.Bridges.PairingChannelMemory.invariant_eq {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K) :
  ObeliskV6.Bridges.PairingChannelMemory.invariant A B =
    -ObeliskV6.Bridges.PairingChannelMemory.det (ObeliskV6.Bridges.PairingChannelMemory.comm A B) /
      ObeliskV6.Bridges.PairingChannelMemory.det (ObeliskV6.Bridges.PairingChannelMemory.sub B A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.invariant_eq

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.duality_det_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.duality_det_sub

/--
info: ObeliskV6.Bridges.PairingChannelMemory.duality_det_sub {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K} (hA : ObeliskV6.Bridges.PairingChannelMemory.Duality A)
  (hB : ObeliskV6.Bridges.PairingChannelMemory.Duality B) :
  ObeliskV6.Bridges.PairingChannelMemory.det (ObeliskV6.Bridges.PairingChannelMemory.sub B A) =
    2 * (ObeliskV6.Bridges.PairingChannelMemory.overlap A B - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.duality_det_sub

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.duality_comm_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.duality_comm_det

/--
info: ObeliskV6.Bridges.PairingChannelMemory.duality_comm_det {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K} (hA : ObeliskV6.Bridges.PairingChannelMemory.Duality A)
  (hB : ObeliskV6.Bridges.PairingChannelMemory.Duality B) :
  -ObeliskV6.Bridges.PairingChannelMemory.det (ObeliskV6.Bridges.PairingChannelMemory.comm A B) =
    4 * (ObeliskV6.Bridges.PairingChannelMemory.overlap A B * ObeliskV6.Bridges.PairingChannelMemory.overlap A B - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.duality_comm_det

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.duality_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.duality_invariant

/--
info: ObeliskV6.Bridges.PairingChannelMemory.duality_invariant {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 K} (hA : ObeliskV6.Bridges.PairingChannelMemory.Duality A)
  (hB : ObeliskV6.Bridges.PairingChannelMemory.Duality B) (h : ObeliskV6.Bridges.PairingChannelMemory.overlap A B ≠ 1) :
  ObeliskV6.Bridges.PairingChannelMemory.invariant A B = 2 * (1 + ObeliskV6.Bridges.PairingChannelMemory.overlap A B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.duality_invariant

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.anticomm_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.anticomm_overlap

/--
info: ObeliskV6.Bridges.PairingChannelMemory.anticomm_overlap {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 K) (c : K)
  (h : ObeliskV6.Bridges.PairingChannelMemory.add (X.mul Z) (Z.mul X) = { a := 2 * c, b := 0, c := 0, d := 2 * c }) :
  ObeliskV6.Bridges.PairingChannelMemory.overlap X Z = c
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.anticomm_overlap

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.channel_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.channel_memory

/--
info: ObeliskV6.Bridges.PairingChannelMemory.channel_memory {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (d : K)
  (hd : d ≠ 0) (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 K) (hX : ObeliskV6.Bridges.PairingChannelMemory.Duality X)
  (hZ : ObeliskV6.Bridges.PairingChannelMemory.Duality Z)
  (hanti :
    ObeliskV6.Bridges.PairingChannelMemory.add (X.mul Z) (Z.mul X) =
      { a := 2 * (2 / (d * d) - 1), b := 0, c := 0, d := 2 * (2 / (d * d) - 1) })
  (hnd : d * d ≠ 1) :
  ObeliskV6.Bridges.PairingChannelMemory.overlap X Z = 2 / (d * d) - 1 ∧
    ObeliskV6.Bridges.PairingChannelMemory.invariant X Z = 4 / (d * d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.channel_memory

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.rat_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.rat_sub

/--
info: ObeliskV6.Bridges.PairingChannelMemory.rat_sub (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.PairingChannelMemory.sub A B = ObeliskV6.Bridges.Information.MemoryInvariant.sub A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.rat_sub

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.rat_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.rat_add

/--
info: ObeliskV6.Bridges.PairingChannelMemory.rat_add (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.PairingChannelMemory.add A B = ObeliskV6.Bridges.Information.MemoryInvariant.add A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.rat_add

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.rat_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.rat_det

/--
info: ObeliskV6.Bridges.PairingChannelMemory.rat_det (A : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.PairingChannelMemory.det A = ObeliskV6.Forms.HarmonicQuadruple.det A
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.rat_det

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.rat_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.rat_trace

/--
info: ObeliskV6.Bridges.PairingChannelMemory.rat_trace (A : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.PairingChannelMemory.trace A = ObeliskV6.Bridges.Information.MemoryInvariant.trace A
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.rat_trace

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.rat_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.rat_comm

/--
info: ObeliskV6.Bridges.PairingChannelMemory.rat_comm (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.PairingChannelMemory.comm A B = ObeliskV6.Bridges.Information.MemoryInvariant.comm A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.rat_comm

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.rat_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.rat_invariant

/--
info: ObeliskV6.Bridges.PairingChannelMemory.rat_invariant (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.PairingChannelMemory.invariant A B = ObeliskV6.Bridges.Information.MemoryInvariant.inv A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.rat_invariant

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.rat_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.rat_overlap

/--
info: ObeliskV6.Bridges.PairingChannelMemory.rat_overlap (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.PairingChannelMemory.overlap A B = ObeliskV6.Bridges.Information.MemoryInvariant.g A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.rat_overlap

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.rat_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.rat_duality

/--
info: ObeliskV6.Bridges.PairingChannelMemory.rat_duality (A : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.PairingChannelMemory.Duality A ↔ ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.rat_duality

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.channel_memory_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.channel_memory_rat

/--
info: ObeliskV6.Bridges.PairingChannelMemory.channel_memory_rat (d : Rat) (hd : d ≠ 0)
  (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (hX : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality X)
  (hZ : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality Z)
  (hanti :
    ObeliskV6.Bridges.Information.MemoryInvariant.add (X.mul Z) (Z.mul X) =
      { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0,
        d := 2 * ObeliskV6.Bridges.PairingGram.gramC d })
  (hnd : d * d ≠ 1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.g X Z = ObeliskV6.Bridges.PairingGram.gramC d ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.inv X Z = 4 / d ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.channel_memory_rat

/--
info: 'ObeliskV6.Bridges.PairingChannelMemory.original_channel_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingChannelMemory.original_channel_memory

/--
info: ObeliskV6.Bridges.PairingChannelMemory.original_channel_memory (d : Rat) (hd : d ≠ 0)
  (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (hX : ObeliskV6.Bridges.PairingChannelMemory.Duality X)
  (hZ : ObeliskV6.Bridges.PairingChannelMemory.Duality Z)
  (hanti :
    ObeliskV6.Bridges.PairingChannelMemory.add (X.mul Z) (Z.mul X) =
      { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0,
        d := 2 * ObeliskV6.Bridges.PairingGram.gramC d })
  (hg : ObeliskV6.Bridges.PairingChannelMemory.overlap X Z ≠ 1) :
  ObeliskV6.Bridges.PairingChannelMemory.overlap X Z = ObeliskV6.Bridges.PairingGram.gramC d ∧
    ObeliskV6.Bridges.PairingChannelMemory.invariant X Z = 4 / d ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingChannelMemory.original_channel_memory
