import ObeliskV6.Forms.ContrastComposition

/-! # Guard entries for `ObeliskV6.Forms.ContrastComposition`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.ContrastComposition — `core/ObeliskV6/Forms/ContrastComposition.lean` -/

/--
info: @[reducible] def ObeliskV6.Forms.ContrastComposition.N3 : Type → Type :=
fun (K : Type) => Nat → Nat → K
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.N3

/--
info: def ObeliskV6.Forms.ContrastComposition.mul3 : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.ContrastComposition.N3 K →
      ObeliskV6.Forms.ContrastComposition.N3 K → ObeliskV6.Forms.ContrastComposition.N3 K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.ContrastComposition.N3 K) (i j : Nat) =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.mul3

/--
info: def ObeliskV6.Forms.ContrastComposition.contrast : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.ContrastComposition.N3 K →
      ObeliskV6.Forms.ContrastComposition.N3 K →
        ObeliskV6.Forms.ContrastComposition.N3 K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (F T Q : ObeliskV6.Forms.ContrastComposition.N3 K) =>
  have e := fun (i c : Nat) =>
    ObeliskV6.Forms.ContrastComposition.mul3 (ObeliskV6.Forms.ContrastComposition.mul3 F T) Q i c;
  { a := e 0 0, b := e 0 1, c := e 1 0, d := e 1 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.contrast

/--
info: def ObeliskV6.Forms.ContrastComposition.contrast0 : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.ContrastComposition.N3 K →
      ObeliskV6.Forms.ContrastComposition.N3 K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (F Q : ObeliskV6.Forms.ContrastComposition.N3 K) =>
  { a := ObeliskV6.Forms.ContrastComposition.mul3 F Q 0 0, b := ObeliskV6.Forms.ContrastComposition.mul3 F Q 0 1,
    c := ObeliskV6.Forms.ContrastComposition.mul3 F Q 1 0, d := ObeliskV6.Forms.ContrastComposition.mul3 F Q 1 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.contrast0

/--
info: def ObeliskV6.Forms.ContrastComposition.blk : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.ContrastComposition.N3 K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (T : ObeliskV6.Forms.ContrastComposition.N3 K) =>
  { a := T 0 0 - T 1 0, b := T 0 0 + T 0 1 - T 1 0 - T 1 1, c := T 1 0 - T 2 0, d := T 1 0 + T 1 1 - T 2 0 - T 2 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.blk

/--
info: def ObeliskV6.Forms.ContrastComposition.phi : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.ContrastComposition.N3 K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (F : ObeliskV6.Forms.ContrastComposition.N3 K) =>
  { a := F 0 0, b := F 0 0 + F 0 1, c := F 1 0, d := F 1 0 + F 1 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.phi

/--
info: def ObeliskV6.Forms.ContrastComposition.ymat : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.ContrastComposition.N3 K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (Q : ObeliskV6.Forms.ContrastComposition.N3 K) =>
  { a := Q 0 0 - Q 1 0, b := Q 0 1 - Q 1 1, c := Q 1 0 - Q 2 0, d := Q 1 1 - Q 2 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.ymat

/--
info: def ObeliskV6.Forms.ContrastComposition.ZeroRows : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.ContrastComposition.N3 K → Prop :=
fun {K : Type} [Lean.Grind.Field K] (F : ObeliskV6.Forms.ContrastComposition.N3 K) =>
  ∀ (i : Nat), F i 0 + F i 1 + F i 2 = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.ZeroRows

/--
info: def ObeliskV6.Forms.ContrastComposition.RowSum : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.ContrastComposition.N3 K → K → Prop :=
fun {K : Type} [Lean.Grind.Field K] (T : ObeliskV6.Forms.ContrastComposition.N3 K) (s : K) =>
  ∀ (j : Nat), T j 0 + T j 1 + T j 2 = s
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.RowSum

/--
info: 'ObeliskV6.Forms.ContrastComposition.contrast_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.contrast_one

/--
info: ObeliskV6.Forms.ContrastComposition.contrast_one {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (F Q : ObeliskV6.Forms.ContrastComposition.N3 K) (hF : ObeliskV6.Forms.ContrastComposition.ZeroRows F) :
  ObeliskV6.Forms.ContrastComposition.contrast0 F Q =
    ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.ContrastComposition.phi F)
      (ObeliskV6.Forms.ContrastComposition.ymat Q)
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.contrast_one

/--
info: 'ObeliskV6.Forms.ContrastComposition.contrast_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.contrast_factor

/--
info: ObeliskV6.Forms.ContrastComposition.contrast_factor {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (F T Q : ObeliskV6.Forms.ContrastComposition.N3 K) (s : K) (hF : ObeliskV6.Forms.ContrastComposition.ZeroRows F)
  (hT : ObeliskV6.Forms.ContrastComposition.RowSum T s) :
  ObeliskV6.Forms.ContrastComposition.contrast F T Q =
    ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.ContrastComposition.phi F)
      (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.ContrastComposition.blk T)
        (ObeliskV6.Forms.ContrastComposition.ymat Q))
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.contrast_factor

/--
info: 'ObeliskV6.Forms.ContrastComposition.rowSum_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.rowSum_mul

/--
info: ObeliskV6.Forms.ContrastComposition.rowSum_mul {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (U V : ObeliskV6.Forms.ContrastComposition.N3 K) (s t : K) (hU : ObeliskV6.Forms.ContrastComposition.RowSum U s)
  (hV : ObeliskV6.Forms.ContrastComposition.RowSum V t) :
  ObeliskV6.Forms.ContrastComposition.RowSum (ObeliskV6.Forms.ContrastComposition.mul3 U V) (s * t)
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.rowSum_mul

/--
info: 'ObeliskV6.Forms.ContrastComposition.blk_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.blk_mul

/--
info: ObeliskV6.Forms.ContrastComposition.blk_mul {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (U V : ObeliskV6.Forms.ContrastComposition.N3 K) (s t : K) (hU : ObeliskV6.Forms.ContrastComposition.RowSum U s)
  (hV : ObeliskV6.Forms.ContrastComposition.RowSum V t) :
  ObeliskV6.Forms.ContrastComposition.blk (ObeliskV6.Forms.ContrastComposition.mul3 U V) =
    ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.ContrastComposition.blk U)
      (ObeliskV6.Forms.ContrastComposition.blk V)
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.blk_mul

/--
info: 'ObeliskV6.Forms.ContrastComposition.mul_assoc'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.mul_assoc'

/--
info: ObeliskV6.Forms.ContrastComposition.mul_assoc' {K : Type} [Lean.Grind.Field K]
  (A B C : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.mul A B) C =
    ObeliskV6.Forms.PencilInvariant.mul A (ObeliskV6.Forms.PencilInvariant.mul B C)
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.mul_assoc'

/--
info: 'ObeliskV6.Forms.ContrastComposition.adj_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.adj_mul

/--
info: ObeliskV6.Forms.ContrastComposition.adj_mul {K : Type} [Lean.Grind.Field K]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.adj (ObeliskV6.Forms.PencilInvariant.mul A B) =
    ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.adj B) (ObeliskV6.Forms.PencilInvariant.adj A)
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.adj_mul

/--
info: 'ObeliskV6.Forms.ContrastComposition.mul_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.mul_adj

/--
info: ObeliskV6.Forms.ContrastComposition.mul_adj {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.mul A (ObeliskV6.Forms.PencilInvariant.adj A) =
    ObeliskV6.Forms.PencilInvariant.smul (ObeliskV6.Forms.PencilInvariant.det A) ObeliskV6.Forms.PencilInvariant.one
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.mul_adj

/--
info: 'ObeliskV6.Forms.ContrastComposition.adj_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.adj_mul_self

/--
info: ObeliskV6.Forms.ContrastComposition.adj_mul_self {K : Type} [Lean.Grind.Field K]
  (A : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.adj A) A =
    ObeliskV6.Forms.PencilInvariant.smul (ObeliskV6.Forms.PencilInvariant.det A) ObeliskV6.Forms.PencilInvariant.one
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.adj_mul_self

/--
info: 'ObeliskV6.Forms.ContrastComposition.mul_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.mul_smul_one

/--
info: ObeliskV6.Forms.ContrastComposition.mul_smul_one {K : Type} [Lean.Grind.Field K] (k : K)
  (A : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.smul k ObeliskV6.Forms.PencilInvariant.one) A =
    ObeliskV6.Forms.PencilInvariant.smul k A
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.mul_smul_one

/--
info: 'ObeliskV6.Forms.ContrastComposition.mul_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.mul_smul

/--
info: ObeliskV6.Forms.ContrastComposition.mul_smul {K : Type} [Lean.Grind.Field K] (k : K)
  (A B : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.mul A (ObeliskV6.Forms.PencilInvariant.smul k B) =
    ObeliskV6.Forms.PencilInvariant.smul k (ObeliskV6.Forms.PencilInvariant.mul A B)
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.mul_smul

/--
info: 'ObeliskV6.Forms.ContrastComposition.smul_smul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.smul_smul'

/--
info: ObeliskV6.Forms.ContrastComposition.smul_smul' {K : Type} [Lean.Grind.Field K] (k l : K)
  (A : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.smul k (ObeliskV6.Forms.PencilInvariant.smul l A) =
    ObeliskV6.Forms.PencilInvariant.smul (k * l) A
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.smul_smul'

/--
info: 'ObeliskV6.Forms.ContrastComposition.sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.sandwich

/--
info: ObeliskV6.Forms.ContrastComposition.sandwich {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (P X W Y : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.mul
      (ObeliskV6.Forms.PencilInvariant.mul
        (ObeliskV6.Forms.PencilInvariant.mul P (ObeliskV6.Forms.PencilInvariant.mul X Y))
        (ObeliskV6.Forms.PencilInvariant.adj (ObeliskV6.Forms.PencilInvariant.mul P Y)))
      (ObeliskV6.Forms.PencilInvariant.mul P (ObeliskV6.Forms.PencilInvariant.mul W Y)) =
    ObeliskV6.Forms.PencilInvariant.smul (ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.mul P Y))
      (ObeliskV6.Forms.PencilInvariant.mul P
        (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.mul X W) Y))
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.sandwich

/--
info: 'ObeliskV6.Forms.ContrastComposition.composition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.composition

/--
info: ObeliskV6.Forms.ContrastComposition.composition {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (F U V Q : ObeliskV6.Forms.ContrastComposition.N3 K) (s t : K) (hF : ObeliskV6.Forms.ContrastComposition.ZeroRows F)
  (hU : ObeliskV6.Forms.ContrastComposition.RowSum U s) (hV : ObeliskV6.Forms.ContrastComposition.RowSum V t) :
  ObeliskV6.Forms.PencilInvariant.smul
      (ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.ContrastComposition.contrast0 F Q))
      (ObeliskV6.Forms.ContrastComposition.contrast F (ObeliskV6.Forms.ContrastComposition.mul3 U V) Q) =
    ObeliskV6.Forms.PencilInvariant.mul
      (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.ContrastComposition.contrast F U Q)
        (ObeliskV6.Forms.PencilInvariant.adj (ObeliskV6.Forms.ContrastComposition.contrast0 F Q)))
      (ObeliskV6.Forms.ContrastComposition.contrast F V Q)
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.composition

/--
info: def ObeliskV6.Forms.ContrastComposition.inv0 : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (C : ObeliskV6.Forms.PencilInvariant.M K) =>
  ObeliskV6.Forms.PencilInvariant.smul (1 / ObeliskV6.Forms.PencilInvariant.det C)
    (ObeliskV6.Forms.PencilInvariant.adj C)
-/
#guard_msgs in
#print ObeliskV6.Forms.ContrastComposition.inv0

/--
info: 'ObeliskV6.Forms.ContrastComposition.composition_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ContrastComposition.composition_inv

/--
info: ObeliskV6.Forms.ContrastComposition.composition_inv {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (F U V Q : ObeliskV6.Forms.ContrastComposition.N3 K) (s t : K) (hF : ObeliskV6.Forms.ContrastComposition.ZeroRows F)
  (hU : ObeliskV6.Forms.ContrastComposition.RowSum U s) (hV : ObeliskV6.Forms.ContrastComposition.RowSum V t)
  (h0 : ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.ContrastComposition.contrast0 F Q) ≠ 0) :
  ObeliskV6.Forms.ContrastComposition.contrast F (ObeliskV6.Forms.ContrastComposition.mul3 U V) Q =
    ObeliskV6.Forms.PencilInvariant.mul
      (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.ContrastComposition.contrast F U Q)
        (ObeliskV6.Forms.ContrastComposition.inv0 (ObeliskV6.Forms.ContrastComposition.contrast0 F Q)))
      (ObeliskV6.Forms.ContrastComposition.contrast F V Q)
-/
#guard_msgs in
#check ObeliskV6.Forms.ContrastComposition.composition_inv
