import ObeliskV6.Forms.PencilInvariant

/-! # Guard entries for `ObeliskV6.Forms.PencilInvariant`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.PencilInvariant — `core/ObeliskV6/Forms/PencilInvariant.lean` -/

/--
info: structure ObeliskV6.Forms.PencilInvariant.M (K : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Forms.PencilInvariant.M.a : K
  ObeliskV6.Forms.PencilInvariant.M.b : K
  ObeliskV6.Forms.PencilInvariant.M.c : K
  ObeliskV6.Forms.PencilInvariant.M.d : K
constructor:
  ObeliskV6.Forms.PencilInvariant.M.mk {K : Type} (a b c d : K) : ObeliskV6.Forms.PencilInvariant.M K
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.M

/--
info: def ObeliskV6.Forms.PencilInvariant.mul : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.PencilInvariant.M K) =>
  { a := A.a * B.a + A.b * B.c, b := A.a * B.b + A.b * B.d, c := A.c * B.a + A.d * B.c, d := A.c * B.b + A.d * B.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.mul

/--
info: def ObeliskV6.Forms.PencilInvariant.sub : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.PencilInvariant.M K) =>
  { a := A.a - B.a, b := A.b - B.b, c := A.c - B.c, d := A.d - B.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.sub

/--
info: def ObeliskV6.Forms.PencilInvariant.tr : {K : Type} → [Lean.Grind.Field K] → ObeliskV6.Forms.PencilInvariant.M K → K :=
fun {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.PencilInvariant.M K) => A.a + A.d
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.tr

/--
info: def ObeliskV6.Forms.PencilInvariant.det : {K : Type} → [Lean.Grind.Field K] → ObeliskV6.Forms.PencilInvariant.M K → K :=
fun {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.PencilInvariant.M K) => A.a * A.d - A.b * A.c
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.det

/--
info: def ObeliskV6.Forms.PencilInvariant.comm : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.PencilInvariant.M K) =>
  ObeliskV6.Forms.PencilInvariant.sub (ObeliskV6.Forms.PencilInvariant.mul A B)
    (ObeliskV6.Forms.PencilInvariant.mul B A)
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.comm

/--
info: def ObeliskV6.Forms.PencilInvariant.tp : {K : Type} →
  ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} (A : ObeliskV6.Forms.PencilInvariant.M K) => { a := A.a, b := A.c, c := A.b, d := A.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.tp

/--
info: def ObeliskV6.Forms.PencilInvariant.adj : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (A : ObeliskV6.Forms.PencilInvariant.M K) =>
  { a := A.d, b := -A.b, c := -A.c, d := A.a }
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.adj

/--
info: def ObeliskV6.Forms.PencilInvariant.smul : {K : Type} →
  [Lean.Grind.Field K] → K → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (k : K) (A : ObeliskV6.Forms.PencilInvariant.M K) =>
  { a := k * A.a, b := k * A.b, c := k * A.c, d := k * A.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.smul

/--
info: def ObeliskV6.Forms.PencilInvariant.one : {K : Type} → [Lean.Grind.Field K] → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] => { a := 1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.one

/--
info: def ObeliskV6.Forms.PencilInvariant.add : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.PencilInvariant.M K) =>
  { a := A.a + B.a, b := A.b + B.b, c := A.c + B.c, d := A.d + B.d }
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.add

/--
info: def ObeliskV6.Forms.PencilInvariant.inv : {K : Type} →
  [Lean.Grind.Field K] → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K → K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.PencilInvariant.M K) =>
  ObeliskV6.Forms.PencilInvariant.tr
      (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.comm A B)
        (ObeliskV6.Forms.PencilInvariant.comm A B)) /
    (2 * ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.sub B A))
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.inv

/--
info: def ObeliskV6.Forms.PencilInvariant.conj : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (P A : ObeliskV6.Forms.PencilInvariant.M K) =>
  ObeliskV6.Forms.PencilInvariant.smul (1 / ObeliskV6.Forms.PencilInvariant.det P)
    (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.mul P A)
      (ObeliskV6.Forms.PencilInvariant.adj P))
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.conj

/--
info: 'ObeliskV6.Forms.PencilInvariant.num_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.num_conj

/--
info: ObeliskV6.Forms.PencilInvariant.num_conj {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (P A B : ObeliskV6.Forms.PencilInvariant.M K) (hP : ObeliskV6.Forms.PencilInvariant.det P ≠ 0) :
  ObeliskV6.Forms.PencilInvariant.tr
      (ObeliskV6.Forms.PencilInvariant.mul
        (ObeliskV6.Forms.PencilInvariant.comm (ObeliskV6.Forms.PencilInvariant.conj P A)
          (ObeliskV6.Forms.PencilInvariant.conj P B))
        (ObeliskV6.Forms.PencilInvariant.comm (ObeliskV6.Forms.PencilInvariant.conj P A)
          (ObeliskV6.Forms.PencilInvariant.conj P B))) =
    ObeliskV6.Forms.PencilInvariant.tr
      (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.comm A B)
        (ObeliskV6.Forms.PencilInvariant.comm A B))
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.num_conj

/--
info: 'ObeliskV6.Forms.PencilInvariant.den_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.den_conj

/--
info: ObeliskV6.Forms.PencilInvariant.den_conj {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (P A B : ObeliskV6.Forms.PencilInvariant.M K) (hP : ObeliskV6.Forms.PencilInvariant.det P ≠ 0) :
  ObeliskV6.Forms.PencilInvariant.det
      (ObeliskV6.Forms.PencilInvariant.sub (ObeliskV6.Forms.PencilInvariant.conj P B)
        (ObeliskV6.Forms.PencilInvariant.conj P A)) =
    ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.sub B A)
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.den_conj

/--
info: 'ObeliskV6.Forms.PencilInvariant.inv_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.inv_conj

/--
info: ObeliskV6.Forms.PencilInvariant.inv_conj {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (P A B : ObeliskV6.Forms.PencilInvariant.M K) (hP : ObeliskV6.Forms.PencilInvariant.det P ≠ 0) :
  ObeliskV6.Forms.PencilInvariant.inv (ObeliskV6.Forms.PencilInvariant.conj P A)
      (ObeliskV6.Forms.PencilInvariant.conj P B) =
    ObeliskV6.Forms.PencilInvariant.inv A B
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.inv_conj

/--
info: 'ObeliskV6.Forms.PencilInvariant.inv_tp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.inv_tp

/--
info: ObeliskV6.Forms.PencilInvariant.inv_tp {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.inv (ObeliskV6.Forms.PencilInvariant.tp A) (ObeliskV6.Forms.PencilInvariant.tp B) =
    ObeliskV6.Forms.PencilInvariant.inv A B
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.inv_tp

/--
info: def ObeliskV6.Forms.PencilInvariant.pen : {K : Type} →
  [Lean.Grind.Field K] →
    ObeliskV6.Forms.PencilInvariant.M K →
      ObeliskV6.Forms.PencilInvariant.M K → K → ObeliskV6.Forms.PencilInvariant.M K :=
fun {K : Type} [Lean.Grind.Field K] (A B : ObeliskV6.Forms.PencilInvariant.M K) (s : K) =>
  ObeliskV6.Forms.PencilInvariant.add A
    (ObeliskV6.Forms.PencilInvariant.smul s (ObeliskV6.Forms.PencilInvariant.sub B A))
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.pen

/--
info: 'ObeliskV6.Forms.PencilInvariant.tr_sq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.tr_sq_smul

/--
info: ObeliskV6.Forms.PencilInvariant.tr_sq_smul {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (k : K)
  (C : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.tr
      (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.smul k C)
        (ObeliskV6.Forms.PencilInvariant.smul k C)) =
    k * k * ObeliskV6.Forms.PencilInvariant.tr (ObeliskV6.Forms.PencilInvariant.mul C C)
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.tr_sq_smul

/--
info: 'ObeliskV6.Forms.PencilInvariant.det_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.det_smul

/--
info: ObeliskV6.Forms.PencilInvariant.det_smul {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (k : K)
  (C : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.smul k C) =
    k * k * ObeliskV6.Forms.PencilInvariant.det C
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.det_smul

/--
info: 'ObeliskV6.Forms.PencilInvariant.two_ne' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.two_ne

/--
info: ObeliskV6.Forms.PencilInvariant.two_ne {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] : 2 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.two_ne

/--
info: 'ObeliskV6.Forms.PencilInvariant.ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.ratio

/--
info: ObeliskV6.Forms.PencilInvariant.ratio {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (k N D : K)
  (hk : k ≠ 0) : k * N / (2 * (k * D)) = N / (2 * D)
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.ratio

/--
info: 'ObeliskV6.Forms.PencilInvariant.pen_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.pen_comm

/--
info: ObeliskV6.Forms.PencilInvariant.pen_comm {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) (s t : K) :
  ObeliskV6.Forms.PencilInvariant.comm (ObeliskV6.Forms.PencilInvariant.pen A B s)
      (ObeliskV6.Forms.PencilInvariant.pen A B t) =
    ObeliskV6.Forms.PencilInvariant.smul (t - s) (ObeliskV6.Forms.PencilInvariant.comm A B)
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.pen_comm

/--
info: 'ObeliskV6.Forms.PencilInvariant.pen_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.pen_sub

/--
info: ObeliskV6.Forms.PencilInvariant.pen_sub {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) (s t : K) :
  ObeliskV6.Forms.PencilInvariant.sub (ObeliskV6.Forms.PencilInvariant.pen A B t)
      (ObeliskV6.Forms.PencilInvariant.pen A B s) =
    ObeliskV6.Forms.PencilInvariant.smul (t - s) (ObeliskV6.Forms.PencilInvariant.sub B A)
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.pen_sub

/--
info: 'ObeliskV6.Forms.PencilInvariant.inv_pencil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.inv_pencil

/--
info: ObeliskV6.Forms.PencilInvariant.inv_pencil {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) (s t : K) (hst : s ≠ t) :
  ObeliskV6.Forms.PencilInvariant.inv (ObeliskV6.Forms.PencilInvariant.pen A B s)
      (ObeliskV6.Forms.PencilInvariant.pen A B t) =
    ObeliskV6.Forms.PencilInvariant.inv A B
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.inv_pencil

/--
info: 'ObeliskV6.Forms.PencilInvariant.inv_lazy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.inv_lazy

/--
info: ObeliskV6.Forms.PencilInvariant.inv_lazy {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) (l : K) (hl : l ≠ 0) :
  ObeliskV6.Forms.PencilInvariant.inv
      (ObeliskV6.Forms.PencilInvariant.add
        (ObeliskV6.Forms.PencilInvariant.smul (1 - l) ObeliskV6.Forms.PencilInvariant.one)
        (ObeliskV6.Forms.PencilInvariant.smul l A))
      (ObeliskV6.Forms.PencilInvariant.add
        (ObeliskV6.Forms.PencilInvariant.smul (1 - l) ObeliskV6.Forms.PencilInvariant.one)
        (ObeliskV6.Forms.PencilInvariant.smul l B)) =
    l * l * ObeliskV6.Forms.PencilInvariant.inv A B
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.inv_lazy

/--
info: 'ObeliskV6.Forms.PencilInvariant.tr_comm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.tr_comm_sq

/--
info: ObeliskV6.Forms.PencilInvariant.tr_comm_sq {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.tr
      (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.comm A B)
        (ObeliskV6.Forms.PencilInvariant.comm A B)) =
    -(2 * ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.comm A B))
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.tr_comm_sq

/--
info: 'ObeliskV6.Forms.PencilInvariant.det_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.det_mul

/--
info: ObeliskV6.Forms.PencilInvariant.det_mul {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.mul A B) =
    ObeliskV6.Forms.PencilInvariant.det A * ObeliskV6.Forms.PencilInvariant.det B
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.det_mul

/--
info: 'ObeliskV6.Forms.PencilInvariant.det_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.det_adj

/--
info: ObeliskV6.Forms.PencilInvariant.det_adj {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A : ObeliskV6.Forms.PencilInvariant.M K) :
  ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.adj A) = ObeliskV6.Forms.PencilInvariant.det A
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.det_adj

/--
info: 'ObeliskV6.Forms.PencilInvariant.inv_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.inv_free

/--
info: ObeliskV6.Forms.PencilInvariant.inv_free {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (C0 CA CB : ObeliskV6.Forms.PencilInvariant.M K) (h0 : ObeliskV6.Forms.PencilInvariant.det C0 ≠ 0) :
  ObeliskV6.Forms.PencilInvariant.inv
      (ObeliskV6.Forms.PencilInvariant.smul (1 / ObeliskV6.Forms.PencilInvariant.det C0)
        (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.adj C0) CA))
      (ObeliskV6.Forms.PencilInvariant.smul (1 / ObeliskV6.Forms.PencilInvariant.det C0)
        (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.adj C0) CB)) =
    -ObeliskV6.Forms.PencilInvariant.det
          (ObeliskV6.Forms.PencilInvariant.sub
            (ObeliskV6.Forms.PencilInvariant.mul
              (ObeliskV6.Forms.PencilInvariant.mul CA (ObeliskV6.Forms.PencilInvariant.adj C0)) CB)
            (ObeliskV6.Forms.PencilInvariant.mul
              (ObeliskV6.Forms.PencilInvariant.mul CB (ObeliskV6.Forms.PencilInvariant.adj C0)) CA)) /
      (ObeliskV6.Forms.PencilInvariant.det C0 * ObeliskV6.Forms.PencilInvariant.det C0 *
        ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.sub CB CA))
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.inv_free

/--
info: 'ObeliskV6.Forms.PencilInvariant.rank_one_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.rank_one_overlap

/--
info: ObeliskV6.Forms.PencilInvariant.rank_one_overlap {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (R0 R1 : ObeliskV6.Forms.PencilInvariant.M K) (h0 : ObeliskV6.Forms.PencilInvariant.det R0 = 0)
  (h1 : ObeliskV6.Forms.PencilInvariant.det R1 = 0) :
  ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.sub R1 R0) =
      ObeliskV6.Forms.PencilInvariant.tr (ObeliskV6.Forms.PencilInvariant.mul R0 R1) -
        ObeliskV6.Forms.PencilInvariant.tr R1 * ObeliskV6.Forms.PencilInvariant.tr R0 ∧
    ObeliskV6.Forms.PencilInvariant.tr
        (ObeliskV6.Forms.PencilInvariant.mul (ObeliskV6.Forms.PencilInvariant.comm R0 R1)
          (ObeliskV6.Forms.PencilInvariant.comm R0 R1)) =
      2 * ObeliskV6.Forms.PencilInvariant.tr (ObeliskV6.Forms.PencilInvariant.mul R0 R1) *
        (ObeliskV6.Forms.PencilInvariant.tr (ObeliskV6.Forms.PencilInvariant.mul R0 R1) -
          ObeliskV6.Forms.PencilInvariant.tr R1 * ObeliskV6.Forms.PencilInvariant.tr R0)
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.rank_one_overlap

/--
info: 'ObeliskV6.Forms.PencilInvariant.pencil_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.pencil_comm

/--
info: ObeliskV6.Forms.PencilInvariant.pencil_comm {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) (t0 t1 : K) :
  ObeliskV6.Forms.PencilInvariant.comm
      (ObeliskV6.Forms.PencilInvariant.sub ObeliskV6.Forms.PencilInvariant.one
        (ObeliskV6.Forms.PencilInvariant.pen A B t0))
      (ObeliskV6.Forms.PencilInvariant.sub ObeliskV6.Forms.PencilInvariant.one
        (ObeliskV6.Forms.PencilInvariant.pen A B t1)) =
    ObeliskV6.Forms.PencilInvariant.smul (t1 - t0) (ObeliskV6.Forms.PencilInvariant.comm A B)
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.pencil_comm

/--
info: 'ObeliskV6.Forms.PencilInvariant.pencil_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.pencil_det

/--
info: ObeliskV6.Forms.PencilInvariant.pencil_det {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) (t0 t1 : K) :
  ObeliskV6.Forms.PencilInvariant.det
      (ObeliskV6.Forms.PencilInvariant.sub
        (ObeliskV6.Forms.PencilInvariant.sub ObeliskV6.Forms.PencilInvariant.one
          (ObeliskV6.Forms.PencilInvariant.pen A B t1))
        (ObeliskV6.Forms.PencilInvariant.sub ObeliskV6.Forms.PencilInvariant.one
          (ObeliskV6.Forms.PencilInvariant.pen A B t0))) =
    (t1 - t0) * (t1 - t0) * ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.sub B A)
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.pencil_det

/--
info: 'ObeliskV6.Forms.PencilInvariant.inv_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.inv_overlap

/--
info: ObeliskV6.Forms.PencilInvariant.inv_overlap {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (A B : ObeliskV6.Forms.PencilInvariant.M K) (t0 t1 : K) (ht : t0 ≠ t1)
  (h0 :
    ObeliskV6.Forms.PencilInvariant.det
        (ObeliskV6.Forms.PencilInvariant.sub ObeliskV6.Forms.PencilInvariant.one
          (ObeliskV6.Forms.PencilInvariant.pen A B t0)) =
      0)
  (h1 :
    ObeliskV6.Forms.PencilInvariant.det
        (ObeliskV6.Forms.PencilInvariant.sub ObeliskV6.Forms.PencilInvariant.one
          (ObeliskV6.Forms.PencilInvariant.pen A B t1)) =
      0)
  (hk : ObeliskV6.Forms.PencilInvariant.det (ObeliskV6.Forms.PencilInvariant.sub B A) ≠ 0) :
  ObeliskV6.Forms.PencilInvariant.inv A B =
    ObeliskV6.Forms.PencilInvariant.tr
      (ObeliskV6.Forms.PencilInvariant.mul
        (ObeliskV6.Forms.PencilInvariant.sub ObeliskV6.Forms.PencilInvariant.one
          (ObeliskV6.Forms.PencilInvariant.pen A B t0))
        (ObeliskV6.Forms.PencilInvariant.sub ObeliskV6.Forms.PencilInvariant.one
          (ObeliskV6.Forms.PencilInvariant.pen A B t1)))
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.inv_overlap

/--
info: 'ObeliskV6.Forms.PencilInvariant.normal_form_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.normal_form_unique

/--
info: ObeliskV6.Forms.PencilInvariant.normal_form_unique {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
  (β k α x y x' y' : K) (hx : x ≠ 0) (hx' : x' ≠ 0) (hxy : x * y = x' * y') :
  ObeliskV6.Forms.PencilInvariant.conj { a := 1, b := 0, c := 0, d := x' / x } { a := β, b := 0, c := 0, d := 0 } =
      { a := β, b := 0, c := 0, d := 0 } ∧
    ObeliskV6.Forms.PencilInvariant.conj { a := 1, b := 0, c := 0, d := x' / x }
        { a := k, b := x', c := y', d := α - k } =
      { a := k, b := x, c := y, d := α - k }
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.normal_form_unique

/--
info: @[reducible] def ObeliskV6.Forms.PencilInvariant.M3 : Type :=
Nat → Nat → Rat
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.M3

/--
info: def ObeliskV6.Forms.PencilInvariant.mul3 : ObeliskV6.Forms.PencilInvariant.M3 →
  ObeliskV6.Forms.PencilInvariant.M3 → ObeliskV6.Forms.PencilInvariant.M3 :=
fun (A B : ObeliskV6.Forms.PencilInvariant.M3) (i j : Nat) => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.mul3

/--
info: def ObeliskV6.Forms.PencilInvariant.sub3 : ObeliskV6.Forms.PencilInvariant.M3 →
  ObeliskV6.Forms.PencilInvariant.M3 → ObeliskV6.Forms.PencilInvariant.M3 :=
fun (A B : ObeliskV6.Forms.PencilInvariant.M3) (i j : Nat) => A i j - B i j
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.sub3

/--
info: def ObeliskV6.Forms.PencilInvariant.tr3 : ObeliskV6.Forms.PencilInvariant.M3 → Rat :=
fun (A : ObeliskV6.Forms.PencilInvariant.M3) => A 0 0 + A 1 1 + A 2 2
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.tr3

/--
info: def ObeliskV6.Forms.PencilInvariant.delta2 : ObeliskV6.Forms.PencilInvariant.M3 → Rat :=
fun (X : ObeliskV6.Forms.PencilInvariant.M3) =>
  (ObeliskV6.Forms.PencilInvariant.tr3 X * ObeliskV6.Forms.PencilInvariant.tr3 X -
      ObeliskV6.Forms.PencilInvariant.tr3 (ObeliskV6.Forms.PencilInvariant.mul3 X X)) /
    2
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.delta2

/--
info: def ObeliskV6.Forms.PencilInvariant.T : Rat → Rat → Rat → Rat → Rat → ObeliskV6.Forms.PencilInvariant.M3 :=
fun (p q ρ s z : Rat) (i j : Nat) =>
  if i = 0 then if j = 0 then 1 - ρ * z / p else if j = 1 then 0 else ρ * z / p
  else
    if i = 1 then if j = 0 then 0 else if j = 1 then 1 - ρ * (s - z) / q else ρ * (s - z) / q
    else if j = 0 then z else if j = 1 then s - z else 1 - s
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.T

/--
info: 'ObeliskV6.Forms.PencilInvariant.path_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.path_identities

/--
info: ObeliskV6.Forms.PencilInvariant.path_identities (p q ρ s zA zB : Rat) (hp : p ≠ 0) (hq : q ≠ 0) (hsum : p + q + ρ = 1) :
  ObeliskV6.Forms.PencilInvariant.delta2
        (ObeliskV6.Forms.PencilInvariant.sub3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB)
          (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)) =
      -(ρ / (p * q)) * ((zA - zB) * (zA - zB)) ∧
    ObeliskV6.Forms.PencilInvariant.tr3
        (ObeliskV6.Forms.PencilInvariant.mul3
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.mul3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)
              (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB))
            (ObeliskV6.Forms.PencilInvariant.mul3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB)
              (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)))
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.mul3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)
              (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB))
            (ObeliskV6.Forms.PencilInvariant.mul3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB)
              (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)))) =
      -2 * (ρ / (p * q)) * (s * s) * ((zA - zB) * (zA - zB))
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.path_identities

/--
info: 'ObeliskV6.Forms.PencilInvariant.path_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.path_invariant

/--
info: ObeliskV6.Forms.PencilInvariant.path_invariant (p q ρ s zA zB : Rat) (hp : p ≠ 0) (hq : q ≠ 0) (hρ : ρ ≠ 0)
  (hsum : p + q + ρ = 1) (hd : zA ≠ zB) :
  ObeliskV6.Forms.PencilInvariant.tr3
        (ObeliskV6.Forms.PencilInvariant.mul3
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.mul3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)
              (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB))
            (ObeliskV6.Forms.PencilInvariant.mul3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB)
              (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)))
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.mul3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)
              (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB))
            (ObeliskV6.Forms.PencilInvariant.mul3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB)
              (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA)))) /
      (2 *
        ObeliskV6.Forms.PencilInvariant.delta2
          (ObeliskV6.Forms.PencilInvariant.sub3 (ObeliskV6.Forms.PencilInvariant.T p q ρ s zB)
            (ObeliskV6.Forms.PencilInvariant.T p q ρ s zA))) =
    s * s
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.path_invariant

/--
info: def ObeliskV6.Forms.PencilInvariant.Ucx : ObeliskV6.Forms.PencilInvariant.M3 :=
fun (i j : Nat) => if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ i = 2 ∧ j = 2 then 14 / 15 else 1 / 30
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.Ucx

/--
info: def ObeliskV6.Forms.PencilInvariant.Dcx : ObeliskV6.Forms.PencilInvariant.M3 :=
fun (i j : Nat) =>
  if i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 then 1
  else if i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 1 ∨ i = 2 ∧ j = 0 then -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.Dcx

/--
info: def ObeliskV6.Forms.PencilInvariant.Vcx : ObeliskV6.Forms.PencilInvariant.M3 :=
fun (i j : Nat) => ObeliskV6.Forms.PencilInvariant.Ucx i j + ObeliskV6.Forms.PencilInvariant.Dcx i j / 100
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.Vcx

/--
info: 'ObeliskV6.Forms.PencilInvariant.not_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.not_universal

/--
info: ObeliskV6.Forms.PencilInvariant.not_universal :
  ObeliskV6.Forms.PencilInvariant.tr3
        (ObeliskV6.Forms.PencilInvariant.mul3
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.mul3 ObeliskV6.Forms.PencilInvariant.Ucx
              ObeliskV6.Forms.PencilInvariant.Vcx)
            (ObeliskV6.Forms.PencilInvariant.mul3 ObeliskV6.Forms.PencilInvariant.Vcx
              ObeliskV6.Forms.PencilInvariant.Ucx))
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.mul3 ObeliskV6.Forms.PencilInvariant.Ucx
              ObeliskV6.Forms.PencilInvariant.Vcx)
            (ObeliskV6.Forms.PencilInvariant.mul3 ObeliskV6.Forms.PencilInvariant.Vcx
              ObeliskV6.Forms.PencilInvariant.Ucx))) /
      (2 *
        ObeliskV6.Forms.PencilInvariant.delta2
          (ObeliskV6.Forms.PencilInvariant.sub3 ObeliskV6.Forms.PencilInvariant.Vcx
            ObeliskV6.Forms.PencilInvariant.Ucx)) =
    81 / 25
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.not_universal

/--
info: def ObeliskV6.Forms.PencilInvariant.rhoOf : Rat → Rat → Rat :=
fun (α β : Rat) => 1 / (1 + 1 / (α - 1) + 1 / (β - 1))
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.rhoOf

/--
info: def ObeliskV6.Forms.PencilInvariant.pOf : Rat → Rat → Rat :=
fun (α β : Rat) => ObeliskV6.Forms.PencilInvariant.rhoOf α β / (α - 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.pOf

/--
info: def ObeliskV6.Forms.PencilInvariant.qOf : Rat → Rat → Rat :=
fun (α β : Rat) => ObeliskV6.Forms.PencilInvariant.rhoOf α β / (β - 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.PencilInvariant.qOf

/--
info: 'ObeliskV6.Forms.PencilInvariant.inv_pos'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.inv_pos'

/--
info: ObeliskV6.Forms.PencilInvariant.inv_pos' (x : Rat) (hx : 0 < x) : 0 < 1 / x
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.inv_pos'

/--
info: 'ObeliskV6.Forms.PencilInvariant.weights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.weights

/--
info: ObeliskV6.Forms.PencilInvariant.weights (α β : Rat) (ha : 1 < α) (hb : 1 < β) :
  0 < ObeliskV6.Forms.PencilInvariant.pOf α β ∧
    0 < ObeliskV6.Forms.PencilInvariant.qOf α β ∧
      0 < ObeliskV6.Forms.PencilInvariant.rhoOf α β ∧
        ObeliskV6.Forms.PencilInvariant.pOf α β + ObeliskV6.Forms.PencilInvariant.qOf α β +
            ObeliskV6.Forms.PencilInvariant.rhoOf α β =
          1
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.weights

/--
info: 'ObeliskV6.Forms.PencilInvariant.family_invariant_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.PencilInvariant.family_invariant_one

/--
info: ObeliskV6.Forms.PencilInvariant.family_invariant_one (α β t0 t1 : Rat) (ha : 1 < α) (hb : 1 < β) (h01 : t0 < t1) :
  have zA := -t0 / (t1 - t0);
  have zB := (1 - t0) / (t1 - t0);
  ObeliskV6.Forms.PencilInvariant.tr3
        (ObeliskV6.Forms.PencilInvariant.mul3
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.mul3
              (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
                (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zA)
              (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
                (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zB))
            (ObeliskV6.Forms.PencilInvariant.mul3
              (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
                (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zB)
              (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
                (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zA)))
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.mul3
              (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
                (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zA)
              (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
                (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zB))
            (ObeliskV6.Forms.PencilInvariant.mul3
              (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
                (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zB)
              (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
                (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zA)))) /
      (2 *
        ObeliskV6.Forms.PencilInvariant.delta2
          (ObeliskV6.Forms.PencilInvariant.sub3
            (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
              (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zB)
            (ObeliskV6.Forms.PencilInvariant.T (ObeliskV6.Forms.PencilInvariant.pOf α β)
              (ObeliskV6.Forms.PencilInvariant.qOf α β) (ObeliskV6.Forms.PencilInvariant.rhoOf α β) 1 zA))) =
    1
-/
#guard_msgs in
#check ObeliskV6.Forms.PencilInvariant.family_invariant_one
