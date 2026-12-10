import ObeliskV6.Forms.Diagonal

/-! # Guard entries for `ObeliskV6.Forms.Diagonal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.Diagonal — `core/ObeliskV6/Forms/Diagonal.lean` -/

/--
info: def ObeliskV6.Forms.Diagonal.Represents : {R B : Type} → (B → B → Prop) → (R → R → B) → (R → B) → Prop :=
fun {R B : Type} (same : B → B → Prop) (φ : R → R → B) (g : R → B) => ∃ (r₀ : R), ∀ (r : R), same (g r) (φ r₀ r)
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.Represents

/--
info: 'ObeliskV6.Forms.Diagonal.diagonal_not_represented' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.diagonal_not_represented

/--
info: ObeliskV6.Forms.Diagonal.diagonal_not_represented {R B : Type} (same : B → B → Prop) (f : B → B)
  (hf : ∀ (b : B), ¬same (f b) b) (φ : R → R → B) : ¬ObeliskV6.Forms.Diagonal.Represents same φ fun (r : R) => f (φ r r)
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.diagonal_not_represented

/--
info: def ObeliskV6.Forms.Diagonal.Escape : {B : Type} → (B → B → Prop) → (B → B) → Prop :=
fun {B : Type} (same : B → B → Prop) (f : B → B) =>
  ∀ (R : Type) (φ : R → R → B), ¬ObeliskV6.Forms.Diagonal.Represents same φ fun (r : R) => f (φ r r)
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.Escape

/--
info: 'ObeliskV6.Forms.Diagonal.escape_iff_moves_all' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.escape_iff_moves_all

/--
info: ObeliskV6.Forms.Diagonal.escape_iff_moves_all {B : Type} (same : B → B → Prop) (f : B → B) :
  ObeliskV6.Forms.Diagonal.Escape same f ↔ ∀ (b : B), ¬same (f b) b
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.escape_iff_moves_all

/--
info: structure ObeliskV6.Forms.Diagonal.Dir : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.Diagonal.Dir.u : Rat
  ObeliskV6.Forms.Diagonal.Dir.w : Rat
  ObeliskV6.Forms.Diagonal.Dir.ne : self.u ≠ 0 ∨ self.w ≠ 0
constructor:
  ObeliskV6.Forms.Diagonal.Dir.mk (u w : Rat) (ne : u ≠ 0 ∨ w ≠ 0) : ObeliskV6.Forms.Diagonal.Dir
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.Dir

/--
info: def ObeliskV6.Forms.Diagonal.SameDir : ObeliskV6.Forms.Diagonal.Dir → ObeliskV6.Forms.Diagonal.Dir → Prop :=
fun (d d' : ObeliskV6.Forms.Diagonal.Dir) => ObeliskV6.Forms.BinaryForm.Same d.u d.w d'.u d'.w
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.SameDir

/--
info: 'ObeliskV6.Forms.Diagonal.app_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.app_ne

/--
info: ObeliskV6.Forms.Diagonal.app_ne (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) (h : A.app u w ≠ (0, 0)) :
  (A.app u w).fst ≠ 0 ∨ (A.app u w).snd ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.app_ne

/--
info: def ObeliskV6.Forms.Diagonal.act : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Diagonal.Dir → ObeliskV6.Forms.Diagonal.Dir :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (d : ObeliskV6.Forms.Diagonal.Dir) =>
  if h : A.app d.u d.w = (0, 0) then d else { u := (A.app d.u d.w).fst, w := (A.app d.u d.w).snd, ne := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.act

/--
info: 'ObeliskV6.Forms.Diagonal.act_same_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.act_same_iff

/--
info: ObeliskV6.Forms.Diagonal.act_same_iff (A : ObeliskV6.Forms.Traceless.Traceless) (d : ObeliskV6.Forms.Diagonal.Dir) :
  ObeliskV6.Forms.Diagonal.SameDir (ObeliskV6.Forms.Diagonal.act A d) d ↔ A.fixPoly d.u d.w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.act_same_iff

/--
info: def ObeliskV6.Forms.Diagonal.EscapeT : ObeliskV6.Forms.Traceless.Traceless → Prop :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) =>
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.Diagonal.SameDir (ObeliskV6.Forms.Diagonal.act A)
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.EscapeT

/--
info: 'ObeliskV6.Forms.Diagonal.escape_iff_no_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.escape_iff_no_port

/--
info: ObeliskV6.Forms.Diagonal.escape_iff_no_port (A : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Forms.Diagonal.EscapeT A ↔ ∀ (d : ObeliskV6.Forms.Diagonal.Dir), A.fixPoly d.u d.w ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.escape_iff_no_port

/--
info: 'ObeliskV6.Forms.Diagonal.port_sq_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.port_sq_square

/--
info: ObeliskV6.Forms.Diagonal.port_sq_square (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
  (h : A.fixPoly u w = 0) : ∃ (s : Rat), A.sq = s * s
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.port_sq_square

/--
info: 'ObeliskV6.Forms.Diagonal.square_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.square_port

/--
info: ObeliskV6.Forms.Diagonal.square_port (A : ObeliskV6.Forms.Traceless.Traceless) (s : Rat) (hs : A.sq = s * s) :
  ∃ (d : ObeliskV6.Forms.Diagonal.Dir), A.fixPoly d.u d.w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.square_port

/--
info: 'ObeliskV6.Forms.Diagonal.escape_iff_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.escape_iff_not_square

/--
info: ObeliskV6.Forms.Diagonal.escape_iff_not_square (A : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Forms.Diagonal.EscapeT A ↔ ¬∃ (s : Rat), A.sq = s * s
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.escape_iff_not_square

/--
info: 'ObeliskV6.Forms.Diagonal.interior_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.interior_escape

/--
info: ObeliskV6.Forms.Diagonal.interior_escape (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0) :
  ObeliskV6.Forms.Diagonal.EscapeT A
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.interior_escape

/--
info: def ObeliskV6.Forms.Diagonal.J : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := -1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.J

/--
info: 'ObeliskV6.Forms.Diagonal.J_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.J_sq

/--
info: ObeliskV6.Forms.Diagonal.J_sq : ObeliskV6.Forms.Diagonal.J.sq = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.J_sq

/--
info: 'ObeliskV6.Forms.Diagonal.J_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.J_escape

/--
info: ObeliskV6.Forms.Diagonal.J_escape : ObeliskV6.Forms.Diagonal.EscapeT ObeliskV6.Forms.Diagonal.J
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.J_escape

/--
info: 'ObeliskV6.Forms.Diagonal.boundary_not_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.boundary_not_escape

/--
info: ObeliskV6.Forms.Diagonal.boundary_not_escape (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq = 0) :
  ¬ObeliskV6.Forms.Diagonal.EscapeT A
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.boundary_not_escape

/--
info: 'ObeliskV6.Forms.Diagonal.boundary_fixed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.boundary_fixed_unique

/--
info: ObeliskV6.Forms.Diagonal.boundary_fixed_unique (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : A ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : A.sq = 0) (d d' : ObeliskV6.Forms.Diagonal.Dir)
  (hd : ObeliskV6.Forms.Diagonal.SameDir (ObeliskV6.Forms.Diagonal.act A d) d)
  (hd' : ObeliskV6.Forms.Diagonal.SameDir (ObeliskV6.Forms.Diagonal.act A d') d') :
  ObeliskV6.Forms.Diagonal.SameDir d d'
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.boundary_fixed_unique

/--
info: 'ObeliskV6.Forms.Diagonal.zero_not_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.zero_not_escape

/--
info: ObeliskV6.Forms.Diagonal.zero_not_escape : ¬ObeliskV6.Forms.Diagonal.EscapeT ObeliskV6.Forms.Traceless.Traceless.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.zero_not_escape

/--
info: def ObeliskV6.Forms.Diagonal.Zt : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 1, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.Zt

/--
info: def ObeliskV6.Forms.Diagonal.Xt : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := 1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.Xt

/--
info: 'ObeliskV6.Forms.Diagonal.Z_not_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.Z_not_escape

/--
info: ObeliskV6.Forms.Diagonal.Z_not_escape : ¬ObeliskV6.Forms.Diagonal.EscapeT ObeliskV6.Forms.Diagonal.Zt
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.Z_not_escape

/--
info: 'ObeliskV6.Forms.Diagonal.X_not_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.X_not_escape

/--
info: ObeliskV6.Forms.Diagonal.X_not_escape : ¬ObeliskV6.Forms.Diagonal.EscapeT ObeliskV6.Forms.Diagonal.Xt
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.X_not_escape

/--
info: 'ObeliskV6.Forms.Diagonal.exterior_rational_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.exterior_rational_escape

/--
info: ObeliskV6.Forms.Diagonal.exterior_rational_escape :
  0 < (ObeliskV6.Forms.Traceless.ofForm (ObeliskV6.Forms.BinaryForm.remainder 1 0 (1 / 2))).sq ∧
    ObeliskV6.Forms.Diagonal.EscapeT
      (ObeliskV6.Forms.Traceless.ofForm (ObeliskV6.Forms.BinaryForm.remainder 1 0 (1 / 2)))
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.exterior_rational_escape

/--
info: structure ObeliskV6.Forms.Diagonal.DirC : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.Diagonal.DirC.u : ObeliskV6.Forms.Gauss.GQ
  ObeliskV6.Forms.Diagonal.DirC.w : ObeliskV6.Forms.Gauss.GQ
  ObeliskV6.Forms.Diagonal.DirC.ne : self.u ≠ 0 ∨ self.w ≠ 0
constructor:
  ObeliskV6.Forms.Diagonal.DirC.mk (u w : ObeliskV6.Forms.Gauss.GQ) (ne : u ≠ 0 ∨ w ≠ 0) : ObeliskV6.Forms.Diagonal.DirC
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.DirC

/--
info: def ObeliskV6.Forms.Diagonal.SameDirC : ObeliskV6.Forms.Diagonal.DirC → ObeliskV6.Forms.Diagonal.DirC → Prop :=
fun (d d' : ObeliskV6.Forms.Diagonal.DirC) => ObeliskV6.Forms.ComplexChange.Same d.u d.w d'.u d'.w
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.SameDirC

/--
info: 'ObeliskV6.Forms.Diagonal.appC_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.appC_ne

/--
info: ObeliskV6.Forms.Diagonal.appC_ne (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ)
  (h : A.app u w ≠ (0, 0)) : (A.app u w).fst ≠ 0 ∨ (A.app u w).snd ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.appC_ne

/--
info: def ObeliskV6.Forms.Diagonal.actC : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.Diagonal.DirC → ObeliskV6.Forms.Diagonal.DirC :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) (d : ObeliskV6.Forms.Diagonal.DirC) =>
  if h : A.app d.u d.w = (0, 0) then d else { u := (A.app d.u d.w).fst, w := (A.app d.u d.w).snd, ne := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.actC

/--
info: 'ObeliskV6.Forms.Diagonal.fixPolyC_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.fixPolyC_wedge

/--
info: ObeliskV6.Forms.Diagonal.fixPolyC_wedge (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ) :
  A.fixPoly u w = u * (A.app u w).snd - w * (A.app u w).fst
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.fixPolyC_wedge

/--
info: 'ObeliskV6.Forms.Diagonal.negC_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.negC_eq_zero

/--
info: ObeliskV6.Forms.Diagonal.negC_eq_zero (z : ObeliskV6.Forms.Gauss.GQ) : -z = 0 ↔ z = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.negC_eq_zero

/--
info: 'ObeliskV6.Forms.Diagonal.sameC_act_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.sameC_act_eq

/--
info: ObeliskV6.Forms.Diagonal.sameC_act_eq (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ) :
  (A.app u w).fst * w - (A.app u w).snd * u = -A.fixPoly u w
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.sameC_act_eq

/--
info: 'ObeliskV6.Forms.Diagonal.actC_same_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.actC_same_iff

/--
info: ObeliskV6.Forms.Diagonal.actC_same_iff (A : ObeliskV6.Forms.ComplexChange.CT) (d : ObeliskV6.Forms.Diagonal.DirC) :
  ObeliskV6.Forms.Diagonal.SameDirC (ObeliskV6.Forms.Diagonal.actC A d) d ↔ A.fixPoly d.u d.w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.actC_same_iff

/--
info: def ObeliskV6.Forms.Diagonal.EscapeC : ObeliskV6.Forms.ComplexChange.CT → Prop :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) =>
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.Diagonal.SameDirC (ObeliskV6.Forms.Diagonal.actC A)
-/
#guard_msgs in
#print ObeliskV6.Forms.Diagonal.EscapeC

/--
info: 'ObeliskV6.Forms.Diagonal.escapeC_iff_no_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.escapeC_iff_no_port

/--
info: ObeliskV6.Forms.Diagonal.escapeC_iff_no_port (A : ObeliskV6.Forms.ComplexChange.CT) :
  ObeliskV6.Forms.Diagonal.EscapeC A ↔ ∀ (d : ObeliskV6.Forms.Diagonal.DirC), A.fixPoly d.u d.w ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.escapeC_iff_no_port

/--
info: 'ObeliskV6.Forms.Diagonal.J_not_escape_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.J_not_escape_complex

/--
info: ObeliskV6.Forms.Diagonal.J_not_escape_complex : ¬ObeliskV6.Forms.Diagonal.EscapeC ObeliskV6.Forms.ComplexChange.J
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.J_not_escape_complex

/--
info: 'ObeliskV6.Forms.Diagonal.J_fixed_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.J_fixed_pair

/--
info: ObeliskV6.Forms.Diagonal.J_fixed_pair :
  ObeliskV6.Forms.Diagonal.SameDirC
      (ObeliskV6.Forms.Diagonal.actC ObeliskV6.Forms.ComplexChange.J
        { u := 1, w := ObeliskV6.Forms.Gauss.GQ.I, ne := ⋯ })
      { u := 1, w := ObeliskV6.Forms.Gauss.GQ.I, ne := ⋯ } ∧
    ObeliskV6.Forms.Diagonal.SameDirC
        (ObeliskV6.Forms.Diagonal.actC ObeliskV6.Forms.ComplexChange.J
          { u := 1, w := -ObeliskV6.Forms.Gauss.GQ.I, ne := ⋯ })
        { u := 1, w := -ObeliskV6.Forms.Gauss.GQ.I, ne := ⋯ } ∧
      ¬ObeliskV6.Forms.ComplexChange.Same 1 ObeliskV6.Forms.Gauss.GQ.I 1 (-ObeliskV6.Forms.Gauss.GQ.I) ∧
        ObeliskV6.Forms.Gauss.GQ.I.conj = -ObeliskV6.Forms.Gauss.GQ.I
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.J_fixed_pair

/--
info: 'ObeliskV6.Forms.Diagonal.interior_fixed_not_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Diagonal.interior_fixed_not_real

/--
info: ObeliskV6.Forms.Diagonal.interior_fixed_not_real (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0)
  (d : ObeliskV6.Forms.Diagonal.DirC)
  (hd :
    ObeliskV6.Forms.Diagonal.SameDirC (ObeliskV6.Forms.Diagonal.actC (ObeliskV6.Forms.ComplexChange.ofReal A) d) d) :
  (ObeliskV6.Forms.ComplexChange.ofReal A).fixPoly d.u.conj d.w.conj = 0 ∧
    ¬ObeliskV6.Forms.ComplexChange.Same d.u d.w d.u.conj d.w.conj
-/
#guard_msgs in
#check ObeliskV6.Forms.Diagonal.interior_fixed_not_real
