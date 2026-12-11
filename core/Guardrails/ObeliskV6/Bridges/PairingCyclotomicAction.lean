import ObeliskV6.Bridges.PairingCyclotomicAction

/-! # Guard entries for `ObeliskV6.Bridges.PairingCyclotomicAction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingCyclotomicAction — `core/ObeliskV6/Bridges/PairingCyclotomicAction.lean` -/

/--
info: def ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic : {R : Type} →
  {d : R} →
    {α β : Type} →
      ((α → R) → β → R) →
        (α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) →
          β → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d :=
fun {R : Type} {d : R} {α β : Type} (T : (α → R) → β → R)
    (f : α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) (p : β) =>
  { re := T (fun (q : α) => (f q).re) p, im := T (fun (q : α) => (f q).im) p }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_congr' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_congr

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_congr {R : Type} {d : R} {α β : Type} {T U : (α → R) → β → R}
  (h : ∀ (f : α → R), T f = U f) (f : α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) :
  ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T f =
    ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic U f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_congr

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_comp' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_comp

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_comp {R : Type} {d : R} {α β γ : Type} (T : (β → R) → γ → R)
  (U : (α → R) → β → R) (f : α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) :
  ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic (fun (x : α → R) => T (U x)) f =
    ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T
      (ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic U f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_comp

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_add' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_add

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_add {R : Type} [Lean.Grind.CommRing R] {d : R} {α β : Type}
  (T : (α → R) → β → R) (hadd : ∀ (f g : α → R), (T fun (p : α) => f p + g p) = fun (p : β) => T f p + T g p)
  (f g : α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) :
  (ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T fun (p : α) => f p + g p) = fun (p : β) =>
    ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T f p +
      ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T g p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_add

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_scale' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_scale

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_scale {R : Type} [Lean.Grind.CommRing R] {d : R} {α β : Type}
  (T : (α → R) → β → R) (hadd : ∀ (f g : α → R), (T fun (p : α) => f p + g p) = fun (p : β) => T f p + T g p)
  (hscale : ∀ (z : R) (f : α → R), (T fun (p : α) => z * f p) = fun (p : β) => z * T f p)
  (z : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d)
  (f : α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) :
  (ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T fun (p : α) => z * f p) = fun (p : β) =>
    z * ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T f p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_scale

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_scale_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_scale_operator

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_scale_operator {R : Type} [Lean.Grind.CommRing R] {d : R}
  {α β : Type} (z : R) (T : (α → R) → β → R) (f : α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) :
  ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic (fun (v : α → R) (p : β) => z * T v p) f = fun (p : β) =>
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed z *
      ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T f p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_scale_operator

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_zero' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_zero

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_zero {R : Type} [Lean.Grind.CommRing R] {d : R} {α β : Type}
  (T : (α → R) → β → R) (hz : (T fun (x : α) => 0) = fun (x : β) => 0) :
  (ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T fun (x : α) => 0) = fun (x : β) => 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_zero

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_embed' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_embed

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_embed {R : Type} [Lean.Grind.CommRing R] {d : R} {α β : Type}
  (T : (α → R) → β → R) (hz : (T fun (x : α) => 0) = fun (x : β) => 0) (f : α → R) :
  (ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic T fun (p : α) =>
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed (f p)) =
    fun (p : β) => Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed (T f p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic_embed

/--
info: @[reducible] def ObeliskV6.Bridges.PairingCyclotomicAction.VecC : Nat →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge → Obelisk.Readings.Pairing.PairingIsing.Charges.Charge → Type :=
fun (n : Nat) (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCyclotomicAction.VecC

/--
info: def ObeliskV6.Bridges.PairingCyclotomicAction.addC : {α : Type} →
  (α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) →
    (α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) →
      α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun {α : Type} (f g : α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) (p : α) => f p + g p
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCyclotomicAction.addC

/--
info: def ObeliskV6.Bridges.PairingCyclotomicAction.scaleC : {α : Type} →
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff →
    (α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) →
      α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun {α : Type} (z : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff)
    (f : α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff) (p : α) =>
  z * f p
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCyclotomicAction.scaleC

/--
info: def ObeliskV6.Bridges.PairingCyclotomicAction.zeroC : {α : Type} →
  α → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun {α : Type} (x : α) => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCyclotomicAction.zeroC

/--
info: def ObeliskV6.Bridges.PairingCyclotomicAction.embedVec : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b → ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b :=
fun {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) =>
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar (f p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCyclotomicAction.embedVec

/--
info: def ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b →
          Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex) →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b →
          Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex :=
fun {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
    {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b →
        Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex) =>
  ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d) f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex

/--
info: def ObeliskV6.Bridges.PairingCyclotomicAction.evalC : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
      ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b → ObeliskV6.Bridges.PairingCyclotomicAction.VecC m a b :=
fun {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
    {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b) =>
  ObeliskV6.Bridges.PairingCyclotomicAction.liftQuadratic (ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d) f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCyclotomicAction.evalC

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_add

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_add {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f g :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b →
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex) :
  (ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d
      fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) => f p + g p) =
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) =>
    ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d f p +
      ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d g p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_add

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_scale

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_scale {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (z : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b →
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex) :
  (ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d
      fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) => z * f p) =
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) =>
    z * ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d f p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_scale

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_add

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_add {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f g : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC d (ObeliskV6.Bridges.PairingCyclotomicAction.addC f g) =
    ObeliskV6.Bridges.PairingCyclotomicAction.addC (ObeliskV6.Bridges.PairingCyclotomicAction.evalC d f)
      (ObeliskV6.Bridges.PairingCyclotomicAction.evalC d g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_add

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_scale

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_scale {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (z : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff)
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC d (ObeliskV6.Bridges.PairingCyclotomicAction.scaleC z f) =
    ObeliskV6.Bridges.PairingCyclotomicAction.scaleC z (ObeliskV6.Bridges.PairingCyclotomicAction.evalC d f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_scale

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_zero

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_zero {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} :
  (ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d
      fun (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) => 0) =
    fun (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) => 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_zero

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_zero

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_zero {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC d ObeliskV6.Bridges.PairingCyclotomicAction.zeroC =
    ObeliskV6.Bridges.PairingCyclotomicAction.zeroC
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_zero

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_comp

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_comp {n m k : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC (d.comp e) f =
    ObeliskV6.Bridges.PairingCyclotomicAction.evalC d (ObeliskV6.Bridges.PairingCyclotomicAction.evalC e f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_comp

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_identity

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_identity {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity n) f = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_identity

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_congr

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_congr {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h :
    ∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f = Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e f)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC d f = ObeliskV6.Bridges.PairingCyclotomicAction.evalC e f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_congr

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_related

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_related {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC d f = ObeliskV6.Bridges.PairingCyclotomicAction.evalC e f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_related

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_scale_term' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_scale_term

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_scale_term {n m : Nat}
  (z : Obelisk.Readings.Pairing.PairingIsing.Scalar) (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b →
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z d)
      f =
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) =>
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed z *
      ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d f p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_scale_term

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_scale_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_scale_term

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_scale_term {n m : Nat}
  (z : Obelisk.Readings.Pairing.PairingIsing.Scalar) (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : ObeliskV6.Bridges.PairingCyclotomicAction.VecC n a b) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z d) f =
    ObeliskV6.Bridges.PairingCyclotomicAction.scaleC (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar z)
      (ObeliskV6.Bridges.PairingCyclotomicAction.evalC d f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_scale_term

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_embed

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_embed {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  (ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex d
      fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) =>
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed (f p)) =
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m a b) =>
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalComplex_embed

/--
info: 'ObeliskV6.Bridges.PairingCyclotomicAction.evalC_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCyclotomicAction.evalC_embed

/--
info: ObeliskV6.Bridges.PairingCyclotomicAction.evalC_embed {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  ObeliskV6.Bridges.PairingCyclotomicAction.evalC d (ObeliskV6.Bridges.PairingCyclotomicAction.embedVec f) =
    ObeliskV6.Bridges.PairingCyclotomicAction.embedVec (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCyclotomicAction.evalC_embed
