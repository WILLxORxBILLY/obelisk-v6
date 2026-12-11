import ObeliskV6.Bridges.DictionaryForced

/-! # Guard entries for `ObeliskV6.Bridges.DictionaryForced`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.DictionaryForced — `core/ObeliskV6/Bridges/DictionaryForced.lean` -/

/--
info: structure ObeliskV6.Bridges.DictionaryForced.Biquad (F : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.DictionaryForced.Biquad.a : F
  ObeliskV6.Bridges.DictionaryForced.Biquad.b : F
  ObeliskV6.Bridges.DictionaryForced.Biquad.c : F
  ObeliskV6.Bridges.DictionaryForced.Biquad.d : F
constructor:
  ObeliskV6.Bridges.DictionaryForced.Biquad.mk {F : Type} (a b c d : F) : ObeliskV6.Bridges.DictionaryForced.Biquad F
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.Biquad

/--
info: def ObeliskV6.Bridges.DictionaryForced.mul : {F : Type} →
  [Lean.Grind.Field F] →
    F →
      F →
        ObeliskV6.Bridges.DictionaryForced.Biquad F →
          ObeliskV6.Bridges.DictionaryForced.Biquad F → ObeliskV6.Bridges.DictionaryForced.Biquad F :=
fun {F : Type} [Lean.Grind.Field F] (p q : F) (x y : ObeliskV6.Bridges.DictionaryForced.Biquad F) =>
  { a := x.a * y.a + p * x.b * y.b + q * x.c * y.c + p * q * x.d * y.d,
    b := x.a * y.b + x.b * y.a + q * x.c * y.d + q * x.d * y.c,
    c := x.a * y.c + x.c * y.a + p * x.b * y.d + p * x.d * y.b, d := x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.mul

/--
info: def ObeliskV6.Bridges.DictionaryForced.sgn : {F : Type} → [Lean.Grind.Field F] → Bool → F :=
fun {F : Type} [Lean.Grind.Field F] (ε : Bool) => if ε = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.sgn

/--
info: 'ObeliskV6.Bridges.DictionaryForced.sgn_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.sgn_sq

/--
info: ObeliskV6.Bridges.DictionaryForced.sgn_sq {F : Type} [Lean.Grind.Field F] (ε : Bool) :
  ObeliskV6.Bridges.DictionaryForced.sgn ε * ObeliskV6.Bridges.DictionaryForced.sgn ε = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.sgn_sq

/--
info: def ObeliskV6.Bridges.DictionaryForced.act : {F : Type} →
  [Lean.Grind.Field F] →
    Bool → Bool → ObeliskV6.Bridges.DictionaryForced.Biquad F → ObeliskV6.Bridges.DictionaryForced.Biquad F :=
fun {F : Type} [Lean.Grind.Field F] (ε δ : Bool) (v : ObeliskV6.Bridges.DictionaryForced.Biquad F) =>
  { a := v.a, b := ObeliskV6.Bridges.DictionaryForced.sgn ε * v.b, c := ObeliskV6.Bridges.DictionaryForced.sgn δ * v.c,
    d := ObeliskV6.Bridges.DictionaryForced.sgn ε * ObeliskV6.Bridges.DictionaryForced.sgn δ * v.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.act

/--
info: 'ObeliskV6.Bridges.DictionaryForced.act_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.act_mul

/--
info: ObeliskV6.Bridges.DictionaryForced.act_mul {F : Type} [Lean.Grind.Field F] (p q : F) (ε δ : Bool)
  (x y : ObeliskV6.Bridges.DictionaryForced.Biquad F) :
  ObeliskV6.Bridges.DictionaryForced.act ε δ (ObeliskV6.Bridges.DictionaryForced.mul p q x y) =
    ObeliskV6.Bridges.DictionaryForced.mul p q (ObeliskV6.Bridges.DictionaryForced.act ε δ x)
      (ObeliskV6.Bridges.DictionaryForced.act ε δ y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.act_mul

/--
info: 'ObeliskV6.Bridges.DictionaryForced.act_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.act_comp

/--
info: ObeliskV6.Bridges.DictionaryForced.act_comp {F : Type} [Lean.Grind.Field F] (ε δ ε' δ' : Bool)
  (v : ObeliskV6.Bridges.DictionaryForced.Biquad F) :
  ObeliskV6.Bridges.DictionaryForced.act ε δ (ObeliskV6.Bridges.DictionaryForced.act ε' δ' v) =
    ObeliskV6.Bridges.DictionaryForced.act (ε ^^ ε') (δ ^^ δ') v
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.act_comp

/--
info: def ObeliskV6.Bridges.DictionaryForced.Xb : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Bridges.DictionaryForced.Biquad F :=
fun {F : Type} [Lean.Grind.Field F] => { a := 0, b := 1, c := 0, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.Xb

/--
info: def ObeliskV6.Bridges.DictionaryForced.Yb : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Bridges.DictionaryForced.Biquad F :=
fun {F : Type} [Lean.Grind.Field F] => { a := 0, b := 0, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.Yb

/--
info: 'ObeliskV6.Bridges.DictionaryForced.neg_one_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.neg_one_ne

/--
info: ObeliskV6.Bridges.DictionaryForced.neg_one_ne {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) : -1 ≠ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.neg_one_ne

/--
info: 'ObeliskV6.Bridges.DictionaryForced.only_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.only_port

/--
info: ObeliskV6.Bridges.DictionaryForced.only_port {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) (ε δ : Bool)
  (hb : (ObeliskV6.Bridges.DictionaryForced.act ε δ ObeliskV6.Bridges.DictionaryForced.Xb).b = -1)
  (hc : (ObeliskV6.Bridges.DictionaryForced.act ε δ ObeliskV6.Bridges.DictionaryForced.Yb).c = 1) : ε = true ∧ δ = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.only_port

/--
info: 'ObeliskV6.Bridges.DictionaryForced.only_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.only_conj

/--
info: ObeliskV6.Bridges.DictionaryForced.only_conj {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) (ε δ : Bool)
  (hb : (ObeliskV6.Bridges.DictionaryForced.act ε δ ObeliskV6.Bridges.DictionaryForced.Xb).b = 1)
  (hc : (ObeliskV6.Bridges.DictionaryForced.act ε δ ObeliskV6.Bridges.DictionaryForced.Yb).c = -1) :
  ε = false ∧ δ = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.only_conj

/--
info: def ObeliskV6.Bridges.DictionaryForced.xor2 : Bool × Bool → Bool × Bool → Bool × Bool :=
fun (g h : Bool × Bool) => (g.fst ^^ h.fst, g.snd ^^ h.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.xor2

/--
info: def ObeliskV6.Bridges.DictionaryForced.dictionary : Bool × Bool → Bool × Bool :=
fun (g : Bool × Bool) => g
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.dictionary

/--
info: 'ObeliskV6.Bridges.DictionaryForced.dictionary_hom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.dictionary_hom

/--
info: ObeliskV6.Bridges.DictionaryForced.dictionary_hom (g h : Bool × Bool) :
  ObeliskV6.Bridges.DictionaryForced.dictionary (ObeliskV6.Bridges.DictionaryForced.xor2 g h) =
    ObeliskV6.Bridges.DictionaryForced.xor2 (ObeliskV6.Bridges.DictionaryForced.dictionary g)
      (ObeliskV6.Bridges.DictionaryForced.dictionary h)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.dictionary_hom

/--
info: 'ObeliskV6.Bridges.DictionaryForced.dictionary_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.dictionary_forced

/--
info: ObeliskV6.Bridges.DictionaryForced.dictionary_forced {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0)
  (φ : Bool × Bool → Bool × Bool)
  (hmul :
    ∀ (g h : Bool × Bool),
      φ (ObeliskV6.Bridges.DictionaryForced.xor2 g h) = ObeliskV6.Bridges.DictionaryForced.xor2 (φ g) (φ h))
  (hExB :
    (ObeliskV6.Bridges.DictionaryForced.act (φ (true, false)).fst (φ (true, false)).snd
          ObeliskV6.Bridges.DictionaryForced.Xb).b =
      -1)
  (hExC :
    (ObeliskV6.Bridges.DictionaryForced.act (φ (true, false)).fst (φ (true, false)).snd
          ObeliskV6.Bridges.DictionaryForced.Yb).c =
      1)
  (hCB :
    (ObeliskV6.Bridges.DictionaryForced.act (φ (false, true)).fst (φ (false, true)).snd
          ObeliskV6.Bridges.DictionaryForced.Xb).b =
      1)
  (hCC :
    (ObeliskV6.Bridges.DictionaryForced.act (φ (false, true)).fst (φ (false, true)).snd
          ObeliskV6.Bridges.DictionaryForced.Yb).c =
      -1)
  (g : Bool × Bool) : φ g = ObeliskV6.Bridges.DictionaryForced.dictionary g
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.dictionary_forced

/--
info: 'ObeliskV6.Bridges.DictionaryForced.dictionary_acts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.dictionary_acts

/--
info: ObeliskV6.Bridges.DictionaryForced.dictionary_acts {F : Type} [Lean.Grind.Field F] :
  (ObeliskV6.Bridges.DictionaryForced.act (ObeliskV6.Bridges.DictionaryForced.dictionary (true, false)).fst
          (ObeliskV6.Bridges.DictionaryForced.dictionary (true, false)).snd ObeliskV6.Bridges.DictionaryForced.Xb).b =
      -1 ∧
    (ObeliskV6.Bridges.DictionaryForced.act (ObeliskV6.Bridges.DictionaryForced.dictionary (true, false)).fst
            (ObeliskV6.Bridges.DictionaryForced.dictionary (true, false)).snd ObeliskV6.Bridges.DictionaryForced.Yb).c =
        1 ∧
      (ObeliskV6.Bridges.DictionaryForced.act (ObeliskV6.Bridges.DictionaryForced.dictionary (false, true)).fst
              (ObeliskV6.Bridges.DictionaryForced.dictionary (false, true)).snd
              ObeliskV6.Bridges.DictionaryForced.Xb).b =
          1 ∧
        (ObeliskV6.Bridges.DictionaryForced.act (ObeliskV6.Bridges.DictionaryForced.dictionary (false, true)).fst
              (ObeliskV6.Bridges.DictionaryForced.dictionary (false, true)).snd
              ObeliskV6.Bridges.DictionaryForced.Yb).c =
          -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.dictionary_acts

/--
info: 'ObeliskV6.Bridges.DictionaryForced.port_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.port_root

/--
info: ObeliskV6.Bridges.DictionaryForced.port_root {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) (t x z : F) :
  ObeliskV6.Bridges.OneForm.Isotropic t x z ↔
    ObeliskV6.Forms.SquareClass.IsSquare (-ObeliskV6.Bridges.OneForm.det t x z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.port_root

/--
info: 'ObeliskV6.Bridges.DictionaryForced.conj_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.conj_root

/--
info: ObeliskV6.Bridges.DictionaryForced.conj_root {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) :
  (∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort ObeliskV6.Forms.SquareClass.J u w) ↔
    ObeliskV6.Forms.SquareClass.IsSquare (-1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.conj_root

/--
info: def ObeliskV6.Bridges.DictionaryForced.mul2 : {F : Type} → [Lean.Grind.Field F] → F × F → F × F → F × F :=
fun {F : Type} [Lean.Grind.Field F] (x y : F × F) => (x.fst * y.fst + 2 * x.snd * y.snd, x.fst * y.snd + x.snd * y.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.mul2

/--
info: def ObeliskV6.Bridges.DictionaryForced.flip2 : {F : Type} → [Lean.Grind.Field F] → F × F → F × F :=
fun {F : Type} [Lean.Grind.Field F] (x : F × F) => (x.fst, -x.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.DictionaryForced.flip2

/--
info: 'ObeliskV6.Bridges.DictionaryForced.same_auto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.same_auto

/--
info: ObeliskV6.Bridges.DictionaryForced.same_auto {F : Type} [Lean.Grind.Field F] (s : F) (h : -1 = 2 * (s * s)) :
  ObeliskV6.Bridges.DictionaryForced.mul2 (0, s) (0, s) = (-1, 0) ∧
    ObeliskV6.Bridges.DictionaryForced.flip2 (0, s) = (0, -s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.same_auto

/--
info: 'ObeliskV6.Bridges.DictionaryForced.rat_not_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DictionaryForced.rat_not_same

/--
info: ObeliskV6.Bridges.DictionaryForced.rat_not_same : ¬∃ (s : Rat), -1 = 2 * (s * s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DictionaryForced.rat_not_same
