import ObeliskV6.Bridges.QuaternionFieldDictionaryJoin

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionFieldDictionaryJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionFieldDictionaryJoin — `core/ObeliskV6/Bridges/QuaternionFieldDictionaryJoin.lean` -/

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_four_ne_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_four_ne_zero

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_four_ne_zero : 4 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_four_ne_zero

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_neg_one_eq_two_four_sq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_neg_one_eq_two_four_sq

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_neg_one_eq_two_four_sq : -1 = 2 * 4 * 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_neg_one_eq_two_four_sq

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_two_eq_neg_one_eight_sq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_two_eq_neg_one_eight_sq

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_two_eq_neg_one_eight_sq : 2 = -1 * 8 * 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_two_eq_neg_one_eight_sq

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_same_auto_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_same_auto_roots

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_same_auto_roots :
  List.filter (fun (s : Fin 11) => -1 == 2 * (s * s)) (List.finRange 11) = [4, 7]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_same_auto_roots

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_dictionary_witness' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_dictionary_witness

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_dictionary_witness :
  4 ≠ 0 ∧
    -1 = 2 * 4 * 4 ∧
      2 = -1 * 8 * 8 ∧
        ObeliskV6.Cited.QuaternionEmbedding.classSign ObeliskV6.Cited.QuaternionEmbedding.obstruction = 1 ∧
          ∀ (g h k : ObeliskV6.Bridges.QuaternionClass.Q),
            (ObeliskV6.Bridges.QuaternionClass.c3 g h k + ObeliskV6.Bridges.QuaternionFieldAnomaly.sym g h k +
                        ObeliskV6.Bridges.QuaternionFieldAnomaly.sy h k +
                      ObeliskV6.Bridges.QuaternionFieldAnomaly.sy (ObeliskV6.Bridges.QuaternionClass.mul g h) k +
                    ObeliskV6.Bridges.QuaternionFieldAnomaly.sy g (ObeliskV6.Bridges.QuaternionClass.mul h k) +
                  ObeliskV6.Bridges.QuaternionFieldAnomaly.sy g h) %
                2 =
              0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.f11_dictionary_witness

/--
info: def ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq : {F : Type} → [Lean.Grind.Field F] → F → F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (a b : F) => a ≠ 0 ∧ b ≠ 0 ∧ ∃ (s : F), s ≠ 0 ∧ a = b * (s * s)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_refl

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_refl {F : Type} [Lean.Grind.Field F] {a : F} (ha : a ≠ 0) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq a a
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_refl

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_symm

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_symm {F : Type} [Lean.Grind.Field F] {a b : F}
  (h : ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq a b) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_symm

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_trans

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_trans {F : Type} [Lean.Grind.Field F] {a b c : F}
  (h1 : ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq a b)
  (h2 : ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq b c) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq a c
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_trans

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_iff_mul_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_iff_mul_square

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_iff_mul_square {F : Type} [Lean.Grind.Field F] {a b : F}
  (ha : a ≠ 0) (hb : b ≠ 0) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq a b ↔ ObeliskV6.Forms.SquareClass.IsSquare (a * b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.sameSq_iff_mul_square

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.ofNat_expand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.ofNat_expand

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.ofNat_expand {F : Type} [Lean.Grind.Field F] :
  2 = 1 + 1 ∧ 3 = 2 + 1 ∧ 4 = 3 + 1 ∧ 8 = 4 + 4 ∧ 11 = 8 + 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.ofNat_expand

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_four_mul_three_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_four_mul_three_one

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_four_mul_three_one {F : Type} [Lean.Grind.Field F]
  (h11 : 11 = 0) : 4 * (3 * 1) = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_four_mul_three_one

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_four_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_four_ne_zero

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_four_ne_zero {F : Type} [Lean.Grind.Field F] (h11 : 11 = 0) :
  4 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_four_ne_zero

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_three_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_three_ne_zero

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_three_ne_zero {F : Type} [Lean.Grind.Field F] (h11 : 11 = 0) :
  3 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_three_ne_zero

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_ne_zero

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_ne_zero {F : Type} [Lean.Grind.Field F] (h11 : 11 = 0) :
  2 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_ne_zero

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_eight_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_eight_ne_zero

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_eight_ne_zero {F : Type} [Lean.Grind.Field F] (h11 : 11 = 0) :
  8 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_eight_ne_zero

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_ne_zero

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_ne_zero {F : Type} [Lean.Grind.Field F] : -1 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_ne_zero

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_eq_two_four_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_eq_two_four_sq

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_eq_two_four_sq {F : Type} [Lean.Grind.Field F]
  (h11 : 11 = 0) : -1 = 2 * 4 * 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_eq_two_four_sq

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_eq_two_mul_four_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_eq_two_mul_four_sq

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_eq_two_mul_four_sq {F : Type} [Lean.Grind.Field F]
  (h11 : 11 = 0) : -1 = 2 * (4 * 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_neg_one_eq_two_mul_four_sq

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_eq_neg_one_mul_eight_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_eq_neg_one_mul_eight_sq

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_eq_neg_one_mul_eight_sq {F : Type} [Lean.Grind.Field F]
  (h11 : 11 = 0) : 2 = -1 * (8 * 8)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_eq_neg_one_mul_eight_sq

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_same_auto_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_same_auto_four

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_same_auto_four {F : Type} [Lean.Grind.Field F] (h11 : 11 = 0) :
  ObeliskV6.Bridges.DictionaryForced.mul2 (0, 4) (0, 4) = (-1, 0) ∧
    ObeliskV6.Bridges.DictionaryForced.flip2 (0, 4) = (0, -4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_same_auto_four

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_sameSq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_sameSq_neg_one

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_sameSq_neg_one {F : Type} [Lean.Grind.Field F]
  (h11 : 11 = 0) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq (-1) 2 ∧
    ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq 2 (-1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_two_sameSq_neg_one

/--
info: def ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Bridges.DictionaryForced.Biquad F → ObeliskV6.Bridges.DictionaryForced.Biquad F :=
fun {F : Type} [Lean.Grind.Field F] (v : ObeliskV6.Bridges.DictionaryForced.Biquad F) =>
  { a := v.a, b := v.b, c := 4 * v.c, d := 4 * v.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced

/--
info: def ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.unembedForced : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Bridges.DictionaryForced.Biquad F → ObeliskV6.Bridges.DictionaryForced.Biquad F :=
fun {F : Type} [Lean.Grind.Field F] (v : ObeliskV6.Bridges.DictionaryForced.Biquad F) =>
  { a := v.a, b := v.b, c := 3 * v.c, d := 3 * v.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.unembedForced

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_left_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_left_inv

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_left_inv {F : Type} [Lean.Grind.Field F]
  (h11 : 11 = 0) (v : ObeliskV6.Bridges.DictionaryForced.Biquad F) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.unembedForced
      (ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced v) =
    v
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_left_inv

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_right_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_right_inv

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_right_inv {F : Type} [Lean.Grind.Field F]
  (h11 : 11 = 0) (v : ObeliskV6.Bridges.DictionaryForced.Biquad F) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced
      (ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.unembedForced v) =
    v
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_right_inv

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_mul

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_mul {F : Type} [Lean.Grind.Field F] (h11 : 11 = 0)
  (p : F) (x y : ObeliskV6.Bridges.DictionaryForced.Biquad F) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced (ObeliskV6.Bridges.DictionaryForced.mul p (-1) x y) =
    ObeliskV6.Bridges.DictionaryForced.mul p 2 (ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced x)
      (ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_mul

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_act' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_act

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_act {F : Type} [Lean.Grind.Field F] (ε δ : Bool)
  (v : ObeliskV6.Bridges.DictionaryForced.Biquad F) :
  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced (ObeliskV6.Bridges.DictionaryForced.act ε δ v) =
    ObeliskV6.Bridges.DictionaryForced.act ε δ (ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_embedForced_act

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_dictionary_coincides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_dictionary_coincides

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_dictionary_coincides {F : Type} [Lean.Grind.Field F]
  (h11 : 11 = 0) (t : F) :
  4 ≠ 0 ∧
    -1 = 2 * 4 * 4 ∧
      ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq 2 (-1) ∧
        ObeliskV6.Bridges.DictionaryForced.mul2 (0, 4) (0, 4) = (-1, 0) ∧
          ObeliskV6.Bridges.DictionaryForced.flip2 (0, 4) = (0, -4) ∧
            (∀ (x y : ObeliskV6.Bridges.DictionaryForced.Biquad F),
                ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced
                    (ObeliskV6.Bridges.DictionaryForced.mul t (-1) x y) =
                  ObeliskV6.Bridges.DictionaryForced.mul t 2
                    (ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced x)
                    (ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced y)) ∧
              (∀ (ε δ : Bool) (v : ObeliskV6.Bridges.DictionaryForced.Biquad F),
                  ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced
                      (ObeliskV6.Bridges.DictionaryForced.act ε δ v) =
                    ObeliskV6.Bridges.DictionaryForced.act ε δ
                      (ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.embedForced v)) ∧
                ObeliskV6.Cited.QuaternionEmbedding.classSign ObeliskV6.Cited.QuaternionEmbedding.obstruction = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.char11_dictionary_coincides

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.rat_not_sameSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.rat_not_sameSq

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.rat_not_sameSq :
  ¬ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq (-1) 2 ∧
    ¬ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.SameSq 2 (-1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.rat_not_sameSq

/--
info: 'ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.rat_no_mul2_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.rat_no_mul2_neg_one

/--
info: ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.rat_no_mul2_neg_one :
  ¬∃ (s : Rat), ObeliskV6.Bridges.DictionaryForced.mul2 (0, s) (0, s) = (-1, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionFieldDictionaryJoin.rat_no_mul2_neg_one
