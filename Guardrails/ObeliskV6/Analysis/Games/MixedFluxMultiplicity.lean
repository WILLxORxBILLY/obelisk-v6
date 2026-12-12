import ObeliskV6.Analysis.Games.MixedFluxMultiplicity

/-! # Guard entries for `ObeliskV6.Analysis.Games.MixedFluxMultiplicity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.MixedFluxMultiplicity — `ObeliskV6/Analysis/Games/MixedFluxMultiplicity.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 : ℕ → Type :=
fun (n : ℕ) => Fin n → ZMod 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.elemAb2_add_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.elemAb2_add_self

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.elemAb2_add_self {n : ℕ}
  (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : x + x = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.elemAb2_add_self

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_elemAb2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_elemAb2

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_elemAb2 (n : ℕ) :
  Fintype.card (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) = 2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_elemAb2

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.zmod2_eq_zero_or_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.zmod2_eq_zero_or_one

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.zmod2_eq_zero_or_one

/--
info: structure ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 (n : ℕ) : Type
number of parameters: 1
fields:
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.ω : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2
        n →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ℂ
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.unit_mod : ∀
      (a b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), self.ω a b d * star (self.ω a b d) = 1
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.cocycle : ∀
      (a b d e : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
      self.ω b d e * self.ω a (b + d) e * self.ω a b d = self.ω (a + b) d e * self.ω a b (d + e)
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.norm_left : ∀
      (b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), self.ω 0 b d = 1
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.norm_mid : ∀
      (a d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), self.ω a 0 d = 1
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.norm_right : ∀
      (a b : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), self.ω a b 0 = 1
constructor:
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.mk {n : ℕ}
    (ω :
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
          ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ℂ)
    (unit_mod : ∀ (a b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), ω a b d * star (ω a b d) = 1)
    (cocycle :
      ∀ (a b d e : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
        ω b d e * ω a (b + d) e * ω a b d = ω (a + b) d e * ω a b (d + e))
    (norm_left : ∀ (b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), ω 0 b d = 1)
    (norm_mid : ∀ (a d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), ω a 0 d = 1)
    (norm_right : ∀ (a b : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), ω a b 0 = 1) :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.ω_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.ω_ne_zero

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.ω_ne_zero {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (a b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : c.ω a b d ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.ω_ne_zero

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.star_eq_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.star_eq_inv

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.star_eq_inv {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (a b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : star (c.ω a b d) = (c.ω a b d)⁻¹
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3.star_eq_inv

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha : {n : ℕ} →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ℂ :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
  c.ω g x y * c.ω x y g * (c.ω x g y)⁻¹
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma : {n : ℕ} →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ℂ :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    (g h x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
  c.ω g h x * c.ω x g h * (c.ω g x h)⁻¹
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B : {n : ℕ} →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ℂ :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y *
    (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g y x)⁻¹
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_ne_zero

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_ne_zero {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_ne_zero

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_ne_zero

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_ne_zero {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g h x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h x ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_ne_zero

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_ne_zero

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_ne_zero {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x y ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_ne_zero

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_unit_mod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_unit_mod

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_unit_mod {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y *
      star (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y) =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_unit_mod

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_unit_mod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_unit_mod

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_unit_mod {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g h x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h x *
      star (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h x) =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_unit_mod

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_star_eq_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_star_eq_inv

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_star_eq_inv {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  star (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y) =
    (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y)⁻¹
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_star_eq_inv

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_star_eq_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_star_eq_inv

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_star_eq_inv {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g h x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  star (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h x) =
    (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h x)⁻¹
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_star_eq_inv

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_zero

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_zero {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_zero

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_cocycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_cocycle

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_cocycle {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y z : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g y z *
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x (y + z) =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g (x + y) z *
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha_cocycle

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_tensor_cocycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_tensor_cocycle

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_tensor_cocycle {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g h x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h x *
          ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h y *
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y *
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c h x y =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h (x + y) *
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c (g + h) x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma_tensor_cocycle

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_alt_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_alt_self

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_alt_self {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x x = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_alt_self

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_antisymm

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_antisymm {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x y =
    (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g y x)⁻¹
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_antisymm

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_bimult_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_bimult_right

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_bimult_right {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y z : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x (y + z) =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x y * ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_bimult_right

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_sq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_sq_one

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_sq_one {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x y ^ 2 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_sq_one

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_eq_inv

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_eq_inv {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x y)⁻¹ =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_eq_inv

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_symm

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_symm {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g y x = ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_symm

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_bimult_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_bimult_left

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_bimult_left {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g x y z : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g (x + y) z =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x z * ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g y z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_bimult_left

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_trilinear_flux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_trilinear_flux

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_trilinear_flux {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g h x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c (g + h) x y =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g x y * ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c h x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_trilinear_flux

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_self_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_self_flux

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_self_flux {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g g y = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_self_flux

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad : {n : ℕ} →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
      Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
  {
    carrier :=
      {z : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n |
        ∀ (y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
          ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g z y = 1},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mem_rad_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mem_rad_iff

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mem_rad_iff {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g z : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  z ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g ↔
    ∀ (y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g z y = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mem_rad_iff

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_inter_le_rad_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_inter_le_rad_add

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_inter_le_rad_add {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g ⊓ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c h ≤
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c (g + h)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_inter_le_rad_add

/--
info: structure ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
  Type
number of parameters: 7
fields:
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.U : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
      Matrix ι ι ℂ
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.unitary : ∀
      (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), self.U x * (self.U x).conjTranspose = 1
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.one_law : self.U 0 = 1
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.mul_law : ∀
      (x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
      self.U x * self.U y = ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y • self.U (x + y)
constructor:
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.mk {n : ℕ}
    {c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n}
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → Matrix ι ι ℂ)
    (unitary : ∀ (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), U x * (U x).conjTranspose = 1)
    (one_law : U 0 = 1)
    (mul_law :
      ∀ (x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
        U x * U y = ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g x y • U (x + y)) :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible : {n : ℕ} →
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n) →
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} →
      {ι : Type} →
        [inst : Fintype ι] →
          [inst_1 : DecidableEq ι] →
            [inst_2 : Nonempty ι] → ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι → Prop :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι) =>
  ∀ (M : Matrix ι ι ℂ),
    (∀ (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), M * ρ.U x = ρ.U x * M) → ∃ (lam : ℂ), M = lam • 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.unitary_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.unitary_left

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.unitary_left {n : ℕ}
  {c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n}
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : (ρ.U x).conjTranspose * ρ.U x = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.unitary_left

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.comm_of_B_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.comm_of_B_eq_one

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.comm_of_B_eq_one {n : ℕ}
  {c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n}
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (z y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)
  (hB : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B c g z y = 1) : ρ.U z * ρ.U y = ρ.U y * ρ.U z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep.comm_of_B_eq_one

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.irred_central_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.irred_central_scalar

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.irred_central_scalar {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (hIrr : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ)
  (z : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)
  (hz : z ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) : ∃ (lam : ℂ), lam * star lam = 1 ∧ ρ.U z = lam • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.irred_central_scalar

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_conjTranspose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_conjTranspose

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_conjTranspose {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
  (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
  (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A B).conjTranspose =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A.conjTranspose B.conjTranspose
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_conjTranspose

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_mul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_mul_mul

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_mul_mul {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
  (A₁ A₂ : Matrix ι₁ ι₁ ℂ) (B₁ B₂ : Matrix ι₂ ι₂ ℂ) :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (A₁ * A₂) (B₁ * B₂) =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A₁ B₁ * Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A₂ B₂
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_mul_mul

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_one_one

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_one_one {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] : Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) 1 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.kron_one_one

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep : {n : ℕ} →
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n) →
    {g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} →
      {ι₁ ι₂ : Type} →
        [inst : Fintype ι₁] →
          [inst_1 : DecidableEq ι₁] →
            [inst_2 : Nonempty ι₁] →
              [inst_3 : Fintype ι₂] →
                [inst_4 : DecidableEq ι₂] →
                  [inst_5 : Nonempty ι₂] →
                    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁ →
                      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c h ι₂ →
                        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c (g + h) (ι₁ × ι₂) :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    {g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
    (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c h ι₂) =>
  {
    U := fun (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h x •
        Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (ρ₁.U x) (ρ₂.U x),
    unitary := ⋯, one_law := ⋯, mul_law := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IntertwinerSpace : {n : ℕ} →
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n) →
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} →
      {ι₁ ι₂ : Type} →
        [inst : Fintype ι₁] →
          [inst_1 : DecidableEq ι₁] →
            [inst_2 : Nonempty ι₁] →
              [inst_3 : Fintype ι₂] →
                [inst_4 : DecidableEq ι₂] →
                  [inst_5 : Nonempty ι₂] →
                    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁ →
                      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂ → Submodule ℂ (Matrix ι₁ ι₂ ℂ) :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
    (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂) =>
  {
    carrier :=
      {M : Matrix ι₁ ι₂ ℂ | ∀ (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), ρ₁.U x * M = M * ρ₂.U x},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IntertwinerSpace

/--
info: @[reducible] def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.EndSpace : {n : ℕ} →
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n) →
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} →
      {ι : Type} →
        [inst : Fintype ι] →
          [inst_1 : DecidableEq ι] →
            [inst_2 : Nonempty ι] →
              ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι → Submodule ℂ (Matrix ι ι ℂ) :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι) =>
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IntertwinerSpace c ρ ρ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.EndSpace

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar : {n : ℕ} →
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n) →
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} →
      {ι : Type} →
        [inst : Fintype ι] →
          [inst_1 : DecidableEq ι] →
            [inst_2 : Nonempty ι] →
              ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι →
                ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ℂ :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
    (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
  (ρ.U x).trace
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_eq_zero_of_not_mem_rad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_eq_zero_of_not_mem_rad

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_eq_zero_of_not_mem_rad {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)
  (hx : x ∉ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c ρ x = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_eq_zero_of_not_mem_rad

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_on_rad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_on_rad

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_on_rad {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (hIrr : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ)
  (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)
  (hx : x ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) :
  ∃ (lam : ℂ),
    lam * star lam = 1 ∧
      ρ.U x = lam • 1 ∧ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c ρ x = (↑(Fintype.card ι) : ℂ) * lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_on_rad

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj : {n : ℕ} →
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n) →
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} →
      {ι₁ ι₂ : Type} →
        [inst : Fintype ι₁] →
          [inst_1 : DecidableEq ι₁] →
            [inst_2 : Nonempty ι₁] →
              [inst_3 : Fintype ι₂] →
                [inst_4 : DecidableEq ι₂] →
                  [inst_5 : Nonempty ι₂] →
                    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁ →
                      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂ →
                        Matrix ι₁ ι₂ ℂ →ₗ[ℂ] Matrix ι₁ ι₂ ℂ :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
    (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂) =>
  {
    toFun := fun (M : Matrix ι₁ ι₂ ℂ) =>
      (2 ^ n)⁻¹ • ∑ x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n, ρ₁.U x * M * (ρ₂.U x).conjTranspose,
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj_shift

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj_shift {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
  [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
  (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
  (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂)
  (y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) (M : Matrix ι₁ ι₂ ℂ) :
  ρ₁.U y * (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj c ρ₁ ρ₂ : Matrix ι₁ ι₂ ℂ → Matrix ι₁ ι₂ ℂ) M *
      (ρ₂.U y).conjTranspose =
    (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj c ρ₁ ρ₂ : Matrix ι₁ ι₂ ℂ → Matrix ι₁ ι₂ ℂ) M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj_shift

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mem_range_reynoldsProj_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mem_range_reynoldsProj_iff

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mem_range_reynoldsProj_iff {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
  [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
  (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
  (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂) (M : Matrix ι₁ ι₂ ℂ) :
  M ∈ (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj c ρ₁ ρ₂).range ↔
    M ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IntertwinerSpace c ρ₁ ρ₂
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mem_range_reynoldsProj_iff

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj_idempotent

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj_idempotent {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
  [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
  (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
  (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj c ρ₁ ρ₂ ∘ₗ
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj c ρ₁ ρ₂ =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj c ρ₁ ρ₂
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj_idempotent

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.trace_idempotent_eq_finrank_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.trace_idempotent_eq_finrank_range

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.trace_idempotent_eq_finrank_range.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = P) :
  (LinearMap.trace ℂ V : (V →ₗ[ℂ] V) → ℂ) P = (↑(Module.finrank ℂ ↥P.range) : ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.trace_idempotent_eq_finrank_range

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.trace_reynoldsProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.trace_reynoldsProj

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.trace_reynoldsProj {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
  [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
  (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
  (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂) :
  (LinearMap.trace ℂ (Matrix ι₁ ι₂ ℂ) : (Matrix ι₁ ι₂ ℂ →ₗ[ℂ] Matrix ι₁ ι₂ ℂ) → ℂ)
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.reynoldsProj c ρ₁ ρ₂) =
    (2 ^ n)⁻¹ *
      ∑ x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n,
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c ρ₁ x *
          star (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c ρ₂ x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.trace_reynoldsProj

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.finrank_intertwiner_eq_char_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.finrank_intertwiner_eq_char_inner

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.finrank_intertwiner_eq_char_inner {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
  [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
  (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
  (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₂) :
  (↑(Module.finrank ℂ ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IntertwinerSpace c ρ₁ ρ₂)) : ℂ) =
    (2 ^ n)⁻¹ *
      ∑ x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n,
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c ρ₁ x *
          star (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c ρ₂ x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.finrank_intertwiner_eq_char_inner

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.irred_card_sq_mul_rad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.irred_card_sq_mul_rad

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.irred_card_sq_mul_rad {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (hIrr : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ) :
  Fintype.card ι ^ 2 * Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) = 2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.irred_card_sq_mul_rad

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_submodule_zmod2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_submodule_zmod2

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_submodule_zmod2 {n : ℕ}
  (S : Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)) [Fintype ↥S] :
  Fintype.card ↥S = 2 ^ Module.finrank (ZMod 2) ↥S
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_submodule_zmod2

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_rad_eq_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_rad_eq_pow

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_rad_eq_pow {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)
  [Fintype ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g)] :
  Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) =
    2 ^ Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.card_rad_eq_pow

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.fin_char_sum_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.fin_char_sum_dichotomy

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.fin_char_sum_dichotomy.{u_1} {G : Type u_1} [AddCommGroup G] [Fintype G]
  [DecidableEq G] (ξ : G → ℂ) (h0 : ξ 0 = 1) (hmul : ∀ (x y : G), ξ (x + y) = ξ x * ξ y) :
  ∑ x : G, ξ x = if ∀ (x : G), ξ x = 1 then (↑(Fintype.card G) : ℂ) else 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.fin_char_sum_dichotomy

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_tensorRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_tensorRep

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_tensorRep {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
  [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
  (ρ₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι₁)
  (ρ₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c h ι₂)
  (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep c ρ₁ ρ₂) x =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h x *
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c ρ₁ x *
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar c ρ₂ x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.projChar_tensorRep

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar : {n : ℕ} →
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n) →
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} →
      {ι : Type} →
        [inst : Fintype ι] →
          [inst_1 : DecidableEq ι] →
            [inst_2 : Nonempty ι] →
              (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι) →
                ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ →
                  (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) →
                    x ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g → ℂ :=
fun {n : ℕ} (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
    {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
    (hIrr : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ)
    (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)
    (hx : x ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) =>
  Classical.choose ⋯
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_unit

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_unit {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (hIrr : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ)
  (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)
  (hx : x ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c ρ hIrr x hx *
      star (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c ρ hIrr x hx) =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_unit

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_spec

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_spec {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (hIrr : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ)
  (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)
  (hx : x ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) :
  ρ.U x = ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c ρ hIrr x hx • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_spec

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_zero

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_zero {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (hIrr : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ)
  (h0 : 0 ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c ρ hIrr 0 h0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_zero

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_mul

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_mul {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ι)
  (hIrr : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c ρ)
  {u v : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n}
  (hu : u ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g)
  (hv : v ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g)
  (huv : u + v ∈ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c ρ hIrr (u + v) huv =
    (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.alpha c g u v)⁻¹ *
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c ρ hIrr u hu *
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c ρ hIrr v hv
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar_mul

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mixed_flux_multiplicity_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mixed_flux_multiplicity_law

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mixed_flux_multiplicity_law {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ιa ιb ιd : Type} [Fintype ιa] [DecidableEq ιa]
  [Nonempty ιa] [Fintype ιb] [DecidableEq ιb] [Nonempty ιb] [Fintype ιd] [DecidableEq ιd] [Nonempty ιd]
  (a : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ιa)
  (b : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c h ιb)
  (d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c (g + h) ιd)
  (ha : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c a)
  (hb : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c b)
  (hd : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c d) (rg rh rk : ℕ)
  (hca : Fintype.card ιa = 2 ^ rg) (hcb : Fintype.card ιb = 2 ^ rh) (hcd : Fintype.card ιd = 2 ^ rk) :
  let S :=
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g ⊓ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c h;
  have x := Fintype.ofFinite ↥S;
  have ℓ := Module.finrank (ZMod 2) ↥S;
  have ξ := fun (x : ↥S) =>
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.gamma c g h
            (↑x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) *
          ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c a ha
            (↑x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) ⋯ *
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c b hb
          (↑x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) ⋯ *
      star
        (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.centralScalar c d hd
          (↑x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) ⋯);
  ((∀ (x : ↥S), ξ x = 1) →
      n ≤ rg + rh + rk + ℓ ∧
        Module.finrank ℂ
            ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IntertwinerSpace c
                (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep c a b) d) =
          2 ^ (rg + rh + rk + ℓ - n)) ∧
    ((¬∀ (x : ↥S), ξ x = 1) →
      Module.finrank ℂ
          ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IntertwinerSpace c
              (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep c a b) d) =
        0)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mixed_flux_multiplicity_law

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mixed_flux_end_dim_and_summands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mixed_flux_end_dim_and_summands

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mixed_flux_end_dim_and_summands {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ιa ιb : Type} [Fintype ιa] [DecidableEq ιa]
  [Nonempty ιa] [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
  (a : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ιa)
  (b : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c h ιb)
  (ha : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c a)
  (hb : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c b) (rg rh rk : ℕ)
  (hca : Fintype.card ιa = 2 ^ rg) (hcb : Fintype.card ιb = 2 ^ rh)
  (hrk : (2 ^ rk) ^ 2 * Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c (g + h)) = 2 ^ n) :
  have S :=
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g ⊓ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c h;
  have x := Fintype.ofFinite ↥S;
  have ℓ := Module.finrank (ZMod 2) ↥S;
  n ≤ 2 * rg + 2 * rh + ℓ ∧
    2 * rk + ℓ ≤ n ∧
      Module.finrank ℂ
            ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.EndSpace c
                (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep c a b)) =
          2 ^ (2 * rg + 2 * rh + ℓ - n) ∧
        have m := 2 ^ (rg + rh + rk + ℓ - n);
        have L := 2 ^ (n - 2 * rk - ℓ);
        n ≤ rg + rh + rk + ℓ →
          L * m * 2 ^ rk = 2 ^ rg * 2 ^ rh ∧
            L * m ^ 2 =
              Module.finrank ℂ
                ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.EndSpace c
                    (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep c a b))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.mixed_flux_end_dim_and_summands

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.same_flux_multiplicity_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.same_flux_multiplicity_one

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.same_flux_multiplicity_one {n : ℕ}
  (c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 n)
  {g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n} {ιa ιb : Type} [Fintype ιa] [DecidableEq ιa]
  [Nonempty ιa] [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
  (a : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ιa)
  (b : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep c g ιb)
  (ha : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c a)
  (hb : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible c b) (rg : ℕ) (hca : Fintype.card ιa = 2 ^ rg)
  (hcb : Fintype.card ιb = 2 ^ rg) :
  have S :=
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g ⊓ ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g;
  have x := Fintype.ofFinite ↥S;
  have ℓ := Module.finrank (ZMod 2) ↥S;
  rg + rg + 0 + ℓ = n ∧
    2 ^ (rg + rg + 0 + ℓ - n) = 1 ∧
      Module.finrank ℂ
          ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.EndSpace c
              (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep c a b)) =
        2 ^ (2 * rg)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.same_flux_multiplicity_one

/--
info: structure ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear (n : ℕ) : Type
number of parameters: 1
fields:
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2
        n →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ZMod 2
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.add_1 : ∀
      (g₁ g₂ x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
      self.T (g₁ + g₂) x y = self.T g₁ x y + self.T g₂ x y
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.add_2 : ∀
      (g x₁ x₂ y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
      self.T g (x₁ + x₂) y = self.T g x₁ y + self.T g x₂ y
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.add_3 : ∀
      (g x y₁ y₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n),
      self.T g x (y₁ + y₂) = self.T g x y₁ + self.T g x y₂
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.alt_12 : ∀
      (g y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), self.T g g y = 0
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.alt_23 : ∀
      (g x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), self.T g x x = 0
constructor:
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.mk {n : ℕ}
    (T :
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
          ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ZMod 2)
    (add_1 :
      ∀ (g₁ g₂ x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), T (g₁ + g₂) x y = T g₁ x y + T g₂ x y)
    (add_2 :
      ∀ (g x₁ x₂ y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), T g (x₁ + x₂) y = T g x₁ y + T g x₂ y)
    (add_3 :
      ∀ (g x y₁ y₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), T g x (y₁ + y₂) = T g x y₁ + T g x y₂)
    (alt_12 : ∀ (g y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), T g g y = 0)
    (alt_23 : ∀ (g x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), T g x x = 0) :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.alt_13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.alt_13

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.alt_13 {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : T.T g x g = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.alt_13

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.skew_23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.skew_23

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.skew_23 {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : T.T g x y = T.T g y x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.skew_23

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.skew_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.skew_12

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.skew_12 {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g h y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : T.T g h y = T.T h g y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.skew_12

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.sliceMap : {n : ℕ} →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →ₗ[ZMod 2]
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n :=
fun {n : ℕ} (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
    (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
  { toFun := fun (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) (j : Fin n) => T.T g x (Pi.single j 1),
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.sliceMap

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radT : {n : ℕ} →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
      Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :=
fun {n : ℕ} (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
    (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
  {
    carrier :=
      {x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n |
        ∀ (y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), T.T g x y = 0},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radT

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.mem_radT_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.mem_radT_iff

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.mem_radT_iff {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  x ∈ T.radT g ↔ ∀ (y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), T.T g x y = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.mem_radT_iff

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.g_mem_radT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.g_mem_radT

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.g_mem_radT {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : g ∈ T.radT g
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.g_mem_radT

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radT_inter_le_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radT_inter_le_add

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radT_inter_le_add {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : T.radT g ⊓ T.radT h ≤ T.radT (g + h)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radT_inter_le_add

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.ker_sliceMap_eq_radT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.ker_sliceMap_eq_radT

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.ker_sliceMap_eq_radT {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : (T.sliceMap g).ker = T.radT g
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.ker_sliceMap_eq_radT

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radOn : {n : ℕ} →
  (B :
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ZMod 2) →
    (∀ (x₁ x₂ y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), B (x₁ + x₂) y = B x₁ y + B x₂ y) →
      Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) →
        Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :=
fun {n : ℕ}
    (B :
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ZMod 2)
    (hadd1 : ∀ (x₁ x₂ y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (V : Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)) =>
  { carrier := {x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n | x ∈ V ∧ ∀ y ∈ V, B x y = 0},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radOn

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_symplectic_rank_of_altBilin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_symplectic_rank_of_altBilin

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_symplectic_rank_of_altBilin {n : ℕ}
  (B :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ZMod 2)
  (hadd1 : ∀ (x₁ x₂ y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), B (x₁ + x₂) y = B x₁ y + B x₂ y)
  (hadd2 : ∀ (x y₁ y₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), B x (y₁ + y₂) = B x y₁ + B x y₂)
  (halt : ∀ (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n), B x x = 0) (d : ℕ)
  (V : Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n)) :
  Module.finrank (ZMod 2) ↥V = d →
    ∃ (r : ℕ),
      Module.finrank (ZMod 2) ↥V =
        2 * r + Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.radOn B hadd1 V)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_symplectic_rank_of_altBilin

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.sliceMap_rank_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.sliceMap_rank_even

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.sliceMap_rank_even {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  ∃ (r : ℕ), Module.finrank (ZMod 2) ↥(T.sliceMap g).range = 2 * r ∧ 2 * r + Module.finrank (ZMod 2) ↥(T.radT g) = n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.sliceMap_rank_even

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf : {n : ℕ} →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n → ℕ :=
fun {n : ℕ} (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
    (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) =>
  Classical.choose ⋯
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf_spec

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf_spec {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  Module.finrank (ZMod 2) ↥(T.sliceMap g).range = 2 * T.rankHalf g ∧
    2 * T.rankHalf g + Module.finrank (ZMod 2) ↥(T.radT g) = n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf_spec

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf_zero

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf_zero {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n) : T.rankHalf 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.rankHalf_zero

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.eq_of_radT_eq_codim_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.eq_of_radT_eq_codim_two

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.eq_of_radT_eq_codim_two {n : ℕ}
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) (hgh : T.radT g = T.radT h) (hrg : T.rankHalf g = 1)
  (hrh : T.rankHalf h = 1) (x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) : T.T g x y = T.T h x y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.eq_of_radT_eq_codim_two

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.multExp_le_zero_of_n_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.multExp_le_zero_of_n_le_four

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.multExp_le_zero_of_n_le_four {n : ℕ} (hn : n ≤ 4)
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear n)
  (g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 n) :
  T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) + Module.finrank (ZMod 2) ↥(T.radT g ⊓ T.radT h) ≤ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.multExp_le_zero_of_n_le_four

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear
    5 →
  Fin 5 → Fin 5 → ZMod 2 :=
fun (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 5) (a b : Fin 5) =>
  if a = b then 0
  else
    ∑ i : Fin 5,
      ∑ j : Fin 5,
        ∑ k : Fin 5,
          if i < j ∧ j < k ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ k ≠ a ∧ k ≠ b then
            T.T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
          else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff_self

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff_self
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 5) (a : Fin 5) : T.hodgeCoeff a a = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff_self

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff_symm

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff_symm
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 5) (a b : Fin 5) :
  T.hodgeCoeff a b = T.hodgeCoeff b a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.hodgeCoeff_symm

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_ker_hodge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_ker_hodge

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_ker_hodge
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 5) :
  ∃ (v₀ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 5),
    v₀ ≠ 0 ∧ ∀ (a : Fin 5), ∑ b : Fin 5, T.hodgeCoeff a b * v₀ b = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_ker_hodge

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_vanishing_hyperplane_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_vanishing_hyperplane_five

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_vanishing_hyperplane_five
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 5) :
  ∃ (v₀ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 5),
    v₀ ≠ 0 ∧
      ∀ (x y z : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 5),
        ∑ i : Fin 5, v₀ i * x i = 0 → ∑ i : Fin 5, v₀ i * y i = 0 → ∑ i : Fin 5, v₀ i * z i = 0 → T.T x y z = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.exists_vanishing_hyperplane_five

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.multExp_le_zero_of_n_eq_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.multExp_le_zero_of_n_eq_five

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.multExp_le_zero_of_n_eq_five
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 5)
  (g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 5) :
  T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) + Module.finrank (ZMod 2) ↥(T.radT g ⊓ T.radT h) ≤ 5
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear.multExp_le_zero_of_n_eq_five

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form : List (Fin 6 × Fin 6 × Fin 6) →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 → ZMod 2 :=
fun (triples : List (Fin 6 × Fin 6 × Fin 6)) (a b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) =>
  (List.map (fun (t : Fin 6 × Fin 6 × Fin 6) => a t.1 * b t.2.1 * d t.2.2) triples).sum
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_cocycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_cocycle

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_cocycle (triples : List (Fin 6 × Fin 6 × Fin 6))
  (a b d e : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples b d e +
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a (b + d) e +
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a b d =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples (a + b) d e +
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a b (d + e)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_cocycle

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1 : ZMod 2 → ℂ :=
fun (b : ZMod 2) => if b = 1 then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1_add

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1_add (x y : ZMod 2) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1 (x + y) =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1 x * ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1 y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1_add

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle : List (Fin 6 × Fin 6 × Fin 6) →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3 6 :=
fun (triples : List (Fin 6 × Fin 6 × Fin 6)) =>
  {
    ω := fun (a b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) =>
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.pm1
        (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a b d),
    unit_mod := ⋯, cocycle := ⋯, norm_left := ⋯, norm_mid := ⋯, norm_right := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm : List (Fin 6 × Fin 6 × Fin 6) →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 →
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 → ZMod 2 :=
fun (triples : List (Fin 6 × Fin 6 × Fin 6)) (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) =>
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples g x y +
            ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples x y g +
          ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples x g y +
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples g y x +
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples y x g +
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples y g x
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_n6Cocycle_eq_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_n6Cocycle_eq_one_iff

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_n6Cocycle_eq_one_iff (triples : List (Fin 6 × Fin 6 × Fin 6))
  (g x y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle triples) g
        x y =
      1 ↔
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm triples g x y = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.B_n6Cocycle_eq_one_iff

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_right

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_right (triples : List (Fin 6 × Fin 6 × Fin 6))
  (a b d₁ d₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a b (d₁ + d₂) =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a b d₁ +
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a b d₂
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_right

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_mid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_mid

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_mid (triples : List (Fin 6 × Fin 6 × Fin 6))
  (a b₁ b₂ d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a (b₁ + b₂) d =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a b₁ d +
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a b₂ d
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_mid

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_left

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_left (triples : List (Fin 6 × Fin 6 × Fin 6))
  (a₁ a₂ b d : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples (a₁ + a₂) b d =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a₁ b d +
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form triples a₂ b d
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Form_add_left

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_add_right

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_add_right (triples : List (Fin 6 × Fin 6 × Fin 6))
  (g x y₁ y₂ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm triples g x (y₁ + y₂) =
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm triples g x y₁ +
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm triples g x y₂
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_add_right

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_zero_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_zero_right

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_zero_right (triples : List (Fin 6 × Fin 6 × Fin 6))
  (g x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) :
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm triples g x 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_zero_right

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_eq_zero_forall_iff_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_eq_zero_forall_iff_basis

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_eq_zero_forall_iff_basis (triples : List (Fin 6 × Fin 6 × Fin 6))
  (g z : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) :
  (∀ (y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6),
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm triples g z y = 0) ↔
    ∀ (i : Fin 6), ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm triples g z (Pi.single i 1) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6BForm_eq_zero_forall_iff_basis

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2 : List (Fin 6 × Fin 6 × Fin 6) :=
[(0, 2, 3), (0, 4, 5), (1, 2, 4)]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2

/--
info: def ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4 : List (Fin 6 × Fin 6 × Fin 6) :=
[(0, 2, 3), (0, 4, 5), (1, 2, 4), (1, 3, 5), (1, 4, 5)]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_n6_m2_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_n6_m2_common

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_n6_m2_common :
  have c :=
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2;
  have g := Pi.single 0 1;
  have h := Pi.single 1 1;
  Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) = 4 ∧
    Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c h) = 16 ∧
      Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c (g + h)) = 4 ∧
        Fintype.card
            ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g ⊓
                ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c h) =
          4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_n6_m2_common

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_n6_m4_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_n6_m4_common

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_n6_m4_common :
  have c :=
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4;
  have g := Pi.single 0 1;
  have h := Pi.single 1 1;
  Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g) = 4 ∧
    Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c h) = 4 ∧
      Fintype.card ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c (g + h)) = 4 ∧
        Fintype.card
            ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c g ⊓
                ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad c h) =
          4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.rad_n6_m4_common

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_witness_m2_end_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_witness_m2_end_dim

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_witness_m2_end_dim {ιa ιb : Type} [Fintype ιa] [DecidableEq ιa]
  [Nonempty ιa] [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
  (a :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2)
      (Pi.single 0 1) ιa)
  (b :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2)
      (Pi.single 1 1) ιb)
  (ha :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2)
      a)
  (hb :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2)
      b) :
  Fintype.card ιa = 4 ∧
    Fintype.card ιb = 2 ∧
      Module.finrank ℂ
          ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.EndSpace
              (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
                ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2)
              (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep
                (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
                  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m2)
                a b)) =
        4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_witness_m2_end_dim

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_witness_m4_end_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_witness_m4_end_dim

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_witness_m4_end_dim {ιa ιb : Type} [Fintype ιa] [DecidableEq ιa]
  [Nonempty ιa] [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
  (a :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4)
      (Pi.single 0 1) ιa)
  (b :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4)
      (Pi.single 1 1) ιb)
  (ha :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4)
      a)
  (hb :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible
      (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4)
      b) :
  Fintype.card ιa = 4 ∧
    Fintype.card ιb = 4 ∧
      Module.finrank ℂ
          ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.EndSpace
              (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
                ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4)
              (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep
                (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6Cocycle
                  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_triples_m4)
                a b)) =
        16
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.n6_witness_m4_end_dim

/--
info: 'ObeliskV6.Analysis.Games.MixedFluxMultiplicity.conditional_stability_fifteen_primitives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.MixedFluxMultiplicity.conditional_stability_fifteen_primitives

/--
info: ObeliskV6.Analysis.Games.MixedFluxMultiplicity.conditional_stability_fifteen_primitives (ε : ℝ) (hε : 0 ≤ ε)
  (hlt : ε < 1 / 135) : 8 / 9 < 1 - 15 * ε
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.MixedFluxMultiplicity.conditional_stability_fifteen_primitives
