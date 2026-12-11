import Obelisk.Readings.Pairing.PairingIsingScalar

/-!
# Reading: exact cyclotomic coefficients for the Ising Kauffman bracket

Lean core only. **This file adds one thing the invariants do not give:** the eight-dimensional
rational cyclotomic bracket algebra adjoining `i` (`i² = −1`) and `a` (`a² = ζ₈³`, `a⁸ = −1`,
`−a² − a⁻² = δ`) over `Scalar = ℚ[δ]`.
The first quadratic extension is `Q(delta)[i]`, with `delta² = 2` and `i² = -1`.
It contains zeta8=(1+i)/delta and zeta8+zeta8⁻¹=delta. The normalized
Kauffman bracket unit requires a further square root: a²=zeta8³, so a⁸=-1.
The resulting eight-dimensional rational algebra supplies the exact
coefficients a and aInv with a*aInv=1 and -a²-aInv²=delta.

The construction gives explicit commutative rings and injective coefficient
inclusions. No general division operation or field-classification theorem is
assumed. Every distinguished inverse used by the braid action is proved here.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Cyclotomic

/-- The coefficient pair re + im*u, with u²=d. -/
@[ext] structure Quadratic (R : Type) (d : R) where
  re : R
  im : R
  deriving DecidableEq, Repr

namespace Quadratic

variable {R : Type} [Lean.Grind.CommRing R] {d : R}

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

instance : Add (Quadratic R d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul (Quadratic R d) :=
  ⟨fun x y => ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Neg (Quadratic R d) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (Quadratic R d) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : NatCast (Quadratic R d) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Quadratic R d) := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat (Quadratic R d) n := ⟨⟨OfNat.ofNat n, 0⟩⟩
instance : SMul Nat (Quadratic R d) := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
instance : SMul Int (Quadratic R d) := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩

def npowRec : Nat → Quadratic R d → Quadratic R d
  | 0, _ => 1
  | n + 1, x => npowRec n x * x

instance : HPow (Quadratic R d) Nat (Quadratic R d) := ⟨fun x n => npowRec n x⟩

@[simp] theorem add_re (x y : Quadratic R d) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : Quadratic R d) : (x + y).im = x.im + y.im := rfl
@[simp] theorem mul_re (x y : Quadratic R d) :
    (x * y).re = x.re * y.re + d * x.im * y.im := rfl
@[simp] theorem mul_im (x y : Quadratic R d) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem neg_re (x : Quadratic R d) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : Quadratic R d) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : Quadratic R d) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : Quadratic R d) : (x - y).im = x.im - y.im := rfl
@[simp] theorem ofNat_re (n : Nat) :
    (OfNat.ofNat n : Quadratic R d).re = OfNat.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : Quadratic R d).im = 0 := rfl
@[simp] theorem zero_re : (0 : Quadratic R d).re = 0 := rfl
@[simp] theorem zero_im : (0 : Quadratic R d).im = 0 := rfl
@[simp] theorem one_re : (1 : Quadratic R d).re = 1 := rfl
@[simp] theorem one_im : (1 : Quadratic R d).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : (n : Quadratic R d).re = (n : R) := rfl
@[simp] theorem natCast_im (n : Nat) : (n : Quadratic R d).im = 0 := rfl
@[simp] theorem intCast_re (n : Int) : (n : Quadratic R d).re = (n : R) := rfl
@[simp] theorem intCast_im (n : Int) : (n : Quadratic R d).im = 0 := rfl

instance instCommRing : Lean.Grind.CommRing (Quadratic R d) where
  add_zero x := by apply Quadratic.ext <;> simp <;> grind
  add_comm x y := by apply Quadratic.ext <;> simp <;> grind
  add_assoc x y z := by apply Quadratic.ext <;> simp <;> grind
  mul_assoc x y z := by apply Quadratic.ext <;> simp <;> grind
  mul_one x := by apply Quadratic.ext <;> simp <;> grind
  one_mul x := by apply Quadratic.ext <;> simp <;> grind
  left_distrib x y z := by apply Quadratic.ext <;> simp <;> grind
  right_distrib x y z := by apply Quadratic.ext <;> simp <;> grind
  zero_mul x := by apply Quadratic.ext <;> simp <;> grind
  mul_zero x := by apply Quadratic.ext <;> simp <;> grind
  pow_zero x := rfl
  pow_succ x n := rfl
  ofNat_succ n := by
    apply Quadratic.ext <;> simp
    exact Lean.Grind.Semiring.ofNat_succ n
    grind
  ofNat_eq_natCast n := by
    apply Quadratic.ext <;> simp
    exact Lean.Grind.Semiring.ofNat_eq_natCast n
  nsmul_eq_natCast_mul n x := by
    apply Quadratic.ext <;> simp [HSMul.hSMul, SMul.smul] <;> grind
  neg_add_cancel x := by apply Quadratic.ext <;> simp <;> grind
  sub_eq_add_neg x y := by apply Quadratic.ext <;> simp <;> grind
  neg_zsmul n x := by
    apply Quadratic.ext <;> simp [HSMul.hSMul, SMul.smul, Lean.Grind.Ring.intCast_neg] <;> grind
  zsmul_natCast_eq_nsmul n x := by
    apply Quadratic.ext <;>
      simp [HSMul.hSMul, SMul.smul, Lean.Grind.Ring.intCast_natCast]
  intCast_ofNat n := by
    apply Quadratic.ext <;> simp [Lean.Grind.Ring.intCast_ofNat]
  intCast_neg n := by
    apply Quadratic.ext <;> simp [Lean.Grind.Ring.intCast_neg] <;> grind
  mul_comm x y := by apply Quadratic.ext <;> simp <;> grind

def embed (x : R) : Quadratic R d := ⟨x, 0⟩

@[simp] theorem embed_re (x : R) : (embed (d := d) x).re = x := rfl
@[simp] theorem embed_im (x : R) : (embed (d := d) x).im = 0 := rfl
@[simp] theorem embed_zero : embed (d := d) (0 : R) = 0 := rfl
@[simp] theorem embed_one : embed (d := d) (1 : R) = 1 := rfl
@[simp] theorem embed_add (x y : R) : embed (d := d) (x + y) = embed x + embed y := by
  apply Quadratic.ext <;> simp [embed] <;> grind
@[simp] theorem embed_mul (x y : R) : embed (d := d) (x * y) = embed x * embed y := by
  apply Quadratic.ext <;> simp [embed] <;> grind
@[simp] theorem embed_neg (x : R) : embed (d := d) (-x) = -embed x := by
  apply Quadratic.ext <;> simp [embed] <;> grind
@[simp] theorem embed_sub (x y : R) : embed (d := d) (x - y) = embed x - embed y := by
  apply Quadratic.ext <;> simp [embed] <;> grind

theorem embed_injective : Function.Injective (embed (R := R) (d := d)) := by
  intro x y h
  exact congrArg Quadratic.re h

@[simp] theorem pow_zero (x : Quadratic R d) : x ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ (x : Quadratic R d) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

end Quadratic

/-- Four rational coefficients, realized as Q(delta)[i]. -/
abbrev Complex := Quadratic Scalar (-1)

def imagUnit : Complex := ⟨0, 1⟩
def zeta8 : Complex := ⟨Scalar.invDelta, Scalar.invDelta⟩
def zeta8Inv : Complex := ⟨Scalar.invDelta, -Scalar.invDelta⟩

theorem imagUnit_sq : imagUnit * imagUnit = -1 := by decide +kernel
theorem zeta8_sq : zeta8 * zeta8 = imagUnit := by decide +kernel
theorem zeta8_fourth : zeta8 ^ (4 : Nat) = -1 := by decide +kernel
theorem zeta8_mul_inv : zeta8 * zeta8Inv = 1 := by decide +kernel
theorem zeta8_inv_mul : zeta8Inv * zeta8 = 1 := by decide +kernel
theorem zeta8_trace : zeta8 + zeta8Inv = Quadratic.embed Scalar.delta := by decide +kernel

def bracketSquare : Complex := ⟨-Scalar.invDelta, Scalar.invDelta⟩
def bracketSquareInv : Complex := ⟨-Scalar.invDelta, -Scalar.invDelta⟩

theorem bracketSquare_eq : bracketSquare = zeta8 ^ (3 : Nat) := by decide +kernel
theorem bracketSquare_inverse : bracketSquare * bracketSquareInv = 1 := by decide +kernel
theorem bracketSquare_sum :
    bracketSquare + bracketSquareInv = -Quadratic.embed Scalar.delta := by decide +kernel

/-- Eight rational coefficients, adjoining a square root of zeta8³. -/
abbrev Coeff := Quadratic Complex bracketSquare

def ofComplex (z : Complex) : Coeff := Quadratic.embed z
def ofScalar (x : Scalar) : Coeff := ofComplex (Quadratic.embed x)

@[simp] theorem ofScalar_zero : ofScalar 0 = 0 := rfl
@[simp] theorem ofScalar_one : ofScalar 1 = 1 := rfl
@[simp] theorem ofScalar_add (x y : Scalar) : ofScalar (x + y) = ofScalar x + ofScalar y := by
  simp [ofScalar, ofComplex]
@[simp] theorem ofScalar_mul (x y : Scalar) : ofScalar (x * y) = ofScalar x * ofScalar y := by
  simp [ofScalar, ofComplex]
@[simp] theorem ofScalar_neg (x : Scalar) : ofScalar (-x) = -ofScalar x := by
  simp [ofScalar, ofComplex]
@[simp] theorem ofScalar_sub (x y : Scalar) : ofScalar (x - y) = ofScalar x - ofScalar y := by
  simp [ofScalar, ofComplex]

theorem ofComplex_injective : Function.Injective ofComplex := Quadratic.embed_injective
theorem ofScalar_injective : Function.Injective ofScalar := by
  intro x y h
  exact Quadratic.embed_injective (ofComplex_injective h)

def a : Coeff := ⟨0, 1⟩
def aInv : Coeff := ⟨0, bracketSquareInv⟩

theorem a_sq : a * a = ofComplex bracketSquare := by decide +kernel
theorem aInv_sq : aInv * aInv = ofComplex bracketSquareInv := by decide +kernel
theorem a_mul_aInv : a * aInv = 1 := by decide +kernel
theorem aInv_mul_a : aInv * a = 1 := by decide +kernel
theorem a_eighth : a ^ (8 : Nat) = -1 := by decide +kernel
theorem a_sixteenth : a ^ (16 : Nat) = 1 := by decide +kernel

/-- The exact coefficient identity that makes Reidemeister II and III hold. -/
theorem bracket_relation : a * a + aInv * aInv + ofScalar Scalar.delta = 0 := by
  decide +kernel

theorem bracket_delta : -(a * a) - aInv * aInv = ofScalar Scalar.delta := by
  have h := bracket_relation
  grind

theorem delta_sq : ofScalar Scalar.delta * ofScalar Scalar.delta = 2 := by decide +kernel

end Obelisk.Readings.Pairing.PairingIsing.Cyclotomic
