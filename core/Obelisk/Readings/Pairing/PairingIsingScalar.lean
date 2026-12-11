import Std
import Lean

/-!
# Exact coefficients for the Ising pairing construction

Lean core only. Scalar is the two-dimensional rational algebra with
delta * delta = 2. The distinguished inverse of delta is constructed
explicitly as delta / 2; no irrational rational parameter is assumed.

This file supplies exact algebraic coefficients. An interpretation in an ordered
field must choose the positive square root to read Gram factorizations as
positivity statements.

Checked with Lean 4.36 in the standalone core package.
No guard or WALL entry is supplied by this module.
-/
namespace Obelisk.Readings.Pairing.PairingIsing

/-- The exact coefficient rat + root * delta, with delta² = 2. -/
@[ext] structure Scalar where
  rat : Rat
  root : Rat
  deriving DecidableEq, Repr

namespace Scalar

instance : Add Scalar := ⟨fun a b => ⟨a.rat + b.rat, a.root + b.root⟩⟩
instance : Mul Scalar :=
  ⟨fun a b => ⟨a.rat * b.rat + 2 * a.root * b.root,
    a.rat * b.root + a.root * b.rat⟩⟩
instance : Neg Scalar := ⟨fun a => ⟨-a.rat, -a.root⟩⟩
instance : Sub Scalar := ⟨fun a b => ⟨a.rat - b.rat, a.root - b.root⟩⟩
instance : NatCast Scalar := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast Scalar := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat Scalar n := ⟨⟨n, 0⟩⟩
instance : SMul Nat Scalar := ⟨fun n a => ⟨n * a.rat, n * a.root⟩⟩
instance : SMul Int Scalar := ⟨fun n a => ⟨n * a.rat, n * a.root⟩⟩

def npowRec : Nat → Scalar → Scalar
  | 0, _ => ⟨1, 0⟩
  | n + 1, a => npowRec n a * a

instance : HPow Scalar Nat Scalar := ⟨fun a n => npowRec n a⟩

@[simp] theorem add_rat (a b : Scalar) : (a + b).rat = a.rat + b.rat := rfl
@[simp] theorem add_root (a b : Scalar) : (a + b).root = a.root + b.root := rfl
@[simp] theorem mul_rat (a b : Scalar) :
    (a * b).rat = a.rat * b.rat + 2 * a.root * b.root := rfl
@[simp] theorem mul_root (a b : Scalar) :
    (a * b).root = a.rat * b.root + a.root * b.rat := rfl
@[simp] theorem neg_rat (a : Scalar) : (-a).rat = -a.rat := rfl
@[simp] theorem neg_root (a : Scalar) : (-a).root = -a.root := rfl
@[simp] theorem sub_rat (a b : Scalar) : (a - b).rat = a.rat - b.rat := rfl
@[simp] theorem sub_root (a b : Scalar) : (a - b).root = a.root - b.root := rfl
@[simp] theorem ofNat_rat (n : Nat) : (OfNat.ofNat n : Scalar).rat = n := rfl
@[simp] theorem ofNat_root (n : Nat) : (OfNat.ofNat n : Scalar).root = 0 := rfl
@[simp] theorem zero_rat : (0 : Scalar).rat = 0 := rfl
@[simp] theorem zero_root : (0 : Scalar).root = 0 := rfl
@[simp] theorem one_rat : (1 : Scalar).rat = 1 := rfl
@[simp] theorem one_root : (1 : Scalar).root = 0 := rfl
@[simp] theorem two_rat : (2 : Scalar).rat = 2 := rfl
@[simp] theorem two_root : (2 : Scalar).root = 0 := rfl
@[simp] theorem natCast_rat (n : Nat) : (n : Scalar).rat = n := rfl
@[simp] theorem natCast_root (n : Nat) : (n : Scalar).root = 0 := rfl
@[simp] theorem intCast_rat (n : Int) : (n : Scalar).rat = n := rfl
@[simp] theorem intCast_root (n : Int) : (n : Scalar).root = 0 := rfl

/-- The same core ring interface used by the repository's Gaussian rationals. -/
instance instCommRing : Lean.Grind.CommRing Scalar where
  add_zero a := by ext <;> simp <;> grind
  add_comm a b := by ext <;> simp <;> grind
  add_assoc a b c := by ext <;> simp <;> grind
  mul_assoc a b c := by ext <;> simp <;> grind
  mul_one a := by ext <;> simp <;> grind
  one_mul a := by ext <;> simp <;> grind
  left_distrib a b c := by ext <;> simp <;> grind
  right_distrib a b c := by ext <;> simp <;> grind
  zero_mul a := by ext <;> simp <;> grind
  mul_zero a := by ext <;> simp <;> grind
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := by ext <;> simp <;> grind
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul n a := by
    ext <;> simp [HSMul.hSMul, SMul.smul] <;> grind
  neg_add_cancel a := by ext <;> simp <;> grind
  sub_eq_add_neg a b := by ext <;> simp <;> grind
  neg_zsmul i a := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> grind
  zsmul_natCast_eq_nsmul n a := by
    ext <;> simp [HSMul.hSMul, SMul.smul] <;> norm_cast
  intCast_ofNat n := by ext <;> simp <;> rfl
  intCast_neg i := by ext <;> simp <;> grind
  mul_comm a b := by ext <;> simp <;> grind

def ofRat (q : Rat) : Scalar := ⟨q, 0⟩
def delta : Scalar := ⟨0, 1⟩
def invDelta : Scalar := ⟨0, (1 : Rat) / 2⟩

@[simp] theorem ofRat_add (a b : Rat) :
    ofRat (a + b) = ofRat a + ofRat b := by
  ext <;> simp [ofRat] <;> grind

@[simp] theorem ofRat_neg (a : Rat) :
    ofRat (-a) = -(ofRat a) := rfl

@[simp] theorem ofRat_sub (a b : Rat) :
    ofRat (a - b) = ofRat a - ofRat b := by
  ext <;> simp [ofRat] <;> grind

@[simp] theorem ofRat_mul (a b : Rat) :
    ofRat (a * b) = ofRat a * ofRat b := by
  ext <;> simp [ofRat] <;> grind

@[simp] theorem ofRat_zero : ofRat 0 = 0 := rfl
@[simp] theorem ofRat_one : ofRat 1 = 1 := rfl
@[simp] theorem ofRat_two : ofRat 2 = 2 := rfl

theorem ofRat_injective : Function.Injective ofRat := by
  intro a b h
  exact congrArg Scalar.rat h

theorem delta_sq : delta * delta = 2 := by
  ext <;> simp [delta] <;> grind

theorem delta_inv : delta * invDelta = 1 := by
  ext <;> simp [delta, invDelta] <;> grind

theorem inv_delta : invDelta * delta = 1 := by
  have := delta_inv
  grind

theorem delta_ne_zero : delta ≠ 0 := by
  intro h
  have := congrArg Scalar.root h
  simp [delta] at this

theorem invDelta_ne_zero : invDelta ≠ 0 := by
  intro h
  have := delta_inv
  rw [h] at this
  have h01 : (0 : Scalar) = 1 := by grind
  have := congrArg Scalar.rat h01
  simp at this

theorem twice_invDelta : 2 * invDelta = delta := by
  ext <;> simp [delta, invDelta] <;> grind

theorem invDelta_square : 2 * invDelta * invDelta = 1 := by
  have := twice_invDelta
  have := delta_inv
  grind

theorem invDelta_cube : 2 * invDelta * invDelta * invDelta = invDelta := by
  have := invDelta_square
  grind

@[simp] theorem pow_zero (a : Scalar) : a ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ (a : Scalar) (n : Nat) :
    a ^ (n + 1) = a ^ n * a := rfl

theorem pow_add (a : Scalar) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    rw [Nat.add_succ, pow_succ, ih, pow_succ]
    grind

theorem delta_pow_add_two (n : Nat) :
    delta ^ (n + 2) = 2 * delta ^ n := by
  rw [pow_succ, pow_succ]
  have := delta_sq
  grind

theorem delta_pow_inverse (n : Nat) :
    delta ^ n * invDelta ^ n = 1 := by
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have := delta_inv
    grind

/-- The positive-real interpretation uses this level-dependent metric weight. -/
def metricWeight (m : Nat) : Scalar := invDelta ^ m

theorem metric_step (m : Nat) :
    metricWeight (m + 1) * delta = metricWeight m := by
  simp only [metricWeight, pow_succ]
  have := inv_delta
  grind

/-- A finite Gram factorization can be kept in exact coefficients in the core. -/
def sum : List Scalar → Scalar
  | [] => 0
  | a :: as => a + sum as

theorem sum_add_map {α : Type} (xs : List α) (f g : α → Scalar) :
    sum (xs.map (fun x => f x + g x)) =
      sum (xs.map f) + sum (xs.map g) := by
  induction xs with
  | nil => simp [sum] <;> grind
  | cons a xs ih => simp only [List.map, sum, ih]; grind

theorem sum_mul_map {α : Type} (xs : List α) (c : Scalar) (f : α → Scalar) :
    sum (xs.map (fun x => c * f x)) = c * sum (xs.map f) := by
  induction xs with
  | nil => simp [sum] <;> grind
  | cons a xs ih => simp only [List.map, sum, ih]; grind

end Scalar
end Obelisk.Readings.Pairing.PairingIsing
