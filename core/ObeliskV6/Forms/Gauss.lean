/-!
# Forms — the Gaussian rationals, as a field for `grind`

Lean core only. `GQ` is `ℚ(i)`: pairs `(re, im)` of rationals with `i² = −1`. This module makes it a
commutative ring and a field in the sense of `Lean.Grind`, so that `grind` normalises polynomial and
rational identities over it, and adds conjugation and the norm `|a|² = re² + im²`.

* `GQ.ext_iff`, `mul_def`: equality and product by components.
* `instCommRing`, `instField`, `instCharZero`: the ring, field and characteristic-zero instances.
* `conj`, `conj_mul`, `conj_add`, `conj_conj`, `mul_conj`: conjugation is a ring automorphism of
  order 2, and `a · ā = |a|²` (a rational, `normSq`).
* `normSq_eq_zero`: `|a|² = 0` only for `a = 0`.
* `I_sq`: `i² = −1`.
-/
namespace ObeliskV6.Forms.Gauss

/-- `re + im · i`. -/
@[ext] structure GQ where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace GQ

instance : Add GQ := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Mul GQ := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Neg GQ := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GQ := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : NatCast GQ := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GQ := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat GQ n := ⟨⟨n, 0⟩⟩
instance : SMul Nat GQ := ⟨fun n a => ⟨n * a.re, n * a.im⟩⟩
instance : SMul Int GQ := ⟨fun n a => ⟨n * a.re, n * a.im⟩⟩

def npowRec : Nat → GQ → GQ
  | 0, _ => ⟨1, 0⟩
  | n + 1, a => npowRec n a * a

instance : HPow GQ Nat GQ := ⟨fun a n => npowRec n a⟩

def normSq (a : GQ) : Rat := a.re * a.re + a.im * a.im

instance : Inv GQ := ⟨fun a => ⟨a.re / normSq a, -a.im / normSq a⟩⟩
instance : Div GQ := ⟨fun a b => a * b⁻¹⟩

def zpowRec : Int → GQ → GQ
  | .ofNat n, a => a ^ n
  | .negSucc n, a => (a ^ (n + 1))⁻¹

instance : HPow GQ Int GQ := ⟨fun a n => zpowRec n a⟩

@[simp] theorem add_re (a b : GQ) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GQ) : (a + b).im = a.im + b.im := rfl
@[simp] theorem mul_re (a b : GQ) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GQ) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem neg_re (a : GQ) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GQ) : (-a).im = -a.im := rfl
@[simp] theorem sub_re (a b : GQ) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GQ) : (a - b).im = a.im - b.im := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : GQ).re = n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : GQ).im = 0 := rfl
@[simp] theorem zero_re : (0 : GQ).re = 0 := rfl
@[simp] theorem zero_im : (0 : GQ).im = 0 := rfl
@[simp] theorem one_re : (1 : GQ).re = 1 := rfl
@[simp] theorem one_im : (1 : GQ).im = 0 := rfl
@[simp] theorem two_re : (2 : GQ).re = 2 := rfl
@[simp] theorem two_im : (2 : GQ).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : (n : GQ).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : (n : GQ).im = 0 := rfl
@[simp] theorem intCast_re (n : Int) : (n : GQ).re = n := rfl
@[simp] theorem intCast_im (n : Int) : (n : GQ).im = 0 := rfl
@[simp] theorem inv_re (a : GQ) : (a⁻¹).re = a.re / normSq a := rfl
@[simp] theorem inv_im (a : GQ) : (a⁻¹).im = -a.im / normSq a := rfl

theorem sq_nn' (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem normSq_eq_zero (a : GQ) (h : normSq a = 0) : a = 0 := by
  simp only [normSq] at h
  have h1 : a.re = 0 := by
    have := sq_nn' a.re; have := sq_nn' a.im
    have : a.re * a.re = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
  have h2 : a.im = 0 := by
    have := sq_nn' a.re; have := sq_nn' a.im
    have : a.im * a.im = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
  ext <;> simp [h1, h2]

instance instCommRing : Lean.Grind.CommRing GQ where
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
  nsmul_eq_natCast_mul n a := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> grind
  neg_add_cancel a := by ext <;> simp <;> grind
  sub_eq_add_neg a b := by ext <;> simp <;> grind
  neg_zsmul i a := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> grind
  zsmul_natCast_eq_nsmul n a := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> norm_cast
  intCast_ofNat n := by ext <;> simp <;> rfl
  intCast_neg i := by ext <;> simp <;> grind
  mul_comm a b := by ext <;> simp <;> grind

theorem normSq_ne (a : GQ) (h : a ≠ 0) : normSq a ≠ 0 := fun e => h (normSq_eq_zero a e)

instance instField : Lean.Grind.Field GQ where
  div_eq_mul_inv a b := rfl
  zero_ne_one := by intro h; have := congrArg GQ.re h; simp at this
  inv_zero := by ext <;> simp [normSq] <;> grind
  mul_inv_cancel {a} h := by
    have hn := normSq_ne a h
    ext <;> simp [normSq] at hn ⊢ <;> grind
  zpow_zero a := rfl
  zpow_succ a n := rfl
  zpow_neg a n := by
    rcases n with n | n
    · rcases n with _ | n
      · show (zpowRec 0 a) = (zpowRec 0 a)⁻¹
        ext <;> simp [zpowRec, HPow.hPow, npowRec, normSq] <;> grind
      · rfl
    · show (a ^ (n + 1)) = ((a ^ (n + 1))⁻¹)⁻¹
      have : ∀ b : GQ, (b⁻¹)⁻¹ = b := by
        intro b
        by_cases hb : b = 0
        · subst hb; ext <;> simp [normSq] <;> grind
        · have hn := normSq_ne b hb
          ext <;> simp [normSq] at hn ⊢ <;> grind
      rw [this]

instance instCharZero : Lean.Grind.IsCharP GQ 0 := Lean.Grind.IsCharP.mk' _ _ (by
  intro a
  simp only [Nat.mod_zero]
  constructor
  · intro h; have := congrArg GQ.re h; simpa using this
  · rintro rfl; rfl)

/-- `i`. -/
def I : GQ := ⟨0, 1⟩

theorem I_sq : I * I = -1 := by ext <;> simp [I] <;> grind

/-- Complex conjugation. -/
def conj (a : GQ) : GQ := ⟨a.re, -a.im⟩

@[simp] theorem conj_re (a : GQ) : (conj a).re = a.re := rfl
@[simp] theorem conj_im (a : GQ) : (conj a).im = -a.im := rfl

theorem conj_mul (a b : GQ) : conj (a * b) = conj a * conj b := by ext <;> simp <;> grind
theorem conj_add (a b : GQ) : conj (a + b) = conj a + conj b := by ext <;> simp <;> grind
theorem conj_conj (a : GQ) : conj (conj a) = a := by ext <;> simp <;> grind
theorem conj_I : conj I = -I := by ext <;> simp [I]

/-- `a ā = |a|²`. -/
theorem mul_conj (a : GQ) : a * conj a = ⟨normSq a, 0⟩ := by ext <;> simp [normSq] <;> grind

/-- A rational number. -/
def ofRat (q : Rat) : GQ := ⟨q, 0⟩

theorem mul_eq_zero {a b : GQ} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have := Lean.Grind.Field.mul_inv_cancel ha
    have : b = a⁻¹ * (a * b) := by grind
    rw [this, h]; grind

end GQ

end ObeliskV6.Forms.Gauss
