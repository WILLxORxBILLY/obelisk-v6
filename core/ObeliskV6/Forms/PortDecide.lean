import ObeliskV6.Forms.SquareClass

/-!
# Forms — deciding ports: a certified algorithm

Lean core only. Over `ℚ`, whether an operation has a port is decidable, by an algorithm the kernel
proves correct.

* `isSqNat n`: `⌊√n⌋² = n` (core `Nat.sqrt`); `isSqNat_iff`: true exactly when `n` is a perfect
  square.
* `sq_num_den`: the reduced form of `s²` is `num(s)² / den(s)²` (numerator and denominator stay
  coprime).
* `isSqRat q`: the numerator is `≥ 0` and both reduced numerator and denominator are perfect squares.
  **`isSqRat_iff`: `isSqRat q = true` exactly when `q` is the square of a rational.**
* **`hasPort A`**: `isSqRat (A²)`. **`hasPort_iff`: `hasPort A = true` exactly when `A` has a port**
  (`SquareClass.port_iff_square`). `hasPort_J`, `hasPort_Z`, `hasPort_three`: the algorithm returns
  `false` for `J` (`A² = −1`), `true` for `Z` (`A² = 1`), `false` for `[[0, 3], [1, 0]]`
  (`A² = 3`), each by evaluation.

**Where this sits in the decidability ladder of the forms over `ℚ`.** One operation: decided here.
A pair of anticommuting operations (`QuaternionSplit.split_iff_norm`: `e = u² − d v²`): decidable
by Hasse–Minkowski (finitely many local conditions; cited, not formalised). Existential
configurations of ports and operations satisfying polynomial equations: Hilbert's tenth problem
over `ℚ`, open. The full first-order language: undecidable (Robinson 1949 with Church–Turing;
`FieldLanguage`, `GodelBridge`).
-/
namespace ObeliskV6.Forms.PortDecide

open ObeliskV6.Forms.SquareClass

def isSqNat (n : Nat) : Bool := Nat.sqrt n * Nat.sqrt n == n

theorem sqrt_of_sq (m : Nat) : Nat.sqrt (m * m) = m := by
  have h1 := Nat.sqrt_le (m * m)
  have h2 := Nat.lt_succ_sqrt (m * m)
  have a : Nat.sqrt (m * m) ≤ m := Nat.mul_self_le_mul_self_iff.mp h1
  have b : m < (Nat.sqrt (m * m)).succ := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

theorem isSqNat_iff (n : Nat) : isSqNat n = true ↔ ∃ m, m * m = n := by
  simp only [isSqNat, beq_iff_eq]
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨m, rfl⟩; rw [sqrt_of_sq]

/-- **The reduced form of `s²` is `num(s)² / den(s)²`.** -/
theorem sq_num_den (s : Rat) : (s * s).num = s.num * s.num ∧ (s * s).den = s.den * s.den := by
  have hc : (s.num * s.num).natAbs.Coprime (s.den * s.den) := by
    rw [Int.natAbs_mul]
    have := Nat.Coprime.pow 2 2 s.reduced
    simpa [Nat.pow_two] using this
  have hg : (s.num * s.num).natAbs.gcd (s.den * s.den) = 1 := hc
  rw [Rat.mul_def, Rat.normalize_eq]
  simp [hg]

def isSqRat (q : Rat) : Bool := decide (0 ≤ q.num) && isSqNat q.num.natAbs && isSqNat q.den

theorem num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  rw [← Rat.mkRat_eq_div, Rat.mkRat_self]

/-- **`isSqRat q = true` exactly when `q` is a square.** -/
theorem isSqRat_iff (q : Rat) : isSqRat q = true ↔ IsSquare q := by
  simp only [isSqRat, Bool.and_eq_true, decide_eq_true_eq, isSqNat_iff]
  constructor
  · rintro ⟨⟨hpos, a, ha⟩, b, hb⟩
    refine ⟨(a : Rat) / (b : Rat), ?_⟩
    have hbz : (b : Rat) ≠ 0 := by
      intro z
      have : b = 0 := by exact_mod_cast z
      subst this; have := q.den_nz; omega
    have hnum : (q.num : Rat) = (a : Rat) * (a : Rat) := by
      have : q.num = ((a * a : Nat) : Int) := by rw [ha]; omega
      rw [this]; push_cast; rfl
    have hden : (q.den : Rat) = (b : Rat) * (b : Rat) := by
      rw [← hb]; push_cast; rfl
    rw [num_div_den q, hnum, hden]
    grind
  · rintro ⟨s, rfl⟩
    obtain ⟨hn, hd⟩ := sq_num_den s
    refine ⟨⟨?_, s.num.natAbs, ?_⟩, s.den, hd.symm⟩
    · rw [hn, ← Int.natAbs_mul_self]; omega
    · rw [hn, Int.natAbs_mul]

/-- **The algorithm**: does `A` have a rational port? -/
def hasPort (A : T Rat) : Bool := isSqRat A.sq

/-- **It is correct.** -/
theorem hasPort_iff (A : T Rat) : hasPort A = true ↔ ∃ u w : Rat, IsPort A u w := by
  rw [port_iff_square A (by decide)]
  exact isSqRat_iff A.sq

theorem hasPort_J : hasPort (J : T Rat) = false := by decide +kernel
theorem hasPort_Z : hasPort (⟨1, 0, 0⟩ : T Rat) = true := by decide +kernel
theorem hasPort_three : hasPort (⟨0, 3, 1⟩ : T Rat) = false := by decide +kernel

end ObeliskV6.Forms.PortDecide
