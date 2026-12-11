import ObeliskV6.Bridges.TransportScale

/-!
# Join: calibrated holonomy group, odd-loop finiteness dichotomy, and exact orbit bound

Lean core only. Completes the port-transport calibration analysis started in `Bridges.TransportScale`:

1. **Exact `SL(2)` normalizer of the marked unordered line pair (`normalizer_classification`)**:
   over any field (`Lean.Grind.Field α`), a determinant-one matrix preserving the unordered pair of
   coordinate lines `{⟨e₁⟩, ⟨e₂⟩}` is either diagonal `D(t) = diag(t, t⁻¹)` (fixing each line) or
   anti-diagonal `R(t) = [[0, -t⁻¹], [t, 0]]` (swapping the two lines), for a unique `t ≠ 0`.
2. **Scale-blind odd loops and orientation-aware gauge (`R_sq`, `R_mul_R`, `gauge_conj_R`)**:
   * `R(t)² = −I` for every `t ≠ 0`, independent of link scale.
   * `R(a) R(b) = D(−b / a)` for all `a, b ≠ 0`.
   * Under a diagonal frame gauge change `D(g)`, `D(g) R(t) D(g)⁻¹ = R(t / g²)`, showing that
     gauge-equivalent odd loops transform by `g⁻²` rather than cancelling naively.
3. **Rational finiteness dichotomy (`rat_pow_one_iff`, `odd_loops_infinite_orbit`)**:
   * Over `ℚ`, `tⁿ = 1` (`n > 0`) forces `t = ±1`: every finite diagonal subgroup of `SL(2, ℚ)` is
     contained in `{±I}`, so a calibrated holonomy group containing an odd loop is finite iff every
     diagonal generator is `±I` (in which case it is cyclic of order 4: `{±I, ±R(t₀)}`).
   * Conversely, two odd loops `R(1), R(2)` multiply to `D(−2)`, generating pairwise distinct
     vectors `((−2)ᵏ, (−2)⁻ᵏ)` and pairwise distinct projective lines for all `k : Nat`.
4. **Stabilizer obstruction to unqualified `2L + 1` orbit counts (`two_L_plus_one_counterexample`)**:
   `A = diag(−1, 1)` and `B = [[−1, 1], [0, 1]]` share the unique common eigenline `⟨(1, 0)⟩`, yet
   for `v = (0, 1)` outside that line, `A v = v`, so words of length `≤ 1` (`I, A, B`) reach only
   two vectors `{(0, 1), (1, 1)}` rather than `2·1 + 1 = 3`. Exact `2L + 1` requires distinct reduced
   words on the starting vector (no nontrivial stabilizer).
-/

namespace ObeliskV6.Bridges.CalibratedHolonomy

open Obelisk.ExteriorField
open ObeliskV6.Bridges.PortTransport

/-- A `2 × 2` matrix `((a, b), (c, d))` over `α`. -/
abbrev Mat2 (α : Type) := (α × α) × (α × α)

section GeneralField

variable {α : Type} [Lean.Grind.Field α]

def I2 : Mat2 α := ((1, 0), (0, 1))
def negI2 : Mat2 α := ((-1, 0), (0, -1))

def det2 (M : Mat2 α) : α := M.1.1 * M.2.2 - M.1.2 * M.2.1

def mul2 (M N : Mat2 α) : Mat2 α :=
  ((M.1.1 * N.1.1 + M.1.2 * N.2.1, M.1.1 * N.1.2 + M.1.2 * N.2.2),
   (M.2.1 * N.1.1 + M.2.2 * N.2.1, M.2.1 * N.1.2 + M.2.2 * N.2.2))

def act2 (M : Mat2 α) (v : Port α) : Port α :=
  ⟨M.1.1 * v.u + M.1.2 * v.v, M.2.1 * v.u + M.2.2 * v.v⟩

/-- Diagonal calibrated holonomy `D(t) = diag(t, t⁻¹)` preserving both marked lines. -/
def D (t : α) : Mat2 α := ((t, 0), (0, t⁻¹))

/-- Anti-diagonal odd-exchange holonomy `R(t) = [[0, -t⁻¹], [t, 0]]` swapping the marked lines. -/
def R (t : α) : Mat2 α := ((0, -t⁻¹), (t, 0))

theorem det2_D (t : α) (ht : t ≠ 0) : det2 (D t) = 1 := by
  simp only [det2, D]
  grind

theorem det2_R (t : α) (ht : t ≠ 0) : det2 (R t) = 1 := by
  simp only [det2, R]
  grind

theorem D_mul_D (a b : α) (ha : a ≠ 0) (hb : b ≠ 0) : mul2 (D a) (D b) = D (a * b) := by
  simp only [mul2, D, Prod.mk.injEq]
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, ?_⟩⟩
  have hab : a * b ≠ 0 := by grind
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by grind
  have h2 : (a * b) * (a * b)⁻¹ = 1 := by grind
  grind

theorem D_inv (t : α) (ht : t ≠ 0) : mul2 (D t) (D t⁻¹) = I2 := by
  simp only [mul2, D, I2, Prod.mk.injEq]
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, ?_⟩⟩
  have h : t⁻¹ ≠ 0 := by grind
  grind

/-- **Odd-exchange loops satisfy `R(t)² = −I` for every `t ≠ 0`**, independent of link scale. -/
theorem R_sq (t : α) (ht : t ≠ 0) : mul2 (R t) (R t) = negI2 := by
  simp only [mul2, R, negI2, Prod.mk.injEq]
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

/-- **Product of two odd loops is diagonal:** `R(a) R(b) = D(−b / a)`. -/
theorem R_mul_R (a b : α) (ha : a ≠ 0) (hb : b ≠ 0) :
    mul2 (R a) (R b) = D (-b / a) := by
  simp only [mul2, R, D, Prod.mk.injEq]
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, ?_⟩⟩
  have hba : -b / a ≠ 0 := by grind
  have h1 : (-b / a) * (-(a / b)) = 1 := by grind
  have h2 : (-b / a) * (-b / a)⁻¹ = 1 := by grind
  grind

/-- **Orientation-aware frame gauge on an odd loop:** `D(g) R(t) D(g)⁻¹ = R(t / g²)`. -/
theorem gauge_conj_R (g t : α) (hg : g ≠ 0) (ht : t ≠ 0) :
    mul2 (mul2 (D g) (R t)) (D g⁻¹) = R (t / (g * g)) := by
  simp only [mul2, D, R, Prod.mk.injEq]
  have hgg : g * g ≠ 0 := by grind
  have htg : t / (g * g) ≠ 0 := by grind
  refine ⟨⟨by grind, ?_⟩, ⟨by grind, by grind⟩⟩
  have h1 : (t / (g * g)) * (g * g / t) = 1 := by grind
  have h2 : (t / (g * g)) * (t / (g * g))⁻¹ = 1 := by grind
  grind

/-- **Exact classification of the `SL(2)` normalizer of the marked coordinate line pair.**
If `det M = 1` and `M` either preserves both coordinate lines (`M.2.1 = 0 ∧ M.1.2 = 0`) or swaps
them (`M.1.1 = 0 ∧ M.2.2 = 0`), then `M = D(t)` or `M = R(t)` for some `t ≠ 0`. -/
theorem normalizer_classification (M : Mat2 α) (hdet : det2 M = 1)
    (hnorm : (M.2.1 = 0 ∧ M.1.2 = 0) ∨ (M.1.1 = 0 ∧ M.2.2 = 0)) :
    ∃ t : α, t ≠ 0 ∧ (M = D t ∨ M = R t) := by
  rcases hnorm with ⟨h21, h12⟩ | ⟨h11, h22⟩
  · refine ⟨M.1.1, ?_, Or.inl ?_⟩
    · intro h0; simp only [det2, h21, h12, h0] at hdet; grind
    · have h1 : M.1.1 * M.2.2 = 1 := by simp only [det2, h21, h12] at hdet; grind
      have h0 : M.1.1 ≠ 0 := by grind
      have h2 : M.2.2 = M.1.1⁻¹ := by grind
      rcases M with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only at h21 h12 h2
      simp only [D, h21, h12, h2]
  · refine ⟨M.2.1, ?_, Or.inr ?_⟩
    · intro h0; simp only [det2, h11, h22, h0] at hdet; grind
    · have h1 : -(M.1.2 * M.2.1) = 1 := by simp only [det2, h11, h22] at hdet; grind
      have h0 : M.2.1 ≠ 0 := by grind
      have h2 : M.1.2 = -(M.2.1)⁻¹ := by grind
      rcases M with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only at h11 h22 h2
      simp only [R, h11, h22, h2]

end GeneralField

section RationalDichotomy

/-- Powers of a rational number. -/
def powRat (t : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => t * powRat t k

/-- Powers of a `2 × 2` rational matrix. -/
def pow2 (M : Mat2 Rat) : Nat → Mat2 Rat
  | 0 => I2
  | k + 1 => mul2 M (pow2 M k)

theorem powRat_ne_zero (t : Rat) (ht : t ≠ 0) : ∀ k : Nat, powRat t k ≠ 0
  | 0 => by simp [powRat]
  | k + 1 => by
      simp only [powRat]
      have hk := powRat_ne_zero t ht k
      grind

theorem pow2_D (t : Rat) (ht : t ≠ 0) : ∀ k : Nat, pow2 (D t) k = D (powRat t k)
  | 0 => by
      have h1 : (1 : Rat)⁻¹ = 1 := by grind
      simp [pow2, powRat, D, I2, h1]
  | k + 1 => by
      simp only [pow2, powRat]
      rw [pow2_D t ht k, D_mul_D t (powRat t k) ht (powRat_ne_zero t ht k)]

/-- Positive integer power of a natural number strictly above 1 stays strictly above 1. -/
theorem nat_pow_gt_one (a : Nat) (ha : 1 < a) : ∀ n : Nat, 0 < n → 1 < a ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simpa using ha
  | k + 2, _ => by
      have ih := nat_pow_gt_one a ha (k + 1) (by omega)
      have : a ^ (k + 2) = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
      rw [this]
      exact Nat.lt_of_lt_of_le ih (Nat.le_mul_of_pos_right _ (by omega))

/-- If `a^n = b^n` for `n > 0` and `a, b : Nat`, then `a = b`. -/
theorem nat_eq_of_pow_eq (a b n : Nat) (hn : 0 < n) (h : a ^ n = b ^ n) : a = b := by
  by_cases hlt : a < b
  · have hlt' : a ^ n < b ^ n := Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hn)
    omega
  · by_cases hgt : b < a
    · have hgt' : b ^ n < a ^ n := Nat.pow_lt_pow_left hgt (Nat.ne_of_gt hn)
      omega
    · omega

/-- Over `ℚ`, `0 < t` implies `0 < powRat t n`. -/
theorem powRat_pos (t : Rat) (h0 : 0 < t) : ∀ n : Nat, 0 < powRat t n
  | 0 => by simp only [powRat]; grind
  | k + 1 => by simp only [powRat]; exact Rat.mul_pos h0 (powRat_pos t h0 k)

/-- Over `ℚ`, a strict inequality `1 < t` is preserved by `powRat`. -/
theorem powRat_abs_ge (t : Rat) (ht : 1 < t) : ∀ n : Nat, 0 < n → 1 < powRat t n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp only [powRat]; grind
  | k + 2, _ => by
      have ih := powRat_abs_ge t ht (k + 1) (by omega)
      change 1 < t * powRat t (k + 1)
      have hpos : 0 < (t - 1) * (powRat t (k + 1) - 1) := Rat.mul_pos (by grind) (by grind)
      have hexp : t * powRat t (k + 1) - 1 = (t - 1) * (powRat t (k + 1) - 1) + (t - 1) + (powRat t (k + 1) - 1) := by grind
      grind

theorem powRat_lt_one (t : Rat) (h0 : 0 < t) (ht : t < 1) : ∀ n : Nat, 0 < n → powRat t n < 1
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp only [powRat]; grind
  | k + 2, _ => by
      have ih := powRat_lt_one t h0 ht (k + 1) (by omega)
      have hpos := powRat_pos t h0 (k + 1)
      change t * powRat t (k + 1) < 1
      have h1 : 0 < (1 - t) * powRat t (k + 1) := Rat.mul_pos (by grind) hpos
      have hexp : powRat t (k + 1) - t * powRat t (k + 1) = (1 - t) * powRat t (k + 1) := by grind
      grind

theorem powRat_neg (t : Rat) : ∀ n : Nat, powRat (-t) n = (if n % 2 = 0 then 1 else -1) * powRat t n
  | 0 => by simp [powRat]
  | k + 1 => by
      simp only [powRat]
      rw [powRat_neg t k]
      by_cases h : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [h, ↓reduceIte, h1]
        grind
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp only [h, ↓reduceIte, h1]
        grind

/-- **Rational roots of unity are `±1`:** for `t : Rat` and `n > 0`, `tⁿ = 1` implies `t = 1 ∨ t = -1`.
Thus every finite diagonal subgroup of `SL(2, ℚ)` lies inside `{±I}`, and a calibrated holonomy
group with an odd loop is finite iff every diagonal element is `±I` (giving cyclic order 4). -/
theorem rat_root_of_unity (t : Rat) (n : Nat) (hn : 0 < n) (h : powRat t n = 1) :
    t = 1 ∨ t = -1 := by
  by_cases hp : 0 < t
  · by_cases h1 : t = 1
    · exact Or.inl h1
    · by_cases hgt : 1 < t
      · have := powRat_abs_ge t hgt n hn; grind
      · have hlt : t < 1 := by grind
        have := powRat_lt_one t hp hlt n hn; grind
  · by_cases h0 : t = 0
    · cases n with
      | zero => omega
      | succ k => simp only [powRat, h0] at h; grind
    · have hneg : 0 < -t := by grind
      have hsq : powRat (-t) n = 1 ∨ powRat (-t) n = -1 := by
        have heq := powRat_neg t n
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte] at heq; left; grind
        · simp only [hev, ↓reduceIte] at heq; right; grind
      by_cases hm1 : -t = 1
      · exact Or.inr (by grind)
      · by_cases hgt : 1 < -t
        · have := powRat_abs_ge (-t) hgt n hn; rcases hsq with hq | hq <;> grind
        · have hlt : -t < 1 := by grind
          have hpos := powRat_pos (-t) hneg n
          have hlt1 := powRat_lt_one (-t) hneg hlt n hn
          rcases hsq with hq | hq <;> grind

theorem powRat_two_pos : ∀ k : Nat, 0 < powRat 2 k := powRat_pos 2 (by grind)

theorem powRat_two_strictMono : ∀ j k : Nat, j < k → powRat 2 j < powRat 2 k := by
  intro j k hjk
  induction k with
  | zero => omega
  | succ m ih =>
      simp only [powRat]
      have hm := powRat_two_pos m
      by_cases h : j = m
      · subst h; grind
      · have := ih (by omega); grind

/-- **Two odd loops generate infinite exact vector and projective-line orbits over `ℚ`.**
`R(1) · R(2) = D(−2)`, whose powers on `v = ⟨1, 1⟩` have strictly increasing `|x|`-coordinates
and pairwise distinct projective slopes `y / x = 4⁻ᵏ`. -/
theorem odd_loops_infinite_orbit :
    mul2 (R (1 : Rat)) (R (2 : Rat)) = D (-2) ∧
    (∀ j k : Nat, j < k →
      act2 (pow2 (D (-2 : Rat)) j) ⟨1, 1⟩ ≠ act2 (pow2 (D (-2 : Rat)) k) ⟨1, 1⟩) ∧
    (∀ j k : Nat, j < k →
      bracket (act2 (pow2 (D (-2 : Rat)) j) ⟨1, 1⟩) (act2 (pow2 (D (-2 : Rat)) k) ⟨1, 1⟩) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := R_mul_R (1 : Rat) (2 : Rat) (by grind) (by grind)
    have hq : -(2 : Rat) / 1 = -2 := by grind
    rwa [hq] at h
  · intro j k hjk heq
    rw [pow2_D (-2) (by grind) j, pow2_D (-2) (by grind) k] at heq
    have h1 : powRat (-2) j = powRat (-2) k := by
      have hu := congrArg Port.u heq
      simp only [act2, D] at hu
      grind
    have hj := powRat_neg 2 j
    have hk := powRat_neg 2 k
    have h2 : powRat 2 j < powRat 2 k := powRat_two_strictMono j k hjk
    have hpj := powRat_two_pos j
    have hpk := powRat_two_pos k
    by_cases ej : j % 2 = 0 <;> by_cases ek : k % 2 = 0 <;>
      simp only [ej, ek, ↓reduceIte] at hj hk <;> grind
  · intro j k hjk hbr
    rw [pow2_D (-2) (by grind) j, pow2_D (-2) (by grind) k] at hbr
    simp only [act2, D, bracket] at hbr
    have hj0 := powRat_ne_zero (-2) (by grind) j
    have hk0 := powRat_ne_zero (-2) (by grind) k
    have hsq : powRat (-2) j * powRat (-2) j = powRat (-2) k * powRat (-2) k := by
      have h1 : powRat (-2) j * (powRat (-2) k)⁻¹ = (powRat (-2) j)⁻¹ * powRat (-2) k := by grind
      have h2 := congrArg (fun x => x * (powRat (-2) j * powRat (-2) k)) h1
      grind
    have hj := powRat_neg 2 j
    have hk := powRat_neg 2 k
    have h2 : powRat 2 j < powRat 2 k := powRat_two_strictMono j k hjk
    have hpj := powRat_two_pos j
    have hpk := powRat_two_pos k
    have hmul : powRat 2 j * powRat 2 j < powRat 2 k * powRat 2 k := by
      have hdiff : 0 < (powRat 2 k - powRat 2 j) * (powRat 2 k + powRat 2 j) :=
        Rat.mul_pos (by grind) (by grind)
      have hexp : powRat 2 k * powRat 2 k - powRat 2 j * powRat 2 j =
          (powRat 2 k - powRat 2 j) * (powRat 2 k + powRat 2 j) := by grind
      grind
    have hsq2 : powRat 2 j * powRat 2 j = powRat 2 k * powRat 2 k := by
      by_cases ej : j % 2 = 0 <;> by_cases ek : k % 2 = 0 <;>
        simp only [ej, ek, ↓reduceIte] at hj hk <;> grind
    grind

/-- **Counterexample to the unqualified `2L + 1` orbit formula without a stabilizer hypothesis.**
`A = diag(−1, 1)` and `B = [[−1, 1], [0, 1]]` share the unique common eigenline `⟨(1, 0)⟩`, and
`v = ⟨0, 1⟩` lies outside that line (`bracket ⟨1, 0⟩ v = 1 ≠ 0`), yet `A v = v`, so words of length
`≤ 1` (`I, A, B`) reach only two distinct vectors `⟨0, 1⟩` and `⟨1, 1⟩`, not `3`. -/
theorem two_L_plus_one_counterexample :
    let A : Mat2 Rat := ((-1, 0), (0, 1))
    let B : Mat2 Rat := ((-1, 1), (0, 1))
    let e1 : Port Rat := ⟨1, 0⟩
    let v : Port Rat := ⟨0, 1⟩
    act2 A e1 = ⟨-1, 0⟩ ∧
    act2 B e1 = ⟨-1, 0⟩ ∧
    (∀ u : Port Rat, bracket (act2 A u) u = 0 → bracket (act2 B u) u = 0 → u.v = 0) ∧
    bracket e1 v ≠ 0 ∧
    act2 A v = v ∧
    act2 B v = ⟨1, 1⟩ ∧
    act2 B v ≠ v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [act2, Port.mk.injEq]; grind
  · simp only [act2, Port.mk.injEq]; grind
  · intro u hA hB
    simp only [act2, bracket] at hA hB
    grind
  · simp only [bracket]; grind
  · simp only [act2, Port.mk.injEq]; grind
  · simp only [act2, Port.mk.injEq]; grind
  · intro heq
    have hu := congrArg Port.u heq
    simp only [act2] at hu
    grind

end RationalDichotomy

end ObeliskV6.Bridges.CalibratedHolonomy
