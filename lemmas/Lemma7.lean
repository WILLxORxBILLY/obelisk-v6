/-!
# Lemma 7 — a constant element under convolution is not a unit (any law `op`); the group-ring case

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma7.lean`.

Source (cited, not proved): Kaidi–Ohmori–Zheng, *Symmetry TFTs for Non-Invertible Defects*,
arXiv:2209.11062, eq. (5.13)–(5.14): the 3+1D duality defect fuses as
  `N × N̄ = (1/|H⁰(M₃, ℤ_N)|) · Σ_{σ ∈ H₂(M₃, ℤ_N)} η(σ)`,
"the condensation defect associated with 1-gauging of the ℤ_N^(1) one-form symmetry on a
codimension-one submanifold M₃", which they call "the higher-dimensional analogues of the fusion
rules for the Tambara-Yamagami category". The sum runs over the group `H = H₂(M₃, ℤ_N)`
(homology), with prefactor `1/|H⁰(M₃, ℤ_N)|` (`= 1/N` for connected `M₃`).

Vocabulary: technical terms are used in the sense of `DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

Here `conv op n f g (k) = Σ_{i<n} f(op k i) · g(i)` for an **arbitrary** `op : ℕ → ℕ → ℕ`. It is
the product of the group ring `α[H]` exactly when `op k i = k − i` in a group `H` on `{0, …, n−1}`
(instances `zmod`, `z2cube`). `C` is the all-ones element (the sum of all `η(σ)`), `δ_h` a
single element, and `δ_0` the unit.

Proved, by counting only (CORE):
1. **Absorbs:** `C * δ_h = C` for every `h` (`C_absorbs`).
2. **Squares to a multiple:** `C * C = n · C` (`C_sq`). For `n = 2` this is `(1 + η)² = 2(1 + η)`
   (`rule_n2`); `1 + η` is Lemma 3's `N ⊗ N`.
3. **Zero divisor:** `C * (C − n·δ_0) = 0` (`C_annihilates`) with both factors non-zero when
   `n > 1` (`factors_nonzero`).
4. **A constant element is not a unit, whatever the scalar and coefficients:** for `n > 1`, no constant element `c·C`
   has an inverse, for any `c` and any coefficients with `1 ≠ 0` (`no_inverse`). This covers the
   paper's normalization `1/|H⁰|` and ℚ- or ℂ-coefficients. Instance: `C_no_inverse`.
None of 1–4 uses that `op` is a group law; they hold for any `op`. The reason `c·C` is not a
unit is that a constant element convolved with anything is constant, while `δ_0` is not. That is
also the reason in a group ring, so the conclusion stands, but the group enters only through the
cited model below.
5. **Trivial `H`:** for `n = 1`, `C = δ_0` is the unit and `C * C = δ_0`: invertible
   (`trivial_H_invertible`).
6. `δ_0` is the unit for ℤ/n and for `(ℤ/2)³` (`delta0_unit`, `zmod_unit`, `z2cube_unit`);
   kernel checks for `n = 2, 3, 4` (`small_cases`) and for `(ℤ/2)³` (`T3_square`, `T3_no_inverse`).

Reading (not proved here): if `N × N̄` is `c · C` with `|H| > 1`, then `N × N̄` is not a unit, so
`N` has no inverse. That uses two cited inputs beyond eq. 5.14: the `η(σ)` are distinct simple
defects, and they multiply by the group law, `η(σ) × η(σ') = η(σ + σ')` (they are the one-form
symmetry surfaces).

When it is invertible. Read from the formula: on `M₃ = S³`, `H₂ = 0`, so the sum has one term
and `N × N̄ = (1/N) · 1`, a multiple of the identity. The obstruction is the size of
`H₂(M₃, ℤ_N)`, not "having a loop": for closed orientable `M₃`, `H₂(M₃, ℤ_N) ≅ Hom(H₁(M₃), ℤ_N)`
(standard topology, from memory), so a lens space `L(3,1)` has loops but trivial `H₂(·, ℤ/2)`.
For `M₃ = T³`, `H₂(T³, ℤ/2) = (ℤ/2)³` (standard), 8 terms.
-/
namespace Obelisk.Lemma7

def S {α : Type} [Add α] [Zero α] : Nat → (Nat → α) → α
  | 0, _ => 0
  | n + 1, f => S n f + f n

def conv {α : Type} [Add α] [Zero α] [Mul α] (op : Nat → Nat → Nat) (n : Nat) (f g : Nat → α)
    (k : Nat) : α :=
  S n (fun i => f (op k i) * g i)

def delta {α : Type} [Zero α] [One α] (h i : Nat) : α := if i = h then 1 else 0

def C (_ : Nat) : Int := 1

/-! ## Sums over Int -/

theorem S_pick (g : Nat → Int) (h : Nat) :
    ∀ n, S n (fun i => g i * (delta h i : Int)) = if h < n then g h else 0 := by
  intro n
  induction n with
  | zero => simp [S]
  | succ n ih =>
    simp only [S]
    rw [ih]
    rcases Nat.lt_trichotomy h n with a | a | a
    · have b : n ≠ h := by omega
      simp [delta, a, b, show h < n + 1 by omega]
    · subst a; simp [delta]
    · have b : n ≠ h := by omega
      simp [delta, b, show ¬ h < n by omega, show ¬ h < n + 1 by omega]

theorem S_delta (h n : Nat) (hh : h < n) : S n (delta h : Nat → Int) = 1 := by
  have e := S_pick (fun _ => 1) h n
  simp only [hh, ↓reduceIte] at e
  simpa using e

theorem S_const : ∀ n, S n (fun _ => (1 : Int)) = n := by
  intro n
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih]; omega

theorem S_lin (a b : Nat → Int) (c : Int) :
    ∀ m, S m (fun i => a i - c * b i) = S m a - c * S m b := by
  intro m
  induction m with
  | zero => simp [S]
  | succ m ih => simp only [S, ih]; rw [Int.mul_add]; omega

/-! ## 1–3. Absorbs, squares to `n·C`, zero divisor -/

theorem C_absorbs (op : Nat → Nat → Nat) (n h : Nat) (hh : h < n) (k : Nat) :
    conv op n C (delta h) k = C k := by
  have e := S_pick (fun i => C (op k i)) h n
  simp only [hh, ↓reduceIte] at e
  exact e

theorem C_sq (op : Nat → Nat → Nat) (n k : Nat) : conv op n C C k = n * C k := by
  show S n (fun i => C (op k i) * C i) = (n : Int) * C k
  simp only [C, Int.mul_one]
  exact S_const n

theorem C_annihilates (op : Nat → Nat → Nat) (n : Nat) (hn : 0 < n) (k : Nat) :
    conv op n C (fun i => C i - n * delta 0 i) k = 0 := by
  show S n (fun i => C (op k i) * (C i - (n : Int) * delta 0 i)) = 0
  simp only [C, Int.one_mul]
  rw [S_lin (fun _ => 1) (delta 0) (n : Int) n, S_const, S_delta 0 n hn]
  simp

theorem factors_nonzero (n : Nat) (_hn : 1 < n) :
    C 1 ≠ 0 ∧ C 1 - (n : Int) * delta 0 1 ≠ 0 := by
  simp [C, delta]

/-! ## 4. No inverse, for any scalar and any coefficients -/

theorem no_inverse {α : Type} [Add α] [Zero α] [Mul α] [One α] (h10 : (1 : α) ≠ 0)
    (op : Nat → Nat → Nat) (n : Nat) (hn : 1 < n) (c : α) :
    ¬ ∃ u : Nat → α, ∀ k, k < n → conv op n (fun _ => c) u k = delta 0 k := by
  rintro ⟨u, hu⟩
  have h0 := hu 0 (by omega)
  have h1 := hu 1 hn
  have same : conv op n (fun _ => c) u 0 = conv op n (fun _ => c) u 1 := rfl
  rw [same, h1] at h0
  have d1 : (delta 0 1 : α) = 0 := by simp [delta]
  have d0 : (delta 0 0 : α) = 1 := by simp [delta]
  rw [d1, d0] at h0
  exact h10 h0.symm

theorem C_no_inverse (op : Nat → Nat → Nat) (n : Nat) (hn : 1 < n) :
    ¬ ∃ u : Nat → Int, ∀ k, k < n → conv op n C u k = delta 0 k :=
  no_inverse (by decide) op n hn 1

/-! ## 5. Trivial `H`: invertible -/

theorem trivial_H_invertible (op : Nat → Nat → Nat) :
    C 0 = delta 0 0 ∧ conv op 1 C C 0 = delta 0 0 := by
  simp [conv, S, C, delta]

/-! ## 6. Unit, and instances -/

theorem delta0_unit (op : Nat → Nat → Nat) (n : Nat) (hn : 0 < n) (f : Nat → Int) (k : Nat) :
    conv op n f (delta 0) k = f (op k 0) := by
  have e := S_pick (fun i => f (op k i)) 0 n
  simp only [hn, ↓reduceIte] at e
  exact e

/-- ℤ/n: `k − i`. -/
def zmod (n : Nat) (k i : Nat) : Nat := (k + n - i) % n

theorem zmod_unit (n k : Nat) (hk : k < n) : zmod n k 0 = k := by
  simp [zmod, Nat.mod_eq_of_lt hk]

/-- `(ℤ/2)³ = H₂(T³, ℤ/2)`: bitwise xor on `0..7`. -/
def z2cube (k i : Nat) : Nat := k ^^^ i

theorem z2cube_unit : (List.range 8).all (fun k => z2cube k 0 == k) = true := by decide

/-- `(1 + η)² = 2(1 + η)`. -/
theorem rule_n2 : conv (zmod 2) 2 C C 0 = 2 * C 0 ∧ conv (zmod 2) 2 C C 1 = 2 * C 1 := by
  decide +kernel

theorem small_cases :
    [2, 3, 4].all (fun n => (List.range n).all fun k =>
      conv (zmod n) n C C k == (n : Int) &&
      conv (zmod n) n C (fun i => C i - (n : Int) * delta 0 i) k == 0) = true := by
  decide +kernel

theorem T3_square (k : Nat) : conv z2cube 8 C C k = 8 * C k := C_sq z2cube 8 k

theorem T3_no_inverse : ¬ ∃ u : Nat → Int, ∀ k, k < 8 → conv z2cube 8 C u k = delta 0 k :=
  C_no_inverse z2cube 8 (by decide)

end Obelisk.Lemma7

#print axioms Obelisk.Lemma7.C_absorbs
#print axioms Obelisk.Lemma7.C_sq
#print axioms Obelisk.Lemma7.C_annihilates
#print axioms Obelisk.Lemma7.factors_nonzero
#print axioms Obelisk.Lemma7.no_inverse
#print axioms Obelisk.Lemma7.C_no_inverse
#print axioms Obelisk.Lemma7.trivial_H_invertible
#print axioms Obelisk.Lemma7.delta0_unit
#print axioms Obelisk.Lemma7.zmod_unit
#print axioms Obelisk.Lemma7.z2cube_unit
#print axioms Obelisk.Lemma7.rule_n2
#print axioms Obelisk.Lemma7.small_cases
#print axioms Obelisk.Lemma7.T3_no_inverse
