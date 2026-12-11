import Mathlib

/-!
# Loop traces see the anticommutator's spread, not its sign

Mathlib, over `ℂ`. Branch-gaps item 72, the trace certificate. Two further ports anticommuting with
a fixed shared pair act through Hermitian involutions `A, B` on an `r`-dimensional factor
(`A² = B² = 1`); the triangle return through a port is `L = (1 − iA)/√2`. Put
`C = (AB + BA)/2`, the internal anticommutator, and `F = L_A L_B`.

**Proved.**
* `re_F`: `F + Fᴴ = 1 − C`, so the Hermitian part of `F` is `(1 − C)/2`.
* `trace_F_sq`: `tr (F² + (F²)ᴴ) = tr (C² − 2C − 1)`.
* `nu_eq_var`: with `τ = tr/r` and `Re τ X = τ (X + Xᴴ)/2`,
  `ν = (1 + Re τ(F²))/2 − (Re τ F)² = ¼ (τ(C²) − τ(C)²)`, a quarter of the variance of `C`.
* `nu_zero_iff`: `ν = 0` exactly when `C` is a multiple of the identity (the pair is round). The
  trace of the square of the Hermitian matrix `C − τ(C)` vanishes only at zero.
* `commutator_blind`: the group commutator `(AB)²` is unchanged by `B ↦ −B`, which flips `C`; a
  commutator loop cannot see the sign of `C`, while `ν`, through `τ(C)`, is built from `C` itself.

Not built here: the `U(r)` frame gauge on a wiring graph (one unitary per independent cycle up to
conjugation), the equivalence with the leakage `ℓ`, and the PSD-completion criterion for realising
a graph in dimension `d`.
-/

namespace ObeliskV6.Analysis.Information.LoopTrace

open Matrix Complex
open scoped ComplexOrder

variable {r : Type*} [Fintype r] [DecidableEq r]

noncomputable section

/-- The triangle return through a port, without its factor `1/√2`. -/
def ret (A : Matrix r r ℂ) : Matrix r r ℂ := 1 - I • A

/-- `F = L_A L_B`, with the two factors `1/√2` collected as `1/2`. -/
def F (A B : Matrix r r ℂ) : Matrix r r ℂ := (1 / 2 : ℂ) • (ret A * ret B)

/-- The internal anticommutator. -/
def C (A B : Matrix r r ℂ) : Matrix r r ℂ := (1 / 2 : ℂ) • (A * B + B * A)

variable (A B : Matrix r r ℂ)

theorem F_expand : F A B = (1 / 2 : ℂ) • (1 - I • (A + B) - A * B) := by
  simp only [F, ret, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, I_mul_I]
  module

theorem F_star (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (F A B)ᴴ = (1 / 2 : ℂ) • (1 + I • (A + B) - B * A) := by
  rw [F_expand, conjTranspose_smul, conjTranspose_sub, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, conjTranspose_add, conjTranspose_mul, hA, hB]
  have h1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have h2 : star I = -I := by simp
  rw [h1, h2]
  module

/-- The Hermitian part of `F` is `(1 − C)/2`. -/
theorem re_F (hA : Aᴴ = A) (hB : Bᴴ = B) : F A B + (F A B)ᴴ = 1 - C A B := by
  rw [F_star A B hA hB, F_expand, C]
  module

theorem trace_F_sq (hA : Aᴴ = A) (hB : Bᴴ = B) (hA2 : A * A = 1) (hB2 : B * B = 1) :
    trace (F A B * F A B + (F A B * F A B)ᴴ) =
      trace (C A B * C A B - (2 : ℂ) • C A B - 1) := by
  have hAA : ∀ X : Matrix r r ℂ, A * (A * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
  have hBB : ∀ X : Matrix r r ℂ, B * (B * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hB2, Matrix.one_mul]
  have t1 : trace (B * A) = trace (A * B) := trace_mul_comm B A
  have t2 : trace (A * (B * A)) = trace B := by rw [trace_mul_comm, Matrix.mul_assoc, hA2, Matrix.mul_one]
  have t3 : trace (B * (A * B)) = trace A := by rw [trace_mul_comm, Matrix.mul_assoc, hB2, Matrix.mul_one]
  have t4 : trace (B * (A * (B * A))) = trace (A * (B * (A * B))) := by
    rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [conjTranspose_mul, F_star A B hA hB, F_expand, C]
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.one_mul,
    Matrix.mul_one, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, hAA, hBB, hA2, hB2,
    trace_add, trace_sub, trace_smul, smul_eq_mul, t1, t2, t3, t4]
  ring_nf
  rw [I_sq]
  ring

/-- The normalised trace `τ = tr / r`. -/
def tau (X : Matrix r r ℂ) : ℂ := trace X / Fintype.card r

/-- The real part of `τ`, as `τ (X + Xᴴ) / 2`. -/
def reTau (X : Matrix r r ℂ) : ℂ := tau (X + Xᴴ) / 2

/-- The loop-trace certificate `ν`. -/
def nu : ℂ := (1 + reTau (F A B * F A B)) / 2 - reTau (F A B) ^ 2

theorem tau_one [Nonempty r] : tau (1 : Matrix r r ℂ) = 1 := by
  have : (Fintype.card r : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [tau, trace_one, this]

omit [DecidableEq r] in
theorem tau_sub (X Y : Matrix r r ℂ) : tau (X - Y) = tau X - tau Y := by
  simp [tau, trace_sub, sub_div]

omit [DecidableEq r] in
theorem tau_smul (c : ℂ) (X : Matrix r r ℂ) : tau (c • X) = c * tau X := by
  simp [tau, trace_smul, mul_div_assoc]

/-- **`ν` is a quarter of the variance of `C`.** -/
theorem nu_eq_var [Nonempty r] (hA : Aᴴ = A) (hB : Bᴴ = B) (hA2 : A * A = 1) (hB2 : B * B = 1) :
    nu A B = (tau (C A B * C A B) - tau (C A B) ^ 2) / 4 := by
  have e1 : reTau (F A B) = (1 - tau (C A B)) / 2 := by
    rw [reTau, re_F A B hA hB, tau_sub, tau_one]
  have e2 : reTau (F A B * F A B) = (tau (C A B * C A B) - 2 * tau (C A B) - 1) / 2 := by
    rw [reTau, tau, trace_F_sq A B hA hB hA2 hB2, ← tau, tau_sub, tau_sub, tau_smul, tau_one]
  rw [nu, e1, e2]; ring

omit [DecidableEq r] in
theorem C_herm (hA : Aᴴ = A) (hB : Bᴴ = B) : (C A B)ᴴ = C A B := by
  rw [C, conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hA, hB]
  have : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [this, add_comm]

/-- **`ν = 0` exactly when the pair is round:** `C` is a multiple of the identity. -/
theorem nu_zero_iff [Nonempty r] (hA : Aᴴ = A) (hB : Bᴴ = B) (hA2 : A * A = 1)
    (hB2 : B * B = 1) : nu A B = 0 ↔ C A B = tau (C A B) • 1 := by
  set c := tau (C A B)
  have hc : star c = c := by
    simp only [c, tau, star_div₀, ← trace_conjTranspose, C_herm A B hA hB]
    simp
  set D := C A B - c • 1
  have hD : Dᴴ = D := by
    simp only [D, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, C_herm A B hA hB, hc]
  have hvar : tau (C A B * C A B) - c ^ 2 = tau (Dᴴ * D) := by
    rw [hD]
    simp only [D, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      tau_sub, tau_smul, tau_one]
    ring
  have hcard : (Fintype.card r : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [nu_eq_var A B hA hB hA2 hB2, hvar]
  constructor
  · intro h
    have h0 : trace (Dᴴ * D) = 0 := by
      have : tau (Dᴴ * D) = 0 := by linear_combination 4 * h
      simpa [tau, hcard] using this
    have := trace_conjTranspose_mul_self_eq_zero_iff.1 h0
    exact sub_eq_zero.1 this
  · intro h
    have : D = 0 := sub_eq_zero.2 h
    simp [this, tau]

omit [DecidableEq r] in
/-- **A commutator loop is blind to the sign of `C`.** Flipping `B` to `−B` flips `C` and leaves the
group commutator `(AB)²` unchanged. -/
theorem commutator_blind :
    C A (-B) = -C A B ∧ (A * -B) * (A * -B) = (A * B) * (A * B) := by
  constructor
  · simp only [C, mul_neg, neg_mul, ← neg_add, smul_neg]
  · simp only [mul_neg, neg_mul, neg_neg]

end

end ObeliskV6.Analysis.Information.LoopTrace
