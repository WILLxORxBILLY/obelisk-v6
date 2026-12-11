/-!
# The path trace identity: when the gate-pencil invariant equals `s²`

Lean core only. The identity holds over any commutative ring; the scalar statements are over `ℚ`.
Source: the BM-015 package (`PATH-TRACE-THEOREM.md`), restated in this repository's words. Extends
`Forms.PencilInvariant`, where the common-stationary reversible path has `𝓘 = s²`.

**The setting.** Two gates with a common hub (state 3) of escape `s`: `U = gate a b c s`,
`V = gate d e f s` (leaves `1`, `2` joined to the hub; no common stationary row, detailed balance or
stochasticity is assumed for the identity). `D = V − U`, `K = [U, V]`, `T = tr D`,
`δ = ½(T² − tr D²)`, and the return asymmetry `κ = K₃₃ = (UV)₃₃ − (VU)₃₃`, the difference in two-step
hub return between the two orders.

**1. The identity.** `path_trace`: `½ tr K² = s²δ + κ(κ + sT)` for arbitrary parameters;
`kappa_eq`: `κ = cd + (s − c)e − fa − (s − f)b`.

**2. When `𝓘 = s²`.** `scalar_form`: `𝓘 = tr K²/(2δ) = s² + κ(κ + sT)/δ`, and `𝓘 = s²` exactly when
`κ = 0` or `κ = −sT` (`δ ≠ 0`). `stationary_kappa`: a row stationary for both gates at both leaves
gives `κ = 0`, recovering `PencilInvariant.path_invariant`. The converse fails: `witnesses` (`f = 1/4`)
and `no_common_row` give `𝓘 = 1` with no common stationary row.

**3. The ceiling.** `ceiling`: `s²T² + 4δ(𝓘 − s²) = (2κ + sT)² ≥ 0`; for `δ < 0`,
`𝓘 ≤ s²(1 + T²/(4|δ|))`, with equality exactly when `κ = −sT/2`. `witnesses`: with `s = 1`,
`T = 1/10`, `𝓘 = 809/800 > 1` at `f = 3/10` (zero hub holding does not give `𝓘 ≤ 1`), and the ceiling
`9/8` is attained at `f = 1/2`. So the invariant falls below its common-stationary value exactly by
`κ(κ + sT)/δ` once the gates stop sharing a stationary row.

**Cited, not proved here.** The locally optimal model that breaks common stationarity is the
package's computer-assisted result (`FULL-WEIGHT-LOCAL-THEOREM`); it is not formalised.

**Prior work.** Trace identities for `2 × 2` matrices are classical (Humphries–Krattenthaler,
Linear Algebra Appl. 411 (2005) 328–342, arXiv:math/0411061, as the package cites); the
specialisation to a common hub and the return asymmetry are the package's.
-/
namespace ObeliskV6.Forms.PathTrace

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

/-- `3 × 3` matrices as entry functions. -/
def mul3 (A B : Nat → Nat → R) (i j : Nat) : R := A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
def sub3 (A B : Nat → Nat → R) (i j : Nat) : R := A i j - B i j
def tr3 (A : Nat → Nat → R) : R := A 0 0 + A 1 1 + A 2 2

/-- Two leaves joined through the hub `3` (index `2`) with common hub escape `s`. -/
def gate (a b c s : R) (i j : Nat) : R :=
  if i = 0 then (if j = 0 then 1 - a else if j = 1 then 0 else a)
  else if i = 1 then (if j = 0 then 0 else if j = 1 then 1 - b else b)
  else (if j = 0 then c else if j = 1 then s - c else 1 - s)

/-- **The path trace identity.** With `D = V − U`, `K = [U, V]`, `T = tr D`, `2δ = T² − tr D²` and
the return asymmetry `κ = K₃₃`: `tr K² = s² (T² − tr D²) + 2κ(κ + sT)`, i.e.
`½ tr K² = s²δ + κ(κ + sT)`, for arbitrary parameters. -/
theorem path_trace (a b c d e f s : R) :
    let U := gate a b c s
    let V := gate d e f s
    let D := sub3 V U
    let K := sub3 (mul3 U V) (mul3 V U)
    tr3 (mul3 K K) = s * s * (tr3 D * tr3 D - tr3 (mul3 D D)) + 2 * K 2 2 * (K 2 2 + s * tr3 D) := by
  intro U V D K
  simp only [U, V, D, K, tr3, mul3, sub3, gate]
  simp
  grind

/-- The return asymmetry in the parameters: `κ = cd + (s − c)e − fa − (s − f)b`. -/
theorem kappa_eq (a b c d e f s : R) :
    sub3 (mul3 (gate a b c s) (gate d e f s)) (mul3 (gate d e f s) (gate a b c s)) 2 2 =
      c * d + (s - c) * e - f * a - (s - f) * b := by
  simp only [sub3, mul3, gate]; simp; grind

/-- **Common stationarity gives `κ = 0`.** If a row `π` is stationary at both leaves for both gates
(`π₁a = π₃c`, `π₂b = π₃(s − c)`, `π₁d = π₃f`, `π₂e = π₃(s − f)`) and `π₃` is cancellable, then
`κ = 0`. -/
theorem stationary_kappa (a b c d e f s p1 p2 p3 : R)
    (h1 : p1 * a = p3 * c) (h2 : p2 * b = p3 * (s - c)) (h3 : p1 * d = p3 * f)
    (h4 : p2 * e = p3 * (s - f)) (hp1 : ∀ x : R, p1 * x = 0 → x = 0)
    (hp2 : ∀ x : R, p2 * x = 0 → x = 0) :
    c * d + (s - c) * e - f * a - (s - f) * b = 0 := by
  -- `p₁p₂ κ = p₂ (p₁ d) c ... `: multiply through by `p₁ p₂`
  apply hp1; apply hp2
  grind

end Ring

/-! ## Over `ℚ`: the scalar, its equality alternatives, the ceiling, and witnesses -/

/-- **`𝓘 = s² + κ(κ + sT)/δ`**, and `𝓘 = s²` exactly when `κ = 0` or `κ = −sT` (`δ ≠ 0`). -/
theorem scalar_form (trK2 s T δ κ : Rat) (hδ : δ ≠ 0)
    (h : trK2 = s * s * (2 * δ) + 2 * κ * (κ + s * T)) :
    trK2 / (2 * δ) = s * s + κ * (κ + s * T) / δ ∧
      (trK2 / (2 * δ) = s * s ↔ κ = 0 ∨ κ = -(s * T)) := by
  have e : trK2 / (2 * δ) = s * s + κ * (κ + s * T) / δ := by rw [h]; grind
  refine ⟨e, ?_⟩
  rw [e]
  constructor
  · intro h'
    have : κ * (κ + s * T) = 0 := by
      have : κ * (κ + s * T) / δ = 0 := by grind
      grind
    rcases Rat.mul_eq_zero.mp this with z | z
    · exact Or.inl z
    · exact Or.inr (by grind)
  · rintro (z | z) <;> rw [z] <;> grind

theorem sq_nn (x : Rat) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have := Rat.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
  · exact Rat.mul_nonneg (by grind) (by grind)

/-- **The discriminant and the ceiling.** `s²T² + 4δ(𝓘 − s²) = (2κ + sT)² ≥ 0`; for `δ < 0` this is
`𝓘 ≤ s² + s²T²/(4|δ|)`, with equality exactly when `κ = −sT/2`. -/
theorem ceiling (s T δ κ I : Rat) (hδ : δ < 0) (hI : I = s * s + κ * (κ + s * T) / δ) :
    s * s * (T * T) + 4 * δ * (I - s * s) = (2 * κ + s * T) * (2 * κ + s * T) ∧
      I ≤ s * s + s * s * (T * T) / (4 * -δ) ∧
      (I = s * s + s * s * (T * T) / (4 * -δ) ↔ 2 * κ + s * T = 0) := by
  have hδ0 : δ ≠ 0 := by grind
  have disc : s * s * (T * T) + 4 * δ * (I - s * s) = (2 * κ + s * T) * (2 * κ + s * T) := by
    rw [hI]; grind
  refine ⟨disc, ?_, ?_⟩
  · have := sq_nn (2 * κ + s * T)
    -- `4δ(I − s²) ≥ −s²T²`, divide by `4δ < 0`
    have h4 : 0 < 4 * -δ := by grind
    have : I - s * s = (s * s * (T * T) - (2 * κ + s * T) * (2 * κ + s * T)) / (4 * -δ) := by
      grind
    have : (2 * κ + s * T) * (2 * κ + s * T) / (4 * -δ) ≥ 0 := by
      have := Rat.mul_nonneg (sq_nn (2 * κ + s * T))
        (show 0 ≤ 1 / (4 * -δ) by
          refine Classical.byContradiction fun hc => ?_
          have := Rat.mul_nonneg (Rat.le_of_lt h4) (show 0 ≤ -(1 / (4 * -δ)) by grind)
          have e : 4 * -δ * (1 / (4 * -δ)) = 1 := by grind
          have e2 : 4 * -δ * -(1 / (4 * -δ)) = -(4 * -δ * (1 / (4 * -δ))) := by grind
          grind)
      grind
    grind
  · constructor
    · intro h
      have : (2 * κ + s * T) * (2 * κ + s * T) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with z | z <;> exact z
    · intro h
      have : I - s * s = (s * s * (T * T) - (2 * κ + s * T) * (2 * κ + s * T)) / (4 * -δ) := by
        grind
      rw [h] at this; grind

/-! ## Witnesses: `U` fixed, `V_f` with `f = 1/4, 3/10, 1/2` (`s = 1`, `T = 1/10`) -/

def Uw (i j : Nat) : Rat := gate (3 / 5) (2 / 5) (1 / 2) 1 i j
def Vw (f : Rat) (i j : Nat) : Rat := gate (2 / 5) (1 / 2) f 1 i j

def Kw (f : Rat) := sub3 (mul3 Uw (Vw f)) (mul3 (Vw f) Uw)
def Dw (f : Rat) := sub3 (Vw f) Uw
def Iw (f : Rat) : Rat :=
  tr3 (mul3 (Kw f) (Kw f)) / (tr3 (Dw f) * tr3 (Dw f) - tr3 (mul3 (Dw f) (Dw f)))

/-- `𝓘 = 1` at `f = 1/4` (no common stationary row), `𝓘 = 809/800 > 1` at `f = 3/10` (zero hub
holding does not give `𝓘 ≤ 1`), and `𝓘 = 9/8` at `f = 1/2`, where the ceiling is attained. -/
theorem witnesses : Iw (1 / 4) = 1 ∧ Iw (3 / 10) = 809 / 800 ∧ Iw (1 / 2) = 9 / 8 := by
  simp only [Iw, Kw, Dw, Uw, Vw, tr3, mul3, sub3, gate]
  simp
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- At `f = 1/4` the two gates have no common stationary row: `U`'s is `(10, 15, 12)/37`, which `V`
does not fix. -/
theorem no_common_row :
    (fun j => (10 / 37 : Rat) * Uw 0 j + 15 / 37 * Uw 1 j + 12 / 37 * Uw 2 j) 0 = 10 / 37 ∧
      (fun j => (10 / 37 : Rat) * Uw 0 j + 15 / 37 * Uw 1 j + 12 / 37 * Uw 2 j) 1 = 15 / 37 ∧
      (fun j => (10 / 37 : Rat) * Vw (1 / 4) 0 j + 15 / 37 * Vw (1 / 4) 1 j + 12 / 37 * Vw (1 / 4) 2 j) 0
        ≠ 10 / 37 := by
  simp only [Uw, Vw, gate]; simp
  refine ⟨?_, ?_, ?_⟩ <;> grind

end ObeliskV6.Forms.PathTrace
