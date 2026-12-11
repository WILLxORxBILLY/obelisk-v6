import Mathlib
import ObeliskV6.Analysis.Information.HilbertDisk
import ObeliskV6.Analysis.Information.BoostTemperature

/-!
# Tunnelling: the forbidden region is the exterior stratum, and the decay rate is the growth rate
# of the Hilbert distance from ω

Mathlib. **Reading** (a scattering model, which the invariants do not give): a tight-binding
seam. Sites `n ∈ ℤ`, hopping `1`, amplitude `ψ` with `ψ_{n+1} + ψ_{n−1} + V_n ψ_n = E ψ_n`; the
leads have `V = 0` and energy `E = 2c`, `c = cos k`, `s = sin k ≠ 0` (`c² + s² = 1`); the barrier
is `N` sites at potential `V`. The incoming wave is `z^n`, `z = c + is`; the reflected one
`r z^{−n}`; the transmitted one `t z^n`; `T = |t|²`, `R = 1 − T`.

**1. The stratum theorem.** One step of the wave equation is the transfer matrix
`M = !![a, b; c, d]`, `det M = 1`. It keeps its own binary form
`Q_M(u, v) = ω((u, v), M(u, v)) = c u² + (d − a) uv − b v²` (`stepForm_invariant`), and
`det Q_M = 1 − (tr M / 2)²` (`stepForm_det`). So band, band edge and gap are exactly the three
strata of the step's own form:
* `|tr M| < 2` (propagating, an allowed band): `Q_M` definite, the **interior**;
* `|tr M| = 2` (the band edge): `Q_M` degenerate, the **boundary**;
* `|tr M| > 2` (evanescent, the classically forbidden region): `Q_M` indefinite, the **exterior**.
For the barrier step (`a = E − V`, `b = −1`, `c = 1`, `d = 0`) the form is a positive multiple of
a remainder `ρ − hω` with `r/(1 − h) = |E − V|/2` (`barrierForm_remainder`): the cone `r = 1 − h`
is the band edge.

**2. One law for the three strata** (`transmission`). The matching equations are solved exactly
(`matching`): `τ · (s(p₁₁ + p₂₂) + i(c(p₁₁ − p₂₂) + p₁₂ − p₂₁)) = 2s det P` for the transfer `P`
of the barrier. For `N` barrier sites, with `u_N = U_{N−1}((E − V)/2)` (Chebyshev, second kind:
`cheb`, `step_pow`), `T · (4s² + V² u_N²) = 4s²`, i.e. `R/T = V² u_N² / (4s²)` (`refl_ratio`).
The three strata are the three behaviours of `u_N`:
* interior, `(E − V)/2 = cos θ`: `u_N sin θ = sin Nθ` (`cheb_cos`): `R/T` bounded in `N`, `T = 1`
  at `sin Nθ = 0` (`interior_bounded`);
* boundary, `(E − V)/2 = ±1`: `u_N = ±N` (`cheb_one`, `cheb_neg`): `R/T = V²N²/(4s²)`
  (`edge_law`);
* exterior, `(E − V)/2 = ±cosh κ`: `u_N sinh κ = sinh Nκ` (`cheb_cosh`):
  `R/T = V² sinh² Nκ / (4s² sinh² κ)` (`gap_law`).
Null control: no barrier, `V = 0`, gives `T = 1` (`no_barrier`).

**3. The decay rate is the growth rate of a distance.** Let `η = log((1 + √R)/(1 − √R))`, the
Hilbert distance from `ω` of the state of Bloch length `√R` (`rapidity_is_distance`), which is its
inverse temperature (`FormTemperature.one_quantity`) and the rapidity of the transfer matrix as a
boost (`√R = tanh(η/2)`, `BoostTemperature.rapidity_half`). In the gap
`sinh²(η/2) · 4s² sinh² κ = V² sinh² Nκ` (`gap_rapidity`), and **`η_N / N → 2κ`**
(`gap_distance_rate`), `cosh κ = |E − V|/2`: the tunnelling exponent is the growth rate of the
Hilbert distance from `ω`. The same holds for `−log T_N / N` (`gap_rate`, with explicit bounds
`gap_decay_bounds`), because `η − 2 log 2 < −log T < η` (`neg_log_bounds`): the decay is the
distance up to less than `2 log 2`, not equal to it. Inside a band the distance stays bounded.

Restatements, not results: with `√R = tanh(η/2)`, `T = sech²(η/2)` and `R/T = sinh²(η/2)`
(`rapidity`) are `T = 1 − R`; `T = 4f(1 − f)` with `f = e^η/(e^η + 1)` (`fermi`) is the same.

**The coherent path.** `(√R, √T)` is the scattered state `t|transmit⟩ + r|reflect⟩` up to phases:
pure all along, like `OneBitBarrier.coherent_path`. Its angle `θ = arcsin(tanh(η/2))` (the
Gudermannian of `η/2`) has `cos² θ = T` (`coherent_angle`).

**What is known and what is added.** This module is a join: classical scattering mathematics,
read in the invariants' terms. Known: lossless transfer matrices form `SU(1,1) ≅ SO(2,1)`, with
transmission and reflection the parameters of a Lorentz transformation, and they act on the unit
disk (Monzón, Sánchez-Soto et al., "Lossless multilayers and Lorentz transformations: more than an
analogy", Opt. Commun. (1999)). The trace criterion sorting them into elliptic, parabolic and
hyperbolic (Sánchez-Soto, Monzón, Barriuso, Cariñena, "The transfer matrix: a geometrical
perspective", Phys. Rep. (2012)). The `N`-period law through Chebyshev polynomials (Abelès, 1950;
Griffiths and Steinke, "Waves in locally periodic media", Am. J. Phys. 69 (2001)). The decay rate
`2κ` per site in a gap is classical. Added here, the reading: the trace criterion as the signature
stratum of the step's own form `Q_M = ω(·, M·)`; the barrier form as a positive multiple of a
remainder `ρ − hω`, with the band edge on the cone `r = 1 − h`; and `η_N`, the Hilbert distance
from `ω` of the `√R` state, as the quantity whose growth rate is the tunnelling exponent.
-/

namespace ObeliskV6.Analysis.Tunnelling

open Real Filter Topology ObeliskV6.Analysis.Information

noncomputable section

/-! ## The strata of a step -/

/-- The binary form `ω(x, Mx)` of the step `M = !![a, b; c, d]`, as `tI + xX + zZ`. -/
def stepForm (a b c d : ℝ) : HilbertDisk.F := ⟨(c - b) / 2, (d - a) / 2, (c + b) / 2⟩

theorem stepForm_val (a b c d u v : ℝ) :
    (stepForm a b c d).val u v = u * (c * u + d * v) - v * (a * u + b * v) := by
  simp only [HilbertDisk.F.val, stepForm]; ring

/-- **A step keeps its own form.** -/
theorem stepForm_invariant {a b c d : ℝ} (h : a * d - b * c = 1) (u v : ℝ) :
    (stepForm a b c d).val (a * u + b * v) (c * u + d * v) = (stepForm a b c d).val u v := by
  rw [stepForm_val, stepForm_val]
  linear_combination (u * (c * u + d * v) - v * (a * u + b * v)) * h

/-- **`det Q_M = 1 − (tr M/2)²`:** definite in a band, degenerate at its edge, indefinite in a
gap. -/
theorem stepForm_det {a b c d : ℝ} (h : a * d - b * c = 1) :
    (stepForm a b c d).det = 1 - ((a + d) / 2) ^ 2 := by
  simp only [HilbertDisk.F.det, stepForm]; linear_combination h

/-- The remainder `ρ − hω` with `ρ = ½(I + xX + zZ)`, `ω = ½ I`. -/
def remainder (x z h : ℝ) : HilbertDisk.F := ⟨(1 - h) / 2, x / 2, z / 2⟩

theorem remainder_det (x z h : ℝ) :
    (remainder x z h).det = ((1 - h) ^ 2 - (x ^ 2 + z ^ 2)) / 4 := by
  simp only [HilbertDisk.F.det, remainder]; ring

/-- **The barrier step's form is a positive multiple of a remainder** with
`x = −(1 − h)(E − V)/2`: its stratum is the remainder's, and the cone `|x| = 1 − h` is the band
edge `|E − V| = 2`. -/
theorem barrierForm_remainder {e h : ℝ} (hh : h < 1) :
    let Q := stepForm e (-1) 1 0
    let P := remainder (-(1 - h) * e / 2) 0 h
    Q.t = 2 / (1 - h) * P.t ∧ Q.x = 2 / (1 - h) * P.x ∧ Q.z = 2 / (1 - h) * P.z ∧
      Q.det = (2 / (1 - h)) ^ 2 * P.det := by
  have : (1 - h) ≠ 0 := by linarith
  simp only [stepForm, remainder, HilbertDisk.F.det]
  refine ⟨by field_simp; norm_num, by field_simp; ring, by ring, by field_simp; ring⟩

/-! ## Chebyshev -/

/-- `cheb x N = U_{N−1}(x)`: `0, 1, 2x, …`. -/
def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * x * cheb x (n + 1) - cheb x n

theorem cheb_succ_succ (x : ℝ) (n : ℕ) : cheb x (n + 2) = 2 * x * cheb x (n + 1) - cheb x n := rfl

/-- Cassini: `u_{n+1}² − 2x u_{n+1} u_n + u_n² = 1`. -/
theorem cassini (x : ℝ) (n : ℕ) :
    cheb x (n + 1) ^ 2 - 2 * x * cheb x (n + 1) * cheb x n + cheb x n ^ 2 = 1 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih => rw [cheb_succ_succ]; linear_combination ih

/-- **`M^{n+1}` for the step `!![e, −1; 1, 0]`.** -/
theorem step_pow (e : ℝ) (n : ℕ) :
    (!![e, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ (n + 1) =
      !![cheb (e / 2) (n + 2), -cheb (e / 2) (n + 1); cheb (e / 2) (n + 1), -cheb (e / 2) n] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [cheb]; ring
  | succ n ih =>
    rw [pow_succ', ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, cheb_succ_succ] <;> ring

/-- Two-step induction for a pair of statements. -/
theorem cheb_pair {x : ℝ} {P : ℕ → ℝ → Prop} (h0 : P 0 (cheb x 0)) (h1 : P 1 (cheb x 1))
    (hs : ∀ n, P n (cheb x n) → P (n + 1) (cheb x (n + 1)) →
      P (n + 2) (2 * x * cheb x (n + 1) - cheb x n)) (n : ℕ) : P n (cheb x n) := by
  have : ∀ n, P n (cheb x n) ∧ P (n + 1) (cheb x (n + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, hs n ih.1 ih.2⟩
  exact (this n).1

/-- **Boundary:** `U_{N−1}(1) = N`. -/
theorem cheb_one (n : ℕ) : cheb 1 n = n :=
  cheb_pair (P := fun n y => y = n) (by simp [cheb]) (by simp [cheb])
    (fun n h1 h2 => by rw [h1, h2]; push_cast; ring) n

/-- `U_{N−1}(−x) = (−1)^{N+1} U_{N−1}(x)`. -/
theorem cheb_neg (x : ℝ) (n : ℕ) : cheb (-x) n = (-1) ^ (n + 1) * cheb x n := by
  have : ∀ n, cheb (-x) n = (-1) ^ (n + 1) * cheb x n ∧
      cheb (-x) (n + 1) = (-1) ^ (n + 2) * cheb x (n + 1) := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [cheb_succ_succ, cheb_succ_succ, ih.1, ih.2]; ring
  exact (this n).1

/-- **Exterior:** `U_{N−1}(cosh κ) sinh κ = sinh Nκ`. -/
theorem cheb_cosh (κ : ℝ) (n : ℕ) : cheb (cosh κ) n * sinh κ = sinh (n * κ) := by
  have : ∀ n : ℕ, cheb (cosh κ) n * sinh κ = sinh (n * κ) ∧
      cheb (cosh κ) (n + 1) * sinh κ = sinh ((n + 1 : ℕ) * κ) := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [cheb_succ_succ]
      have e : sinh (((n + 1 + 1 : ℕ) : ℝ) * κ) =
          2 * cosh κ * sinh (((n + 1 : ℕ) : ℝ) * κ) - sinh ((n : ℝ) * κ) := by
        have a1 : ((n + 1 + 1 : ℕ) : ℝ) * κ = ((n + 1 : ℕ) : ℝ) * κ + κ := by push_cast; ring
        have a2 : (n : ℝ) * κ = ((n + 1 : ℕ) : ℝ) * κ - κ := by push_cast; ring
        rw [a1, a2, sinh_add, sinh_sub]; ring
      rw [e, ← ih.1, ← ih.2]; ring
  exact (this n).1

/-- **Interior:** `U_{N−1}(cos θ) sin θ = sin Nθ`. -/
theorem cheb_cos (θ : ℝ) (n : ℕ) : cheb (cos θ) n * sin θ = sin (n * θ) := by
  have : ∀ n : ℕ, cheb (cos θ) n * sin θ = sin (n * θ) ∧
      cheb (cos θ) (n + 1) * sin θ = sin ((n + 1 : ℕ) * θ) := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [cheb_succ_succ]
      have e : sin (((n + 1 + 1 : ℕ) : ℝ) * θ) =
          2 * cos θ * sin (((n + 1 : ℕ) : ℝ) * θ) - sin ((n : ℝ) * θ) := by
        have a1 : ((n + 1 + 1 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have a2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [a1, a2, sin_add, sin_sub]; ring
      rw [e, ← ih.1, ← ih.2]; ring
  exact (this n).1

/-! ## The matching and the transmission -/

/-- **The matching equations, solved.** Left of the barrier `ψ₀ = 1 + r`, `ψ₁ = z + r z̄`
(`z = c + is`, `|z| = 1`); the transfer `P` carries `(ψ₁, ψ₀)` to `(τ z, τ)`, `τ = t z^N`. Then
`τ (s(p₁₁ + p₂₂) + i(c(p₁₁ − p₂₂) + p₁₂ − p₂₁)) = 2s det P`. -/
theorem matching {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {r τ : ℂ}
    (e1 : (p11 : ℂ) * ((c + s * Complex.I) + r * (c - s * Complex.I)) + p12 * (1 + r) =
      τ * (c + s * Complex.I))
    (e2 : (p21 : ℂ) * ((c + s * Complex.I) + r * (c - s * Complex.I)) + p22 * (1 + r) = τ) :
    τ * (s * (p11 + p22) + Complex.I * (c * (p11 - p22) + p12 - p21)) =
      2 * s * (p11 * p22 - p12 * p21) := by
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  linear_combination (Complex.I * ((p21 : ℂ) * (c - s * Complex.I) + p22)) * e1
    - (Complex.I * ((p11 : ℂ) * (c - s * Complex.I) + p12)) * e2
    + Complex.I * (p21 : ℂ) * τ * hcs'
    + (τ * s * p11 + τ * s * p22 - τ * s ^ 2 * Complex.I * p21 - 2 * s * p11 * p22
      + 2 * s * p12 * p21) * Complex.I_sq


/-- The transmission of `N` barrier sites, as the law gives it: `T = 4s²/(4s² + V² u_N²)`. -/
def trans (s V u : ℝ) : ℝ := 4 * s ^ 2 / (4 * s ^ 2 + V ^ 2 * u ^ 2)

/-- **The transmission through `N = n + 1` barrier sites.** With the barrier transfer
`P = M^N` (`step_pow`, `M = !![E − V, −1; 1, 0]`, `E = 2c`), every solution of the matching
equations has `|τ|² = |t|² = 4s²/(4s² + V² U_{N−1}((E − V)/2)²)`. -/
theorem transmission {c s V : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (n : ℕ) {r τ : ℂ}
    (e1 : ((cheb ((2 * c - V) / 2) (n + 2) : ℝ) : ℂ) *
        ((c + s * Complex.I) + r * (c - s * Complex.I)) +
        ((-cheb ((2 * c - V) / 2) (n + 1) : ℝ) : ℂ) * (1 + r) = τ * (c + s * Complex.I))
    (e2 : ((cheb ((2 * c - V) / 2) (n + 1) : ℝ) : ℂ) *
        ((c + s * Complex.I) + r * (c - s * Complex.I)) +
        ((-cheb ((2 * c - V) / 2) n : ℝ) : ℂ) * (1 + r) = τ) :
    Complex.normSq τ = trans s V (cheb ((2 * c - V) / 2) (n + 1)) := by
  set x := (2 * c - V) / 2 with hx
  set u2 := cheb x (n + 2)
  set u1 := cheb x (n + 1)
  set u0 := cheb x n
  have hm := matching hcs e1 e2
  have hc := cassini x n
  have h2 : u2 = 2 * x * u1 - u0 := cheb_succ_succ x n
  have hdet : u2 * -u0 - -u1 * u1 = 1 := by rw [h2]; linear_combination hc
  set A := s * (u2 + -u0)
  set B := c * (u2 - -u0) + -u1 - u1
  have hin : ((s : ℂ) * ((u2 : ℂ) + ((-u0 : ℝ) : ℂ)) + Complex.I * ((c : ℂ) * ((u2 : ℂ) -
      ((-u0 : ℝ) : ℂ)) + ((-u1 : ℝ) : ℂ) - (u1 : ℂ))) = (A : ℂ) + (B : ℂ) * Complex.I := by
    simp only [A, B]; push_cast; ring
  have hdetC : ((u2 : ℂ) * ((-u0 : ℝ) : ℂ) - ((-u1 : ℝ) : ℂ) * (u1 : ℂ)) = ((1 : ℝ) : ℂ) := by
    rw [← hdet]; push_cast; ring
  rw [hin, hdetC] at hm
  have hn := congrArg Complex.normSq hm
  rw [map_mul, Complex.normSq_add_mul_I] at hn
  have hr : (2 * (s : ℂ) * ((1 : ℝ) : ℂ)) = ((2 * s : ℝ) : ℂ) := by push_cast; ring
  rw [hr, Complex.normSq_ofReal] at hn
  have hAB : A ^ 2 + B ^ 2 = 4 * s ^ 2 + V ^ 2 * u1 ^ 2 := by
    simp only [A, B]
    have hx' : 2 * x = 2 * c - V := by rw [hx]; ring
    rw [h2]
    linear_combination 4 * s ^ 2 * hc + u1 ^ 2 * (-V + 2 * c - 2) * (-V + 2 * c + 2) * hcs
      + u1 ^ 2 * (-V * c ^ 2 - V * s ^ 2 + 2 * c ^ 3 + 2 * c ^ 2 * x + 2 * c * s ^ 2 - 4 * c
        + 2 * s ^ 2 * x) * hx'
  have hpos : 0 < 4 * s ^ 2 + V ^ 2 * u1 ^ 2 := by positivity
  unfold trans
  rw [eq_div_iff hpos.ne', ← hAB]
  linarith [hn]

theorem trans_pos {s V u : ℝ} (hs : s ≠ 0) : 0 < trans s V u := by unfold trans; positivity

theorem trans_le_one {s V u : ℝ} (hs : s ≠ 0) : trans s V u ≤ 1 := by
  unfold trans; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (V * u)]

/-- **`R/T = V² u² / (4s²)`.** -/
theorem refl_ratio {s V u : ℝ} (hs : s ≠ 0) :
    (1 - trans s V u) / trans s V u = V ^ 2 * u ^ 2 / (4 * s ^ 2) := by
  unfold trans
  have : 0 < 4 * s ^ 2 := by positivity
  have : 0 < 4 * s ^ 2 + V ^ 2 * u ^ 2 := by positivity
  field_simp; ring

/-- **Null control: no barrier, full transmission.** -/
theorem no_barrier {s : ℝ} (hs : s ≠ 0) (u : ℝ) : trans s 0 u = 1 := by
  unfold trans; have : 0 < 4 * s ^ 2 := by positivity
  field_simp; ring

/-- **Exterior (the gap): `R/T = V² sinh² Nκ / (4s² sinh² κ)`.** -/
theorem gap_law {s V κ x : ℝ} (hs : s ≠ 0) (hκ : κ ≠ 0) (hx : x = cosh κ ∨ x = -cosh κ)
    (N : ℕ) : (1 - trans s V (cheb x N)) / trans s V (cheb x N) =
      V ^ 2 * sinh (N * κ) ^ 2 / (4 * s ^ 2 * sinh κ ^ 2) := by
  rw [refl_ratio hs]
  have hsk : sinh κ ≠ 0 := by rwa [ne_eq, sinh_eq_zero]
  have hu : cheb x N ^ 2 = cheb (cosh κ) N ^ 2 := by
    rcases hx with h | h
    · rw [h]
    · rw [h, cheb_neg, mul_pow, ← pow_mul, show (N + 1) * 2 = 2 * (N + 1) by ring, pow_mul]
      norm_num
  rw [hu, ← cheb_cosh κ N]
  field_simp

/-- **Boundary (the band edge): `R/T = V² N² / (4s²)`.** -/
theorem edge_law {s V x : ℝ} (hs : s ≠ 0) (hx : x = 1 ∨ x = -1) (N : ℕ) :
    (1 - trans s V (cheb x N)) / trans s V (cheb x N) = V ^ 2 * N ^ 2 / (4 * s ^ 2) := by
  rw [refl_ratio hs]
  have hu : cheb x N ^ 2 = (N : ℝ) ^ 2 := by
    rcases hx with h | h
    · rw [h, cheb_one]
    · rw [h, cheb_neg, cheb_one, mul_pow, ← pow_mul, show (N + 1) * 2 = 2 * (N + 1) by ring,
        pow_mul]
      norm_num
  rw [hu]

/-- **Interior (a band): `R/T = V² sin² Nθ / (4s² sin² θ)`, bounded in `N`, and `T = 1` exactly
when `sin Nθ = 0`.** -/
theorem interior_bounded {s V θ : ℝ} (hs : s ≠ 0) (hθ : sin θ ≠ 0) (N : ℕ) :
    (1 - trans s V (cheb (cos θ) N)) / trans s V (cheb (cos θ) N) =
        V ^ 2 * sin (N * θ) ^ 2 / (4 * s ^ 2 * sin θ ^ 2) ∧
      (1 - trans s V (cheb (cos θ) N)) / trans s V (cheb (cos θ) N) ≤
        V ^ 2 / (4 * s ^ 2 * sin θ ^ 2) := by
  rw [refl_ratio hs, ← cheb_cos θ N]
  have h1 : 0 < 4 * s ^ 2 * sin θ ^ 2 := by positivity
  constructor
  · field_simp
  · rw [show V ^ 2 * cheb (cos θ) N ^ 2 / (4 * s ^ 2) =
        V ^ 2 * (cheb (cos θ) N * sin θ) ^ 2 / (4 * s ^ 2 * sin θ ^ 2) by field_simp,
      cheb_cos θ N]
    apply div_le_div_of_nonneg_right _ h1.le
    nlinarith [sin_sq_le_one (N * θ), sq_nonneg V]

/-! ## The rapidity -/

/-- **`T = sech²(η/2)` and `R/T = sinh²(η/2)`**, `η = log((1 + √R)/(1 − √R))`. -/
theorem rapidity {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) :
    let η := CrossRatioInfo.logOdds (Real.sqrt (1 - T))
    T * cosh (η / 2) ^ 2 = 1 ∧ 1 - T = T * sinh (η / 2) ^ 2 := by
  intro η
  have hR : 0 ≤ 1 - T := by linarith
  have hq : Real.sqrt (1 - T) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hy : Real.sqrt (1 - T) = tanh (η / 2) := BoostTemperature.rapidity_half
    (by linarith [Real.sqrt_nonneg (1 - T)]) hq
  have hsq : Real.sqrt (1 - T) ^ 2 = 1 - T := Real.sq_sqrt hR
  rw [tanh_eq_sinh_div_cosh] at hy
  have hc : 0 < cosh (η / 2) := cosh_pos _
  have hcs : cosh (η / 2) ^ 2 - sinh (η / 2) ^ 2 = 1 := by rw [cosh_sq, sinh_sq]; ring
  have hs : sinh (η / 2) = Real.sqrt (1 - T) * cosh (η / 2) := by
    rw [hy]; field_simp
  have hT : T * cosh (η / 2) ^ 2 = 1 := by
    rw [hs] at hcs; nlinarith [hsq]
  refine ⟨hT, ?_⟩
  rw [hs, mul_pow, hsq]
  linear_combination (T - 1) * hT

/-- **`η` is the Hilbert distance from `ω` of the state of Bloch length `√R`** (and so its
inverse temperature, `FormTemperature.one_quantity`). -/
theorem rapidity_is_distance {T : ℝ} (hT0 : 0 < T) :
    CrossRatioInfo.logOdds (Real.sqrt (1 - T)) =
      HilbertDisk.hilbert (HilbertDisk.state (Real.sqrt (1 - T)) 0) HilbertDisk.omega := by
  have hq : Real.sqrt (1 - T) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  exact BoostTemperature.beta_is_distance (by ring) (Real.sqrt_nonneg _) hq

/-- **`T = 4f(1 − f)`, `f = e^η/(e^η + 1)`:** the transmission is four times the variance of the
two-level law at inverse temperature `η`. -/
theorem fermi {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) :
    let η := CrossRatioInfo.logOdds (Real.sqrt (1 - T))
    T = 4 * (exp η / (exp η + 1)) * (1 - exp η / (exp η + 1)) := by
  intro η
  have hR : 0 ≤ 1 - T := by linarith
  have hq : Real.sqrt (1 - T) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  obtain ⟨b1, b2⟩ := BoostTemperature.state_is_boost (Real.sqrt_nonneg (1 - T)) hq
  have he : 1 - exp η / (exp η + 1) = 1 / (exp η + 1) := by
    have : 0 < exp η + 1 := by positivity
    field_simp; ring
  rw [he, ← b1, ← b2]
  have hsq : Real.sqrt (1 - T) ^ 2 = 1 - T := Real.sq_sqrt hR
  linear_combination hsq

/-- **The decay is the rapidity up to a bounded amount:** `−log T = 2 log cosh(η/2)`, and
`η − 2 log 2 < −log T < η` when `T < 1`. -/
theorem neg_log_bounds {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    let η := CrossRatioInfo.logOdds (Real.sqrt (1 - T))
    (-log T) = 2 * log (cosh (η / 2)) ∧ η - 2 * log 2 < -log T ∧ -log T < η := by
  intro η
  have hT : T * cosh (η / 2) ^ 2 = 1 := (rapidity hT0 hT1.le).1
  have hc : 0 < cosh (η / 2) := cosh_pos _
  have hlog : -log T = 2 * log (cosh (η / 2)) := by
    have : T = (cosh (η / 2) ^ 2)⁻¹ := by
      field_simp; linarith
    rw [this, log_inv, log_pow]; push_cast; ring
  have hη : 0 < η := by
    have hR : 0 < Real.sqrt (1 - T) := Real.sqrt_pos.mpr (by linarith)
    have hq : Real.sqrt (1 - T) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    show 0 < Real.log ((1 + Real.sqrt (1 - T)) / (1 - Real.sqrt (1 - T)))
    apply Real.log_pos
    rw [one_lt_div (by linarith)]; linarith
  have hup : cosh (η / 2) < exp (η / 2) := by
    rw [cosh_eq]
    have : exp (-(η / 2)) < exp (η / 2) := exp_lt_exp.mpr (by linarith)
    linarith
  have hlo : exp (η / 2) / 2 < cosh (η / 2) := by
    rw [cosh_eq]; have := exp_pos (-(η / 2)); linarith
  refine ⟨hlog, ?_, ?_⟩
  · rw [hlog]
    have := log_lt_log (by positivity) hlo
    rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at this
    linarith
  · rw [hlog]
    have := log_lt_log hc hup
    rw [log_exp] at this
    linarith

/-- **In the gap, the rapidity grows with the barrier:**
`sinh²(η/2) · 4s² sinh² κ = V² sinh² Nκ`. -/
theorem gap_rapidity {s V κ x : ℝ} (hs : s ≠ 0) (hκ : κ ≠ 0) (hx : x = cosh κ ∨ x = -cosh κ)
    (N : ℕ) :
    let T := trans s V (cheb x N)
    let η := CrossRatioInfo.logOdds (Real.sqrt (1 - T))
    sinh (η / 2) ^ 2 * (4 * s ^ 2 * sinh κ ^ 2) = V ^ 2 * sinh (N * κ) ^ 2 := by
  intro T η
  have hT0 := trans_pos (V := V) (u := cheb x N) hs
  have hT1 := trans_le_one (V := V) (u := cheb x N) hs
  have h2 : 1 - T = T * sinh (η / 2) ^ 2 := (rapidity hT0 hT1).2
  have hg := gap_law (V := V) hs hκ hx N
  have hsk : sinh κ ≠ 0 := by rwa [ne_eq, sinh_eq_zero]
  have : sinh (η / 2) ^ 2 = (1 - T) / T := by
    rw [eq_div_iff hT0.ne']; linarith [h2]
  rw [this, hg]
  field_simp

/-- In the gap, a barrier of `N ≥ 1` sites reflects: `T < 1`. -/
theorem trans_lt_one {s V κ x : ℝ} (hs : s ≠ 0) (hV : V ≠ 0) (hκ : 0 < κ)
    (hx : x = cosh κ ∨ x = -cosh κ) {N : ℕ} (hN : 1 ≤ N) : trans s V (cheb x N) < 1 := by
  have hT0 : 0 < trans s V (cheb x N) := trans_pos hs
  have hg := gap_law (V := V) hs hκ.ne' hx N
  have hNk : 0 < (N : ℝ) * κ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hsN : 0 < sinh (N * κ) := sinh_pos_iff.mpr hNk
  have hpos : 0 < (1 - trans s V (cheb x N)) / trans s V (cheb x N) := by
    rw [hg]; positivity
  have := (div_pos_iff_of_pos_right hT0).mp hpos
  linarith

/-- **The decay rate in the gap is `2κ` per site, within fixed bounds.** With
`A² = V²/(4s² sinh² κ)` and `N ≥ 1`:
`2Nκ + log(A² (1 − e^{−2κ})²/4) ≤ −log T ≤ 2Nκ + log(1 + A²)`. -/
theorem gap_decay_bounds {s V κ x : ℝ} (hs : s ≠ 0) (hV : V ≠ 0) (hκ : 0 < κ)
    (hx : x = cosh κ ∨ x = -cosh κ) {N : ℕ} (hN : 1 ≤ N) :
    let A2 := V ^ 2 / (4 * s ^ 2 * sinh κ ^ 2)
    2 * N * κ + log (A2 * (1 - exp (-2 * κ)) ^ 2 / 4) ≤ -log (trans s V (cheb x N)) ∧
      -log (trans s V (cheb x N)) ≤ 2 * N * κ + log (1 + A2) := by
  intro A2
  set T := trans s V (cheb x N)
  have hT0 : 0 < T := trans_pos hs
  have hsk : 0 < sinh κ := sinh_pos_iff.mpr hκ
  have hA : 0 < A2 := by positivity
  have hg := gap_law (V := V) hs hκ.ne' hx N
  have hTe : 1 / T = 1 + A2 * sinh (N * κ) ^ 2 := by
    have : (1 - T) / T = A2 * sinh (N * κ) ^ 2 := by rw [hg]; simp only [A2]; field_simp
    rw [← this]; field_simp; ring
  have hlog : -log T = log (1 + A2 * sinh (N * κ) ^ 2) := by
    rw [← hTe, one_div, log_inv]
  have hNk : 0 ≤ (N : ℝ) * κ := by positivity
  rw [hlog]
  constructor
  · -- lower bound
    have hNκ : κ ≤ (N : ℝ) * κ := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hsN : exp (N * κ) * (1 - exp (-2 * κ)) / 2 ≤ sinh (N * κ) := by
      rw [sinh_eq]
      have : exp (-(N * κ)) ≤ exp (N * κ) * exp (-2 * κ) := by
        rw [← exp_add]; apply exp_le_exp.mpr; linarith
      linarith
    have he : 0 < 1 - exp (-2 * κ) := by
      have : exp (-2 * κ) < 1 := (exp_lt_exp.mpr (by linarith : -2 * κ < 0)).trans_eq exp_zero
      linarith
    have hpos : 0 < exp (N * κ) * (1 - exp (-2 * κ)) / 2 := by positivity
    have key : exp (2 * N * κ) * (A2 * (1 - exp (-2 * κ)) ^ 2 / 4) ≤
        1 + A2 * sinh (N * κ) ^ 2 := by
      have h2 : exp (2 * N * κ) = exp (N * κ) ^ 2 := by
        rw [← exp_nat_mul]; push_cast; ring_nf
      have := pow_le_pow_left₀ hpos.le hsN 2
      rw [h2]; nlinarith
    have hp : 0 < A2 * (1 - exp (-2 * κ)) ^ 2 / 4 := by positivity
    have := log_le_log (by positivity) key
    rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at this
    linarith
  · -- upper bound
    have hc : sinh (N * κ) ^ 2 ≤ exp (2 * N * κ) := by
      have h1 : sinh (N * κ) ≤ exp (N * κ) := by
        rw [sinh_eq]; have := exp_pos (-(N * κ)); have := exp_pos (N * κ); linarith
      have h0 : 0 ≤ sinh (N * κ) := sinh_nonneg_iff.mpr hNk
      have h2 : exp (2 * N * κ) = exp (N * κ) ^ 2 := by
        rw [← exp_nat_mul]; push_cast; ring_nf
      rw [h2]; exact pow_le_pow_left₀ h0 h1 2
    have h1 : (1 : ℝ) ≤ exp (2 * N * κ) := one_le_exp (by positivity)
    have key : 1 + A2 * sinh (N * κ) ^ 2 ≤ exp (2 * N * κ) * (1 + A2) := by nlinarith
    have := log_le_log (by positivity) key
    rw [log_mul (exp_pos _).ne' (by positivity), log_exp] at this
    linarith

/-- **The decay rate is `2κ` per site:** `−log T_N / N → 2κ`. -/
theorem gap_rate {s V κ x : ℝ} (hs : s ≠ 0) (hV : V ≠ 0) (hκ : 0 < κ)
    (hx : x = cosh κ ∨ x = -cosh κ) :
    Tendsto (fun N : ℕ => -log (trans s V (cheb x N)) / N) atTop (𝓝 (2 * κ)) := by
  set A2 := V ^ 2 / (4 * s ^ 2 * sinh κ ^ 2)
  set C1 := log (A2 * (1 - exp (-2 * κ)) ^ 2 / 4)
  set C2 := log (1 + A2)
  have hlim : ∀ C : ℝ, Tendsto (fun N : ℕ => 2 * κ + C / N) atTop (𝓝 (2 * κ)) := by
    intro C
    have := (tendsto_const_div_atTop_nhds_zero_nat C).const_add (2 * κ)
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim C1) (hlim C2)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have := (gap_decay_bounds hs hV hκ hx hN).1
    rw [le_div_iff₀ hNp]
    have e : (2 * κ + C1 / N) * N = 2 * N * κ + C1 := by field_simp
    rw [e]; exact this
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have := (gap_decay_bounds hs hV hκ hx hN).2
    rw [div_le_iff₀ hNp]
    have e : (2 * κ + C2 / N) * N = 2 * N * κ + C2 := by field_simp
    rw [e]; exact this

/-- **The tunnelling exponent is the growth rate of the Hilbert distance from `ω`:**
`η_N / N → 2κ`, `η_N = log((1 + √R_N)/(1 − √R_N))`. -/
theorem gap_distance_rate {s V κ x : ℝ} (hs : s ≠ 0) (hV : V ≠ 0) (hκ : 0 < κ)
    (hx : x = cosh κ ∨ x = -cosh κ) :
    Tendsto (fun N : ℕ => CrossRatioInfo.logOdds (Real.sqrt (1 - trans s V (cheb x N))) / N)
      atTop (𝓝 (2 * κ)) := by
  have hg := gap_rate hs hV hκ hx
  have h2 : Tendsto (fun N : ℕ => -log (trans s V (cheb x N)) / N + 2 * log 2 / N) atTop
      (𝓝 (2 * κ)) := by
    simpa using hg.add (tendsto_const_div_atTop_nhds_zero_nat (2 * log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hg h2
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨-, -, h⟩ := neg_log_bounds (trans_pos (V := V) (u := cheb x N) hs) (trans_lt_one hs hV hκ hx hN)
    exact div_le_div_of_nonneg_right h.le hNp.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨-, h, -⟩ := neg_log_bounds (trans_pos (V := V) (u := cheb x N) hs) (trans_lt_one hs hV hκ hx hN)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hNp.le

/-! ## The coherent path -/

/-- **The scattering angle is the Gudermannian of the rapidity:** `θ = arcsin(tanh(η/2))` has
`cos² θ = T`. -/
theorem coherent_angle {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) :
    let η := CrossRatioInfo.logOdds (Real.sqrt (1 - T))
    cos (arcsin (tanh (η / 2))) ^ 2 = T := by
  intro η
  have hR : 0 ≤ 1 - T := by linarith
  have hq : Real.sqrt (1 - T) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hy : Real.sqrt (1 - T) = tanh (η / 2) := BoostTemperature.rapidity_half
    (by linarith [Real.sqrt_nonneg (1 - T)]) hq
  rw [← hy, cos_arcsin, Real.sq_sqrt (by nlinarith [Real.sq_sqrt hR, Real.sqrt_nonneg (1 - T)]),
    Real.sq_sqrt hR]
  ring

end

end ObeliskV6.Analysis.Tunnelling
