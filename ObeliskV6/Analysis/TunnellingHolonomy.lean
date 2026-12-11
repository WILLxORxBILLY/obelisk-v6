import Mathlib
import ObeliskV6.Analysis.Tunnelling
import ObeliskV6.Bridges.PortTransport

/-!
# Transmits or tunnels: the stratum of the holonomy

Mathlib. On `Analysis.Tunnelling` (the scattering reading: a tight-binding seam, leads at energy
`E = 2c`, `c = cos k`, `s = sin k ≠ 0`) and `Bridges.PortTransport` (transport between cells
sharing a port, curvature as holonomy). **Reading:** a chain of scatterers between the two leads is
a product of step transfers, a holonomy `P ∈ SL(2, ℝ)` acting on `(ψ_n, ψ_{n−1})`; a loop of cells
of `PortTransport`, with real ports, is read as one such scatterer, and `N` of them in series as
`P^N`. This adds the scattering model of `Tunnelling`; the transports are `PortTransport`'s.

**1. Transmission is the distance the holonomy moves the lead's form.** The lead step
`L = !![2c, −1; 1, 0]` has the form `Q_L = ⟨1, −c, 0⟩` (`Tunnelling.stepForm`, `leadForm_eq`),
`det Q_L = s²`. For any holonomy `P` with `det P = 1` the matching (`Tunnelling.matching`) gives
`T · (4s² + X(P)) = 4s²` (`transmission_general`), with
`X(P) = (p₁₁ − p₂₂ + c(p₁₂ − p₂₁))² + s²(p₁₂ + p₂₁)²`, so `R/T = X/(4s²)`; and
`⟨Q_L, Pᵀ Q_L P⟩ = s² + X/2`, `det(Pᵀ Q_L P) = s²` (`lead_pairing`). So `1/T = (1 + cosh d)/2`,
`cosh d = ⟨Q_L, Pᵀ Q_L P⟩ / det Q_L`: `d` is the hyperbolic distance the holonomy moves the lead's
point of the disc of forms, and `R/T = sinh²(d/2)` (`inv_trans_cosh`). It is `Tunnelling`'s `η`.

**2. Resonance is the chain's form a multiple of the lead's** (`resonance_iff`). `T = 1` exactly
when `PL = LP`, exactly when `Q_P = p₂₁ Q_L`: the holonomy fixes the lead's point of the disc. Then
`det Q_P = p₂₁² s² ≥ 0` (`resonance_interior`): a resonant holonomy other than `±1` is elliptic, in
the interior stratum, with the lead's centre. The interior is necessary, not sufficient
(`elliptic_not_resonant`: the rotation `!![0, −1; 1, 0]`, elliptic with another centre, has
`X = 4c²`, so `T < 1` at every energy `E = 2c ≠ 0`; at `E = 0` it is resonant).

**3. A chain of `N` equal links** (`chain_law`). `X` depends only on the traceless part of `P`, and
`H^N = u_N H − u_{N−1}` (`pow_cheb`, Cayley–Hamilton), `u_N = U_{N−1}(tr H/2)`; so
`X(H^N) = u_N² X(H)`: **`R/T` of `N` links is `U_{N−1}(tr H/2)²` times that of one**, for every
holonomy `H`. By the stratum of `H` (`det Q_H = 1 − (tr H/2)²`, `Tunnelling.stepForm_det`):
interior, bounded with resonances; boundary, `N²`; exterior, `tr H/2 = ±cosh κ`,
`R/T = (sinh² Nκ / sinh² κ) X(H)/(4s²)` (`chain_gap`), so the decay is the hyperbolic holonomy's
translation length `2κ` per link (`Tunnelling.gap_decay_bounds` is the case of one barrier site).

**4. `PortTransport`'s three shapes are the three behaviours.**
* A star of cells is flat: `H = 1`, `Q_H = 0`, it transmits fully.
* A triangle has `tr H = 0` (`triangle_trace`), so `det Q_H = 1`: interior. Two triangles in
  series are `H² = −1` (`PortTransport.triangle_sq`): full transmission
  (`triangle_pair_transmits`).
* A square has `tr H = −(x + 1/x)`, `x = [a,b][c,d]/([a,d][b,c])` (`PortTransport.square_trace`),
  so `det Q_H = −(x − 1/x)²/4 ≤ 0` (`square_stratum`): the exterior, except the flat harmonic
  square `x = 1`. For `x > 0`, `tr H/2 = −cosh(log x)` (`square_rapidity`): a chain of squares
  tunnels at `2|log x|` per loop, twice the log of the cross-ratio of its four ports.

**What is known and what is added.** Resonant tunnelling through double barriers: Tsu and Esaki,
Appl. Phys. Lett. 22 (1973) 562; Ricco and Azbel, Phys. Rev. B 29 (1984) 1970. Transfer matrices
in `SU(1,1)` acting on the unit disc, `T = 1` exactly when the transfer in the lead's wave basis is
a pure phase, and the transmission as the displacement of the disc's centre: Monzón, Sánchez-Soto
et al., Opt. Commun. (1999); Sánchez-Soto, Monzón, Barriuso, Cariñena, Phys. Rep. (2012). The
`N`-period law: Abelès; Griffiths and Steinke, Am. J. Phys. 69 (2001). Added here, the reading:
resonance as the proportionality `Q_P ∝ Q_L` of the chain's own form to the lead's, the distance
as the Lorentz pairing of the forms, and `PortTransport`'s star, triangle and square as scatterers,
with the square's tunnelling rate its log cross-ratio. Real ports only: for complex ports
(`SelfDualHolonomy`, `SL(2, ℂ)`) the trace classification carries over, the lossless scattering
does not (it needs a real, or `SU(1,1)`, transfer).
-/

namespace ObeliskV6.Analysis.TunnellingHolonomy

open Real ObeliskV6.Analysis.Information ObeliskV6.Analysis.Tunnelling

noncomputable section

/-! ## Transmission of any holonomy -/

/-- `4s² · R/T` of the holonomy `!![p₁₁, p₁₂; p₂₁, p₂₂]`. -/
def excess (c s p11 p12 p21 p22 : ℝ) : ℝ :=
  (p11 - p22 + c * (p12 - p21)) ^ 2 + s ^ 2 * (p12 + p21) ^ 2

/-- **The transmission of any holonomy:** `T · (4s² + X) = 4s²`. -/
theorem transmission_general {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hdet : p11 * p22 - p12 * p21 = 1) {r τ : ℂ}
    (e1 : (p11 : ℂ) * ((c + s * Complex.I) + r * (c - s * Complex.I)) + p12 * (1 + r) =
      τ * (c + s * Complex.I))
    (e2 : (p21 : ℂ) * ((c + s * Complex.I) + r * (c - s * Complex.I)) + p22 * (1 + r) = τ) :
    Complex.normSq τ * (4 * s ^ 2 + excess c s p11 p12 p21 p22) = 4 * s ^ 2 := by
  have hm := matching hcs e1 e2
  set A := s * (p11 + p22)
  set B := c * (p11 - p22) + p12 - p21
  have hin : ((s : ℂ) * ((p11 : ℂ) + p22) + Complex.I * ((c : ℂ) * ((p11 : ℂ) - p22) + p12 - p21))
      = (A : ℂ) + (B : ℂ) * Complex.I := by simp only [A, B]; push_cast; ring
  have hd : (2 * (s : ℂ) * ((p11 : ℂ) * p22 - p12 * p21)) = ((2 * s : ℝ) : ℂ) := by
    have : ((p11 * p22 - p12 * p21 : ℝ) : ℂ) = 1 := by rw [hdet]; simp
    push_cast at this ⊢; rw [this]; ring
  rw [hin, hd] at hm
  have hn := congrArg Complex.normSq hm
  rw [map_mul, Complex.normSq_add_mul_I, Complex.normSq_ofReal] at hn
  have hAB : A ^ 2 + B ^ 2 = 4 * s ^ 2 + excess c s p11 p12 p21 p22 := by
    simp only [A, B, excess]
    linear_combination (-2 * c ^ 2 + 2 * s ^ 2 + 2) * hdet
      + (p11 ^ 2 - p12 ^ 2 - p21 ^ 2 + p22 ^ 2 - 2) * hcs
  rw [← hAB]; linarith

theorem excess_nonneg (c s p11 p12 p21 p22 : ℝ) : 0 ≤ excess c s p11 p12 p21 p22 := by
  unfold excess; positivity

/-- The lead's form: `Q_L = stepForm (2c) (−1) 1 0 = ⟨1, −c, 0⟩`. -/
theorem leadForm_eq (c : ℝ) : stepForm (2 * c) (-1) 1 0 = ⟨1, -c, 0⟩ := by
  simp only [stepForm, HilbertDisk.F.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- `Pᵀ Q P` for `Q = tI + xX + zZ`, as a form. -/
def pull (p11 p12 p21 p22 : ℝ) (Q : HilbertDisk.F) : HilbertDisk.F :=
  let a := Q.t + Q.z
  let b := Q.x
  let d := Q.t - Q.z
  let s11 := p11 * (a * p11 + b * p21) + p21 * (b * p11 + d * p21)
  let s12 := p11 * (a * p12 + b * p22) + p21 * (b * p12 + d * p22)
  let s22 := p12 * (a * p12 + b * p22) + p22 * (b * p12 + d * p22)
  ⟨(s11 + s22) / 2, s12, (s11 - s22) / 2⟩

/-- **The transmission is the Lorentz pairing of the lead's form with its image:**
`⟨Q_L, Pᵀ Q_L P⟩ = s² + X/2`, and `det (Pᵀ Q_L P) = det Q_L = s²`. -/
theorem lead_pairing {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hdet : p11 * p22 - p12 * p21 = 1) :
    HilbertDisk.lor ⟨1, -c, 0⟩ (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) =
        s ^ 2 + excess c s p11 p12 p21 p22 / 2 ∧
      (pull p11 p12 p21 p22 ⟨1, -c, 0⟩).det = s ^ 2 ∧ (⟨1, -c, 0⟩ : HilbertDisk.F).det = s ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [HilbertDisk.lor, pull, excess]
    linear_combination (1 - c ^ 2) * hdet
      + (-p12 ^ 2 / 2 - p12 * p21 - p21 ^ 2 / 2 - 1) * hcs
  · simp only [HilbertDisk.F.det, pull]
    linear_combination (-c ^ 2 * p11 * p22 + c ^ 2 * p12 * p21 - c ^ 2 + p11 * p22 - p12 * p21 + 1)
      * hdet - hcs
  · simp only [HilbertDisk.F.det]; linear_combination -hcs

/-- **`1/T = (1 + cosh d)/2`**, `cosh d = ⟨Q_L, Pᵀ Q_L P⟩ / det Q_L`. -/
theorem inv_trans_cosh {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hdet : p11 * p22 - p12 * p21 = 1)
    (hT : T * (4 * s ^ 2 + excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
    1 / T = (1 + HilbertDisk.lor ⟨1, -c, 0⟩ (pull p11 p12 p21 p22 ⟨1, -c, 0⟩) / s ^ 2) / 2 := by
  rw [(lead_pairing hcs hdet).1]
  have hs2 : 0 < s ^ 2 := by positivity
  have hX := excess_nonneg c s p11 p12 p21 p22
  have hT0 : T ≠ 0 := by
    intro h; rw [h] at hT; linarith
  field_simp
  linear_combination -hT

/-! ## Resonance -/

/-- **Resonance:** `X = 0` exactly when the holonomy commutes with the lead step, exactly when its
form is `p₂₁` times the lead's. -/
theorem resonance_iff {c s p11 p12 p21 p22 : ℝ} (hs : s ≠ 0) :
    (excess c s p11 p12 p21 p22 = 0 ↔
      (!![p11, p12; p21, p22] : Matrix (Fin 2) (Fin 2) ℝ) * !![2 * c, -1; 1, 0] =
        !![2 * c, -1; 1, 0] * !![p11, p12; p21, p22]) ∧
    (excess c s p11 p12 p21 p22 = 0 ↔
      stepForm p11 p12 p21 p22 = ⟨p21 * 1, p21 * -c, p21 * 0⟩) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have key : excess c s p11 p12 p21 p22 = 0 ↔
      p12 + p21 = 0 ∧ p11 - p22 + c * (p12 - p21) = 0 := by
    unfold excess
    constructor
    · intro h
      have h1 : (p11 - p22 + c * (p12 - p21)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (p11 - p22 + c * (p12 - p21)), sq_nonneg (p12 + p21),
          mul_nonneg hs2.le (sq_nonneg (p12 + p21))]
      have h2 : (p12 + p21) ^ 2 = 0 := by
        have : s ^ 2 * (p12 + p21) ^ 2 = 0 := by nlinarith [sq_nonneg (p11 - p22 + c * (p12 - p21))]
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hs2.ne'
        · exact h
      exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2,
        pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]; ring
  constructor
  · rw [key]
    constructor
    · rintro ⟨h1, h2⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | linear_combination h1 | linear_combination -h1 | linear_combination h2
          | linear_combination -h2 | linear_combination h2 + c * h1
          | linear_combination -h2 - c * h1 | linear_combination h2 - c * h1
          | linear_combination -h2 + c * h1
    · intro h
      have e01 := congrFun (congrFun h 0) 0
      have e10 := congrFun (congrFun h 1) 0
      have e11 := congrFun (congrFun h 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e10 e11
      have h1 : p12 + p21 = 0 := by linarith
      exact ⟨h1, by linear_combination -e10 + c * h1⟩
  · rw [key]
    simp only [stepForm, HilbertDisk.F.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linear_combination -h1 / 2, by linear_combination -h2 / 2 + c * h1 / 2,
        by linear_combination h1 / 2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by linear_combination 2 * h3, by linear_combination -2 * h2 + 2 * c * h3⟩

/-- **A resonant holonomy is in the interior stratum** (or is `±1`): `det Q_P = p₂₁² s²`. -/
theorem resonance_interior {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (h : excess c s p11 p12 p21 p22 = 0) :
    (stepForm p11 p12 p21 p22).det = p21 ^ 2 * s ^ 2 := by
  rw [((resonance_iff hs).2.mp h)]
  simp only [HilbertDisk.F.det]; linear_combination -p21 ^ 2 * hcs

/-- **The interior is not enough:** the rotation `!![0, −1; 1, 0]` (`tr = 0`, interior) has
`X = 4c²`, so `T < 1` for leads with `c ≠ 0`. -/
theorem elliptic_not_resonant (c s : ℝ) :
    excess c s 0 (-1) 1 0 = 4 * c ^ 2 ∧ (stepForm 0 (-1) 1 0).det = 1 := by
  constructor
  · unfold excess; ring
  · simp only [HilbertDisk.F.det, stepForm]; ring

/-! ## A chain of equal links -/

/-- **Cayley–Hamilton for a link:** `H^{n+1} = u_{n+1} H − u_n`, `u = U(tr H/2)`. -/
theorem pow_cheb {h11 h12 h21 h22 : ℝ} (hdet : h11 * h22 - h12 * h21 = 1) (n : ℕ) :
    (!![h11, h12; h21, h22] : Matrix (Fin 2) (Fin 2) ℝ) ^ (n + 1) =
      !![cheb ((h11 + h22) / 2) (n + 1) * h11 - cheb ((h11 + h22) / 2) n,
          cheb ((h11 + h22) / 2) (n + 1) * h12;
        cheb ((h11 + h22) / 2) (n + 1) * h21,
          cheb ((h11 + h22) / 2) (n + 1) * h22 - cheb ((h11 + h22) / 2) n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [cheb]
  | succ n ih =>
    have e : cheb ((h11 + h22) / 2) (n + 1 + 1) =
        2 * ((h11 + h22) / 2) * cheb ((h11 + h22) / 2) (n + 1) - cheb ((h11 + h22) / 2) n :=
      cheb_succ_succ _ _
    rw [pow_succ, ih, e]
    generalize cheb ((h11 + h22) / 2) (n + 1) = u
    generalize cheb ((h11 + h22) / 2) n = w
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | (linear_combination -u * hdet)

/-- **`X` sees only the traceless part:** `X(uH − w) = u² X(H)`. -/
theorem excess_affine (c s h11 h12 h21 h22 u w : ℝ) :
    excess c s (u * h11 - w) (u * h12) (u * h21) (u * h22 - w) =
      u ^ 2 * excess c s h11 h12 h21 h22 := by
  unfold excess; ring

/-- **The chain law:** `N = n + 1` equal links have `X(H^N) = U_{N−1}(tr H/2)² X(H)`. -/
theorem chain_law (c s h11 h12 h21 h22 : ℝ) (n : ℕ) :
    let x := (h11 + h22) / 2
    excess c s (cheb x (n + 1) * h11 - cheb x n) (cheb x (n + 1) * h12)
        (cheb x (n + 1) * h21) (cheb x (n + 1) * h22 - cheb x n) =
      cheb x (n + 1) ^ 2 * excess c s h11 h12 h21 h22 :=
  excess_affine c s h11 h12 h21 h22 _ _

/-- **A hyperbolic link, `tr H/2 = ±cosh κ`:**
`X(H^N) sinh² κ = sinh² Nκ · X(H)`. -/
theorem chain_gap {c s h11 h12 h21 h22 κ : ℝ}
    (hx : (h11 + h22) / 2 = cosh κ ∨ (h11 + h22) / 2 = -cosh κ) (N : ℕ) :
    cheb ((h11 + h22) / 2) N ^ 2 * excess c s h11 h12 h21 h22 * sinh κ ^ 2 =
      sinh (N * κ) ^ 2 * excess c s h11 h12 h21 h22 := by
  have hu : cheb ((h11 + h22) / 2) N ^ 2 = cheb (cosh κ) N ^ 2 := by
    rcases hx with h | h
    · rw [h]
    · rw [h, cheb_neg, mul_pow, ← pow_mul, show (N + 1) * 2 = 2 * (N + 1) by ring, pow_mul]
      norm_num
  rw [hu, ← cheb_cosh κ N]; ring

/-! ## The shapes of `PortTransport` as scatterers -/

open Obelisk.ExteriorField ObeliskV6.Bridges.PortTransport

/-- **A triangle of cells has trace `0`:** its form has `det = 1`, the interior. -/
theorem triangle_trace (a b c : Port ℝ) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) : trace2 (triangleHol a b c) = 0 := by
  have hba : bracket b a ≠ 0 := fun h => hab (by simp only [bracket] at h ⊢; linarith)
  have hcb : bracket c b ≠ 0 := fun h => hbc (by simp only [bracket] at h ⊢; linarith)
  have hac : bracket a c ≠ 0 := fun h => hca (by simp only [bracket] at h ⊢; linarith)
  cases a; cases b; cases c
  simp only [bracket] at *
  simp only [trace2, triangleHol, transport, addP, smulP, bracket]
  field_simp
  ring

/-- **Two triangles in series transmit fully:** `H² = −1` has `X = 0`. -/
theorem triangle_pair_transmits (c s : ℝ) : excess c s (-1) 0 0 (-1) = 0 := by
  unfold excess; ring

/-- **A square of cells is in the exterior** unless it is the flat harmonic square:
with `x = [a,b][c,d]/([a,d][b,c])`, `1 − (tr H/2)² = −(x − 1/x)²/4`. -/
theorem square_stratum (a b c d : Port ℝ) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hcd : bracket c d ≠ 0) (hda : bracket d a ≠ 0) :
    let x := bracket a b * bracket c d / (bracket a d * bracket b c)
    trace2 (squareHol a b c d) = -(x + 1 / x) ∧
      1 - (trace2 (squareHol a b c d) / 2) ^ 2 = -((x - 1 / x) ^ 2) / 4 := by
  intro x
  have had : bracket a d ≠ 0 := fun h => hda (by simp only [bracket] at h ⊢; linarith)
  have hsq := square_trace a b c d hab hbc hcd hda
  have hP : bracket a b * bracket c d ≠ 0 := mul_ne_zero hab hcd
  have hQ : bracket a d * bracket b c ≠ 0 := mul_ne_zero had hbc
  have htr : trace2 (squareHol a b c d) = -(x + 1 / x) := by
    simp only [x]
    field_simp
    field_simp at hsq
    linear_combination hsq
  refine ⟨htr, ?_⟩
  rw [htr]
  have hx : x ≠ 0 := div_ne_zero hP hQ
  field_simp
  ring

/-- **A chain of squares tunnels at twice the log cross-ratio:** for `x > 0`,
`tr H/2 = −cosh(log x)`, so the link is hyperbolic with `κ = |log x|` unless `x = 1`. -/
theorem square_rapidity {x : ℝ} (hx : 0 < x) : -(x + 1 / x) / 2 = -cosh (log x) := by
  rw [cosh_eq, exp_neg, exp_log hx]; field_simp

end

end ObeliskV6.Analysis.TunnellingHolonomy
