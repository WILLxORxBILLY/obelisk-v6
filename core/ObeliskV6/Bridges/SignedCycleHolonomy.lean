import ObeliskV6.Forms.SignedCycle
import ObeliskV6.Bridges.PortTransport
import ObeliskV6.Forms.Gauss

/-!
# Join: the saturated signed cycle is a discrete rotation that closes with `−1`, and its two
# dualities' ports make the flat square of cells

Lean core only. Joins `Forms.SignedCycle` (the signed cycle of ports, its sums of squares and
saturation) to `Bridges.PortTransport` (the holonomy of the transport between cells), to
`Obelisk.Readings.Dynamics.FrameHolonomy` (loop frames, a calibration and a sign) and to the closed
port loops of `engine/dynamics/port_loops.py` (`e^{−iπZ/4}`).

**1. The tested pairs** (`square_tested`, completing `SignedCycle.square_saturated`): at saturation
of the square (`sU₂ = U₁ + U₃`, `sU₄ = U₃ − U₁`, `A₁₃ = 0`) the tested pairs sit at
`C = ±cos(π/4)`: `s A₁₂ = s A₂₃ = s A₃₄ = 2`, `s A₁₄ = −2`.

**2. Saturation is a discrete rotation.** `rotation_closes_square`: a sequence `x₀, x₁, …` with
`s xₖ₊₁ = xₖ + xₖ₊₂` for a central `s` with `s² = 2` (`2 cos(π/4)`) has `xₖ₊₄ = −xₖ`;
`rotation_closes_triangle`: with `xₖ₊₁ = xₖ + xₖ₊₂` (`2 cos(π/3) = 1`), `xₖ₊₃ = −xₖ`.
`square_recursion`: the saturated square is such a sequence, `U₁, U₂, U₃, U₄, −U₁` (`sU₃ = U₂ + U₄`
needs `2` cancellable, as in `square_saturated`), and the saturated triangle `U₁, U₂, U₃, −U₁`
(`SignedCycle.triangle_saturated`'s `U₂ = U₁ + U₃`) is the other: **going round the saturated
`n`-cycle (`n = 3, 4`) returns `−1`**: `cycle_closes_square`, `cycle_closes_triangle`. That `−1` is
the cycle's sign class `∏ εᵢ = −1` (`SignedCycle.sign_class_invariant`) and, read as a loop frame,
the reflection `η = −1` of `FrameHolonomy`; it is what makes the classical maximum `n − 2`
(`SignedCycle.frustration`).

**3. Two steps are a quarter turn.** In the square, two steps send `Γ₀ = U₁` to `Γ₁ = U₃`, and two
more send `Γ₁` to `−Γ₀` (`cycle_closes_square`): a map of order four on the plane of `Γ₀, Γ₁`, a quarter turn. It is the
quarter turn the closed port loop of `port_loops.py` applies (`e^{−iπZ/4}`, there about `Z`), and
the shape of `PortTransport`'s triangle holonomy (`H² = −1`, swapping the base cell's two ports,
`triangle_sq`, `triangle_flips`).

**4. The two dualities' ports make the flat square of cells** (`dualities_flat_square`). Saturation
gives two anticommuting involutions; on the real slice they are `Z` and `X` up to a change of frame,
with ports `0 = (0, 1)`, `∞ = (1, 0)` and `±1 = (1, ±1)`. The square of cells
`{∞, 1} → {1, 0} → {0, −1} → {−1, ∞}`, with `Z`'s two ports opposite each other, is exactly
`PortTransport`'s flat square (`square_flat`): its holonomy is `−1`. So the angle `π/4` of the
signed cycle, the sign `−1` that closes it, and the flat square of the transport are one datum: the
harmonic quadruple of two anticommuting dualities.

**5. A fair triangle of ports forces the phase `π/4`** (`branch-gaps.md` item 71, rank one on a
qubit). Three port directions `v₁, v₂, v₃ ∈ ℚ(i)²` with norms `nᵢ = |vᵢ|²` and overlaps
`gᵢⱼ = ⟨vᵢ, vⱼ⟩`; the loop's return amplitude is the Bargmann product `B = g₁₂ g₂₃ g₃₁` (the return
map `P₁P₃P₂P₁` on the line of `v₁`, up to the norms). `gram_two`: three vectors of a
two-dimensional space have vanishing Gram determinant,
`n₁n₂n₃ + 2 Re B − n₁|g₂₃|² − n₂|g₃₁|² − n₃|g₁₂|² = 0`: the complete carrier, `d = 2r`.
`fair_triangle`: if the triangle is fair, each overlap `|gᵢⱼ|² = nᵢnⱼ/2` (`pᵢⱼ = ½`), then
`4 Re B = n₁n₂n₃` and `2 (Re B)² = |B|²`: **`B` has phase exactly `±π/4`** (`Re B > 0`,
`(Re B)² = (Im B)²`). `fair_example`: `(1, 0), (1, 1), (1, i)` is such a triangle, with `B = 1 + i`.
This is the phase of the closed port loop of `port_loops.py` (its three readings `Z`, `X`, `Y`
pairwise anticommute, so each overlap is `½`, and its loop is `e^{−iπZ/4}`, eigenphases `∓π/4`).
It is a loop phase, kept distinct from the cone's 45° meridian. The realisability law
`Re H ≥ qI` and the dimension count `d_min = 2r + rank(Re H − qI)` of item 71 are not proved here.
-/
namespace ObeliskV6.Bridges.SignedCycleHolonomy

open Lean.Grind
open ObeliskV6.Forms.SignedCycle (A ma)

variable {R : Type} [Ring R]

/-! ## 1. The tested pairs -/

theorem square_tested (U : Nat → R) (s : R) (hs : ∀ x : R, s * x = x * s)
    (h1 : U 1 * U 1 = 1) (h3 : U 3 * U 3 = 1) (h13 : A U 1 3 = 0)
    (l1 : s * U 2 = U 1 + U 3) (l2 : s * U 4 = U 3 - U 1) :
    s * A U 1 2 = 2 ∧ s * A U 2 3 = 2 ∧ s * A U 3 4 = 2 ∧ s * A U 1 4 = -2 := by
  have c : ∀ a b : R, a * (s * b) = s * (a * b) := fun a b => by rw [← ma, ← hs a, ma]
  have k : U 1 * U 3 + U 3 * U 1 = 0 := h13
  have e2 : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  have sA : ∀ i j, s * A U i j = U i * (s * U j) + (s * U j) * U i := fun i j => by
    simp only [A, Semiring.left_distrib, c, ma]
  have sA' : ∀ i j, s * A U i j = (s * U i) * U j + U j * (s * U i) := fun i j => by
    simp only [A, Semiring.left_distrib, c, ma] <;> grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sA, l1]; simp only [Semiring.left_distrib, Semiring.right_distrib, h1]; rw [e2]; grind
  · rw [sA', l1]; simp only [Semiring.left_distrib, Semiring.right_distrib, h3]; rw [e2]; grind
  · rw [sA, l2]; simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
      Ring.neg_mul, Ring.mul_neg, h3]; rw [e2]; grind
  · rw [sA, l2]; simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
      Ring.neg_mul, Ring.mul_neg, h1]; rw [e2]; grind

/-! ## 2. Saturation is a discrete rotation -/

/-- `2 cos(π/4) = s`: the rotation closes with `−1` after four steps. -/
theorem rotation_closes_square (x : Nat → R) (s : R)
    (hss : s * s = 2) (hrec : ∀ k, s * x (k + 1) = x k + x (k + 2)) (k : Nat) :
    x (k + 4) = -x k := by
  have r0 := hrec k
  have r1 := hrec (k + 1)
  have r2 := hrec (k + 2)
  have e2 : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  have sx : s * (s * x (k + 1)) = x (k + 1) + x (k + 1) := by rw [← ma, hss, e2]; grind
  -- x(k+2) = s x(k+1) − x k; x(k+3) = s x(k+2) − x(k+1); x(k+4) = s x(k+3) − x(k+2)
  have a2 : x (k + 2) = s * x (k + 1) - x k := by grind
  have a3 : x (k + 3) = s * x (k + 2) - x (k + 1) := by grind
  have a4 : x (k + 4) = s * x (k + 3) - x (k + 2) := by grind
  have b3 : x (k + 3) = x (k + 1) - s * x k := by
    rw [a3, a2]; simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg, sx]; grind
  rw [a4, b3, a2]
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]
  have ssx : s * (s * x k) = x k + x k := by rw [← ma, hss, e2]; grind
  rw [ssx]; grind

/-- `2 cos(π/3) = 1`: the rotation closes with `−1` after three steps. -/
theorem rotation_closes_triangle (x : Nat → R) (hrec : ∀ k, x (k + 1) = x k + x (k + 2))
    (k : Nat) : x (k + 3) = -x k := by
  have r0 := hrec k
  have r1 := hrec (k + 1)
  grind

/-- **The saturated triangle closes with `−1`:** with `U₂ = U₁ + U₃` and the next step
`U₃ = U₂ + U₄`, `U₄ = −U₁`. -/
theorem cycle_closes_triangle (U : Nat → R) (hsat : U 2 = U 1 + U 3) (hnext : U 3 = U 2 + U 4) :
    U 4 = -U 1 := by
  grind

/-- **The saturated square closes with `−1`:** the next step `sU₄ = U₃ + U₅` gives `U₅ = −U₁`. -/
theorem cycle_closes_square (U : Nat → R) (s : R) (l2 : s * U 4 = U 3 - U 1)
    (hnext : s * U 4 = U 3 + U 5) : U 5 = -U 1 := by
  grind

/-- The saturated square satisfies the rotation's middle step `s U₃ = U₂ + U₄`. -/
theorem square_recursion (U : Nat → R) (s : R) (hss : s * s = 2)
    (two : ∀ x y : R, x + x = y + y → x = y)
    (l1 : s * U 2 = U 1 + U 3) (l2 : s * U 4 = U 3 - U 1) : s * U 3 = U 2 + U 4 := by
  have e2 : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  -- s (U₂ + U₄) = 2 U₃, so 2 (U₂ + U₄) = s (2 U₃) = 2 (s U₃)
  have h : s * (U 2 + U 4) = U 3 + U 3 := by rw [Semiring.left_distrib, l1, l2]; grind
  have h' : s * (s * (U 2 + U 4)) = (U 2 + U 4) + (U 2 + U 4) := by rw [← ma, hss, e2]; grind
  rw [h] at h'
  apply two
  rw [← h', Semiring.left_distrib]

/-! ## 4. The two dualities' ports make the flat square of cells -/

section Flat
open Obelisk.ExteriorField ObeliskV6.Bridges.PortTransport

/-- The ports of `Z` (`∞ = (1, 0)`, `0 = (0, 1)`) and of `X` (`1 = (1, 1)`, `−1 = (1, −1)`). -/
def pInf : Port Rat := ⟨1, 0⟩
def pZero : Port Rat := ⟨0, 1⟩
def pOne : Port Rat := ⟨1, 1⟩
def pMinus : Port Rat := ⟨1, -1⟩

/-- **The flat square.** The square of cells `{∞, 1} → {1, 0} → {0, −1} → {−1, ∞}`, with `Z`'s
ports opposite, has holonomy `−1`. -/
theorem dualities_flat_square (v : Port Rat) : squareHol pInf pOne pZero pMinus v = negP v := by
  apply square_flat <;> simp only [bracket, pInf, pOne, pZero, pMinus] <;> grind

end Flat

/-! ## 5. A fair triangle of ports forces the phase `π/4` -/

section Fair
open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (conj normSq I)

/-- `⟨v, w⟩ = conj(v₁) w₁ + conj(v₂) w₂`. -/
def ip (v1 v2 w1 w2 : GQ) : GQ := conj v1 * w1 + conj v2 * w2

/-- **Three vectors of a two-dimensional space have vanishing Gram determinant.** -/
theorem gram_two (a1 a2 b1 b2 c1 c2 : GQ) :
    let g12 := ip a1 a2 b1 b2; let g23 := ip b1 b2 c1 c2; let g31 := ip c1 c2 a1 a2
    let n1 := normSq a1 + normSq a2; let n2 := normSq b1 + normSq b2
    let n3 := normSq c1 + normSq c2
    n1 * n2 * n3 + 2 * (g12 * g23 * g31).re - n1 * normSq g23 - n2 * normSq g31 - n3 * normSq g12
      = 0 := by
  simp only [ip, normSq, GQ.add_re, GQ.add_im, GQ.mul_re, GQ.mul_im, GQ.conj_re, GQ.conj_im]
  grind

/-- **A fair triangle has phase `±π/4`.** -/
theorem fair_triangle (a1 a2 b1 b2 c1 c2 : GQ)
    (f12 : 2 * normSq (ip a1 a2 b1 b2) = (normSq a1 + normSq a2) * (normSq b1 + normSq b2))
    (f23 : 2 * normSq (ip b1 b2 c1 c2) = (normSq b1 + normSq b2) * (normSq c1 + normSq c2))
    (f31 : 2 * normSq (ip c1 c2 a1 a2) = (normSq c1 + normSq c2) * (normSq a1 + normSq a2)) :
    let B := ip a1 a2 b1 b2 * ip b1 b2 c1 c2 * ip c1 c2 a1 a2
    4 * B.re = (normSq a1 + normSq a2) * (normSq b1 + normSq b2) * (normSq c1 + normSq c2) ∧
      2 * (B.re * B.re) = normSq B := by
  have g := gram_two a1 a2 b1 b2 c1 c2
  simp only at g ⊢
  have nB : normSq (ip a1 a2 b1 b2 * ip b1 b2 c1 c2 * ip c1 c2 a1 a2) =
      normSq (ip a1 a2 b1 b2) * normSq (ip b1 b2 c1 c2) * normSq (ip c1 c2 a1 a2) := by
    simp only [normSq, GQ.mul_re, GQ.mul_im]; grind
  constructor
  · grind
  · rw [nB]; grind

/-- `(1, 0), (1, 1), (1, i)` is a fair triangle, with `B = 1 + i`. -/
theorem fair_example :
    ip 1 0 1 1 * ip 1 1 1 I * ip 1 I 1 0 = ⟨1, 1⟩ := by
  simp only [ip, I]; ext <;> simp <;> grind

end Fair

end ObeliskV6.Bridges.SignedCycleHolonomy
