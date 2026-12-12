import ObeliskV6.Forms.ResponseSufficiency

/-!
# A signed cycle of ports derives the angle and the round quadratic law

Lean core only, in any ring (not necessarily commutative). Ports are involutions `U i`
(`U i · U i = 1`); `A i j = U i U j + U j U i` is twice the sequential correlation `C_ij = E[ab | i → j]`
(`Forms.ResponseSufficiency`). A signed cycle is `S = Σ εᵢ C_{i,i+1}` around the ports.

**1. The triangle (`n = 3`).** `triangle_sos`: `(U₁ − U₂ + U₃)² = 3 − 2S₃` with
`S₃ = C₁₂ + C₂₃ − C₁₃`; so `S₃ ≤ 3/2 = 3 cos(π/3)` wherever squares are positive.
`triangle_saturated`: at the bound (`U₂ = U₁ + U₃`) the untested pair has `C₁₃ = −½ = cos(2π/3)`.

**2. The square (`n = 4`).** With a central `s`, `s² = 2` (`√2`), `L₁ = U₁ + U₃ − sU₂`,
`L₂ = U₁ − U₃ + sU₄`: `square_sos`: `L₁² + L₂² = 8 − s (A₁₂ + A₂₃ + A₃₄ − A₁₄) = 2√2 (2√2 − S₄)`, so
`S₄ ≤ 2√2 = 4 cos(π/4)`. `square_saturated`: at the bound (`L₁ = L₂ = 0`) the untested pairs are
orthogonal, `A₁₃ = A₂₄ = 0`: with `Γ₀ = U₁`, `Γ₁ = U₃` anticommuting, `U₂ = (Γ₀ + Γ₁)/√2` and
`U₄ = (−Γ₀ + Γ₁)/√2`: the step is `π/4`, and the span of `1, Γ₀, Γ₁` is the spin factor with the
round cone `t ≥ √(a² + b²)` (`ResponseSufficiency.quadratic_law` at `κ = 0`, `Bridges.SpinFactor`).
No angle, orthogonal pair or cone equation is among the premises: they come from saturating the
signed cycle.

**3. The sign class and frustration.** `sign_class_invariant`: relabelling one port's outcomes
flips the two edges at it, so `∏ εᵢ` is an invariant (a `ℤ/2` class; `n = 3, …, 6`).
`frustration`: with commuting (classical) ports the positive class reaches `n` and the negative
class only `n − 2`; the quantum maximum of the negative class is `n cos(π/n)` (`3/2`, `2√2` above).

**What saturation needs.** "A state faithful on the carrier attains the bound" gives `L = 0` from
`⟨L²⟩ = 0` by positivity; that step, and the general bound `n cos(π/n)` for every `n`, are cited in
the source conversation and not proved here; the identities above are the finite core.

**Prior work.** The `n = 4` sum of squares is the operator form of Tsirelson's bound (the spatial
case is `Bridges.Games.CHSH.tsirelson_bell`); chained Bell inequalities give `n cos(π/n)`
(Braunstein–Caves). For the sequential (one-system) reading, see T. Fritz, *New J. Phys.* 12 (2010)
083055 (temporal CHSH), and C. Budroni and C. Emary, *Phys. Rev. Lett.* 113 (2014) 050401
(Leggett–Garg bound `3/2`). This module formalises the saturation algebra in any ring and the
frustration counts by sign class.
-/
namespace ObeliskV6.Forms.SignedCycle

open Lean.Grind

variable {R : Type} [Ring R]

theorem ma (a b c : R) : a * b * c = a * (b * c) := Semiring.mul_assoc a b c

/-- `A i j = U i U j + U j U i` (twice the sequential correlation `C_ij`). -/
def A (U : Nat → R) (i j : Nat) : R := U i * U j + U j * U i

/-! ## n = 3 -/

/-- **The triangle.** `(U₁ − U₂ + U₃)² = 3 − (A₁₂ + A₂₃ − A₁₃)`, i.e. `3 − 2S₃`. -/
theorem triangle_sos (U : Nat → R) (h1 : U 1 * U 1 = 1) (h2 : U 2 * U 2 = 1) (h3 : U 3 * U 3 = 1) :
    (U 1 - U 2 + U 3) * (U 1 - U 2 + U 3) = 3 - (A U 1 2 + A U 2 3 - A U 1 3) := by
  simp only [A, Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul,
    Ring.mul_neg, h1, h2, h3]
  have : (3 : R) = 1 + 1 + 1 := by
    rw [show (3 : R) = OfNat.ofNat (2 + 1) from rfl, Semiring.ofNat_succ,
      show (2 : R) = OfNat.ofNat (1 + 1) from rfl, Semiring.ofNat_succ]
  grind

/-- At saturation (`U₂ = U₁ + U₃`) the untested pair has `A₁₃ = −1`: `C₁₃ = −½ = cos(2π/3)`. -/
theorem triangle_saturated (U : Nat → R) (h1 : U 1 * U 1 = 1) (h2 : U 2 * U 2 = 1)
    (h3 : U 3 * U 3 = 1) (hsat : U 2 = U 1 + U 3) : A U 1 3 = -1 := by
  have e : (U 1 + U 3) * (U 1 + U 3) = 1 := by rw [← hsat, h2]
  simp only [Semiring.left_distrib, Semiring.right_distrib, h1, h3] at e
  simp only [A]; grind

/-! ## n = 4 -/

/-- **The square.** With a central `s`, `s² = 2`, `L₁ = U₁ + U₃ − sU₂`, `L₂ = U₁ − U₃ + sU₄`:
`L₁² + L₂² = 8 − s (A₁₂ + A₂₃ + A₃₄ − A₁₄)`, i.e. `2√2 (2√2 − S₄)`. -/
theorem square_sos (U : Nat → R) (s : R) (hs : ∀ x : R, s * x = x * s) (hss : s * s = 2)
    (h1 : U 1 * U 1 = 1) (h2 : U 2 * U 2 = 1) (h3 : U 3 * U 3 = 1) (h4 : U 4 * U 4 = 1) :
    (U 1 + U 3 - s * U 2) * (U 1 + U 3 - s * U 2) + (U 1 - U 3 + s * U 4) * (U 1 - U 3 + s * U 4) =
      8 - s * (A U 1 2 + A U 2 3 + A U 3 4 - A U 1 4) := by
  have c : ∀ a b : R, a * (s * b) = s * (a * b) := fun a b => by rw [← ma, ← hs a, ma]
  have ss : ∀ a b : R, s * a * (s * b) = 2 * (a * b) := fun a b => by
    rw [ma, c a b, ← ma, hss]
  have ssx : ∀ x : R, s * (s * x) = 2 * x := fun x => by rw [← ma, hss]
  have h2x : ∀ x : R, U 2 * (U 2 * x) = x := fun x => by rw [← ma, h2, Semiring.one_mul]
  have h4x : ∀ x : R, U 4 * (U 4 * x) = x := fun x => by rw [← ma, h4, Semiring.one_mul]
  simp only [A, Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul,
    Ring.mul_neg, ma, c, ssx, h1, h2, h3, h4, h2x, h4x, Semiring.mul_one, hss]
  have e8 : (8 : R) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
    rw [show (8 : R) = 7 + 1 from Semiring.ofNat_succ 7, show (7 : R) = 6 + 1 from Semiring.ofNat_succ 6,
      show (6 : R) = 5 + 1 from Semiring.ofNat_succ 5, show (5 : R) = 4 + 1 from Semiring.ofNat_succ 4,
      show (4 : R) = 3 + 1 from Semiring.ofNat_succ 3, show (3 : R) = 2 + 1 from Semiring.ofNat_succ 2,
      show (2 : R) = 1 + 1 from Semiring.ofNat_succ 1]
  have e2 : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  rw [e8]
  grind

/-- **Saturation at n = 4.** If `L₁ = L₂ = 0` (`sU₂ = U₁ + U₃`, `sU₄ = U₃ − U₁`), the untested pairs
are orthogonal: `A₁₃ = 0` and `A₂₄ = 0`. So `Γ₀ = U₁`, `Γ₁ = U₃` anticommute, and `U₂`, `U₄` are
`(Γ₀ + Γ₁)/√2`, `(−Γ₀ + Γ₁)/√2`: the step is `π/4`. -/
theorem square_saturated (U : Nat → R) (s : R) (hs : ∀ x : R, s * x = x * s) (hss : s * s = 2)
    (h1 : U 1 * U 1 = 1) (h2 : U 2 * U 2 = 1) (h3 : U 3 * U 3 = 1) (h4 : U 4 * U 4 = 1)
    (two : ∀ x y : R, x + x = y + y → x = y)
    (l1 : s * U 2 = U 1 + U 3) (l2 : s * U 4 = U 3 - U 1) :
    A U 1 3 = 0 ∧ A U 2 4 = 0 := by
  have c : ∀ a b : R, a * (s * b) = s * (a * b) := fun a b => by rw [← ma, ← hs a, ma]
  constructor
  · -- `(U₁ + U₃)² = s² U₂² = 2`
    have e : (U 1 + U 3) * (U 1 + U 3) = 2 := by
      rw [← l1, ma, c, ← ma, hss, h2, Semiring.mul_one]
    simp only [Semiring.left_distrib, Semiring.right_distrib, h1, h3] at e
    have e2 : (2 : R) = 1 + 1 := by
      rw [show (2 : R) = OfNat.ofNat (1 + 1) from rfl, Semiring.ofNat_succ]
    rw [e2] at e
    simp only [A]; grind
  · -- `s² A₂₄ = (U₁ + U₃)(U₃ − U₁) + (U₃ − U₁)(U₁ + U₃) = 0`
    have e : (s * U 2) * (s * U 4) + (s * U 4) * (s * U 2) = 0 := by
      rw [l1, l2]
      simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul,
        Ring.mul_neg, h1, h3]
      grind
    have sm : ∀ a b : R, (s * a) * (s * b) = (s * s) * (a * b) := fun a b => by
      rw [ma, c, ← ma]
    have e' : (s * s) * A U 2 4 = 0 := by
      rw [sm, sm, ← Semiring.left_distrib] at e; simp only [A]; exact e
    rw [hss] at e'
    have e2 : (2 : R) = 1 + 1 := by
      rw [show (2 : R) = OfNat.ofNat (1 + 1) from rfl, Semiring.ofNat_succ]
    rw [e2, Semiring.right_distrib, Semiring.one_mul] at e'
    apply two; rw [e']; grind

/-! ## The sign class and frustration (classical ports) -/

/-- The sign `±1` at position `i` of a bitmask. -/
def sgnAt (b i : Nat) : Int := if b.testBit i then -1 else 1

/-- The signed cycle sum `Σ εᵢ aᵢ aᵢ₊₁` (indices mod `n`) of classical values `a = ±1`. -/
def cycleSum (n e a : Nat) : Int :=
  ((List.range n).map fun i => sgnAt e i * sgnAt a i * sgnAt a ((i + 1) % n)).sum

/-- The sign class `∏ εᵢ`. -/
def signClass (n e : Nat) : Int := ((List.range n).map fun i => sgnAt e i).prod

/-- Relabelling the outcomes of port `j` flips the two edges at `j`. -/
def flipAt (n e j : Nat) : Nat := e ^^^ ((1 <<< j) ||| (1 <<< ((j + n - 1) % n)))

/-- **The sign class is a relabelling invariant**, for `n = 3, …, 6`. -/
theorem sign_class_invariant :
    [3, 4, 5, 6].all (fun n => (List.range (2 ^ n)).all fun e => (List.range n).all fun j =>
      signClass n (flipAt n e j) == signClass n e) = true := by
  decide +kernel

/-- **Frustration.** With commuting (classical) ports, the positive class reaches `n` and the
negative class reaches only `n − 2`, for `n = 3, …, 6`. The quantum maximum of the negative class is
`n cos(π/n)` (`3/2` at `n = 3`, `2√2` at `n = 4`: `triangle_sos`, `square_sos`). -/
theorem frustration :
    [3, 4, 5, 6].all (fun n => (List.range (2 ^ n)).all fun e =>
      ((List.range (2 ^ n)).all fun a =>
          decide (cycleSum n e a ≤ (if signClass n e == 1 then (n : Int) else n - 2))) &&
        ((List.range (2 ^ n)).any fun a =>
          cycleSum n e a == (if signClass n e == 1 then (n : Int) else n - 2))) = true := by
  decide +kernel

end ObeliskV6.Forms.SignedCycle
