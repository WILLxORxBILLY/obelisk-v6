/-
The log chart of the meridional plane ("the apex goes to infinity"), order and algebra only.

Lean 4.34.0 core, no dependencies. Representation as in `Obelisk/Geometry.lean`.

The plate `lab/log_unroll/` draws a cell `(r, D)`, `D = 1 - h`, at `(f r, -f D)`. Two kinds of
chart `f` appear:

* Any map `f : α → β` at all (the Box-Cox family `f_λ(x) = (x^λ - 1)/λ` is one). For every such
  `f`, the four corners of the canon 5.4 square of a point land on the four corners of an
  axis-parallel square of side `f r - f D` (`chart_square`). So "squares stay squares" holds for
  every `λ`, not only in the log limit.
* A logarithm: a map `ℓ : α → β` into a commutative ring `β` that turns products of positive
  numbers into sums. `Real.log` is one. For such `ℓ`:
  - `T_c` is the translation by `(ℓ c, -ℓ c)` (`chart_contract`); the apex has no image,
    and every orbit of `T_c` with `c < 1` is an arithmetic progression in the chart.
  - `Φ` is the mirror `(x, y) ↦ (-y, -x)` (`chart_swap`), which fixes the image of `Γ₀`.
  - The scale class `σ = ℓ r - ℓ D` is unchanged by `T_c` (`sigma_contract`) and negated by
    `Φ` (`sigma_swap`).
  - `T_c` and `Φ` commute (`swap_contract_comm`, no logarithm needed). So the symmetry of the
    picture is `(scalings) × Z₂`, a direct product, and not a dihedral group.

The logarithmic scale `s` of `canon/geometry.md` 4 (reference 3.4, 3.6 item 4, 3.7) was left
out of `Obelisk/Contraction.lean`. Here it enters only through the hypothesis `hlog`, so every
statement specializes to `Real.log` on positive reals without this library constructing it.

Theory: `theory/dynamics/apex-phase-ladder.md`.
-/

import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Swap
import ObeliskV6.Analysis.V3.Canon.Contraction

/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/LogChart.lean` on the branch of open PR #21 (`claude/project-thread-f3dk7s`, commit `f3831ec`; not merged into v3 main). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. -/

namespace ObeliskV3

open Lean.Grind

section Commute

variable {α : Type} {Θ : Type} [CommRing α]

/-- `T_c` and `Φ` commute (geometry 4.2 and 5.1). -/
theorem swap_contract_comm (c : α) (p : Pt α Θ) : swap (contract c p) = contract c (swap p) := by
  simp only [swap, contract, Pt.mk.injEq]; grind

end Commute

section Chart

variable {α : Type} {β : Type} {Θ : Type} [CommRing α] [CommRing β]

theorem one_sub_one_sub (x : α) : (1 : α) - (1 - x) = x := by grind

theorem neg_neg_helper (x : β) : -(-x) = x := by grind

/-- The chart of the plates: `(r, D) ↦ (f r, -f D)`. -/
def chart (f : α → β) (p : Pt α Θ) : β × β := (f p.r, -f (D p.h))

/-- Squares stay squares, for every chart `f`. With `u = f r` and `v = f D`, the corners
`P`, `P_v`, `Φ(P)`, `P_r` of the canon 5.4 square go to `(u, -v)`, `(u, -u)`, `(v, -u)`,
`(v, -v)`: the corners of an axis-parallel square of side `u - v`. -/
theorem chart_square (f : α → β) (p : Pt α Θ) :
    chart f p = (f p.r, -f (D p.h)) ∧
    chart f (verticalSetpoint p) = (f p.r, -f p.r) ∧
    chart f (swap p) = (f (D p.h), -f p.r) ∧
    chart f (radialSetpoint p) = (f (D p.h), -f (D p.h)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    simp only [chart, verticalSetpoint, swap, radialSetpoint, D, one_sub_one_sub]

/-- The four side vectors of that square: two horizontal, two vertical, all of length
`u - v`, going around. -/
theorem chart_square_sides (f : α → β) (p : Pt α Θ) :
    let u := f p.r
    let v := f (D p.h)
    (chart f (verticalSetpoint p)).2 - (chart f p).2 = -(u - v) ∧
    (chart f (verticalSetpoint p)).1 - (chart f p).1 = 0 ∧
    (chart f (swap p)).1 - (chart f (verticalSetpoint p)).1 = -(u - v) ∧
    (chart f (radialSetpoint p)).2 - (chart f (swap p)).2 = (u - v) ∧
    (chart f p).1 - (chart f (radialSetpoint p)).1 = (u - v) := by
  obtain ⟨h1, h2, h3, h4⟩ := chart_square f p
  simp only [h1, h2, h3, h4]; grind

/-- `Φ` is the mirror `(x, y) ↦ (-y, -x)` in every chart. -/
theorem chart_swap (f : α → β) (p : Pt α Θ) :
    chart f (swap p) = (-(chart f p).2, -(chart f p).1) := by
  simp only [chart, swap, D, one_sub_one_sub, neg_neg_helper]

/-- The mirror fixes exactly the antidiagonal `x + y = 0`, the image of `Γ₀`. -/
theorem mirror_fixed_iff (x y : β) : ((-y, -x) : β × β) = (x, y) ↔ x + y = 0 := by
  constructor
  · intro h; simp only [Prod.mk.injEq] at h; grind
  · intro h; simp only [Prod.mk.injEq]; constructor <;> grind

/-- The scale class `σ = ℓ r - ℓ D`. -/
def sigma (ℓ : α → β) (p : Pt α Θ) : β := ℓ p.r - ℓ (D p.h)

/-- `σ` is minus itself under `Φ`, for every chart. -/
theorem sigma_swap (ℓ : α → β) (p : Pt α Θ) : sigma ℓ (swap p) = -sigma ℓ p := by
  simp only [sigma, swap, D, one_sub_one_sub]; grind

variable [LT α]

/-- With a logarithm, `T_c` is the translation by `(ℓ c, -ℓ c)`. -/
theorem chart_contract (ℓ : α → β) (hlog : ∀ x y : α, 0 < x → 0 < y → ℓ (x * y) = ℓ x + ℓ y)
    (c : α) (p : Pt α Θ) (c0 : 0 < c) (r0 : 0 < p.r) (d0 : 0 < D p.h) :
    chart ℓ (contract c p) = ((chart ℓ p).1 + ℓ c, (chart ℓ p).2 - ℓ c) := by
  have hD : D (contract c p).h = c * D p.h := contract_D c p
  show (ℓ (c * p.r), -ℓ (D (contract c p).h)) = (ℓ p.r + ℓ c, -ℓ (D p.h) - ℓ c)
  rw [hD, hlog c p.r c0 r0, hlog c (D p.h) c0 d0]
  simp only [Prod.mk.injEq]; constructor <;> grind

/-- With a logarithm, `σ` is unchanged by `T_c`: the whole `T_c` orbit of a cell has one
scale class. -/
theorem sigma_contract (ℓ : α → β) (hlog : ∀ x y : α, 0 < x → 0 < y → ℓ (x * y) = ℓ x + ℓ y)
    (c : α) (p : Pt α Θ) (c0 : 0 < c) (r0 : 0 < p.r) (d0 : 0 < D p.h) :
    sigma ℓ (contract c p) = sigma ℓ p := by
  have hD : D (contract c p).h = c * D p.h := contract_D c p
  show ℓ (c * p.r) - ℓ (D (contract c p).h) = ℓ p.r - ℓ (D p.h)
  rw [hD, hlog c p.r c0 r0, hlog c (D p.h) c0 d0]; grind

end Chart

end ObeliskV3
