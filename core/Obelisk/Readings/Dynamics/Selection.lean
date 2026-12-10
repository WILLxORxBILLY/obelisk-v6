import Obelisk.Readings.Games.Cubic

/-!
# Reading: the one-step selection map of a two-port game, and when it is no step of any flow

Lean core only, over `ℚ`. Adds to `Obelisk.Readings.Games.Cubic` (the replicator of a two-port game
`(a, b, c, d)` as the cubic `x y (p x + q y)`, `p = a − c`, `q = b − d`) the discrete selection step.

**The map.** With positive fitnesses `f₁(s) = a s + b (1 − s)`, `f₂(s) = c s + d (1 − s)` and mean
`f̄(s) = s f₁ + (1 − s) f₂`, one generation of selection sends the mix `s` to `s f₁ / f̄`; in
homogeneous coordinates `F(x, y) = (x (a x + b y), y (c x + d y))`, a quadratic map of the line.
Kind of map: deterministic, not a stochastic table; its iterates are a semigroup by construction.
The question "divisible" for it is whether it is one step of some order-preserving dynamics on the
mixes: a square root `g ∘ g = sel` with `g` order-preserving, which every time-one map of a flow
on the line has (`g` the half-time map).

**Proved.**
* `selection_wedge`: `F(v) ∧ v = x y (p x + q y)`, the replicator's cubic (`Games.cubicC`). The
  fixed directions of one selection step are exactly the replicator's rest points: the two ports
  and `[q : −p]`.
* `step_identity`: with the interior rest point `s*` (`q + (p − q) s* = 0`) and `κ = p − q`,
  `(sel s − s*) f̄(s) = (s − s*) (f̄(s) + κ s (1 − s))`, exactly. So one step multiplies the distance
  to `s*` by `m(s) = 1 + κ s (1 − s)/f̄(s)`.
* `overshoot`: where `m(s) < 0` (`f̄ + κ s (1 − s) < 0`, possible only for `κ < 0`, the stable
  interior point of hawk–dove) the step jumps across `s*`.
* `no_order_preserving_root`: then **no** order-preserving `g` has `g ∘ g = sel`: the selection
  step is not one step of any flow on the mixes. `hawk_dove_witness`: the game
  `(−1/4, 1, 1, −1/4)` at `s = 2/5`. Where `m ≥ 0` on the mix interval the step keeps
  order and the replicator flow is its continuous counterpart with the same rest points.
In the game's cross-ratio `χ = p/q` (`Games.game_cross_ratio`), `s* = 1/(1 − χ)`; the interior rest
point exists for `χ < 0`, and the overshoot also needs the payoff scale `q/f̄(s*)`:
`m(s*) = 1 + q χ / ((1 − χ) f̄(s*))`.
-/

namespace Obelisk.Readings.Dynamics.Selection

open Obelisk.Games

/-- The selection step in homogeneous coordinates. -/
def selF (a b c d x y : Rat) : Rat × Rat := (x * (a * x + b * y), y * (c * x + d * y))

/-- **The fixed directions of one step are the replicator's rest points.** -/
theorem selection_wedge (a b c d x y : Rat) :
    (selF a b c d x y).1 * y - (selF a b c d x y).2 * x = cubicC (a - c) (b - d) x y := by
  simp only [selF, cubicC]; grind

/-- Fitnesses and their mean at the mix `s`. -/
def f1 (a b s : Rat) : Rat := a * s + b * (1 - s)
def f2 (c d s : Rat) : Rat := c * s + d * (1 - s)
def fbar (a b c d s : Rat) : Rat := s * f1 a b s + (1 - s) * f2 c d s

/-- The mix after one step. -/
def sel (a b c d s : Rat) : Rat := s * f1 a b s * (fbar a b c d s)⁻¹

/-- **The exact one-step identity** around the interior rest point. -/
theorem step_identity (a b c d s sstar : Rat) (hrest : (b - d) + ((a - c) - (b - d)) * sstar = 0) :
    s * f1 a b s - sstar * fbar a b c d s =
      (s - sstar) * (fbar a b c d s + ((a - c) - (b - d)) * s * (1 - s)) := by
  simp only [f1, f2, fbar]; grind

theorem sel_sub (a b c d s sstar : Rat) (hf : fbar a b c d s ≠ 0)
    (hrest : (b - d) + ((a - c) - (b - d)) * sstar = 0) :
    sel a b c d s - sstar =
      (s - sstar) * (fbar a b c d s + ((a - c) - (b - d)) * s * (1 - s)) * (fbar a b c d s)⁻¹ := by
  have hi : fbar a b c d s * (fbar a b c d s)⁻¹ = 1 := Rat.mul_inv_cancel _ hf
  rw [← step_identity a b c d s sstar hrest]
  simp only [sel]
  calc s * f1 a b s * (fbar a b c d s)⁻¹ - sstar
      = s * f1 a b s * (fbar a b c d s)⁻¹ - sstar * (fbar a b c d s * (fbar a b c d s)⁻¹) := by
        rw [hi]; grind
    _ = (s * f1 a b s - sstar * fbar a b c d s) * (fbar a b c d s)⁻¹ := by grind

/-- The rest point is fixed. -/
theorem sel_rest (a b c d sstar : Rat) (hf : fbar a b c d sstar ≠ 0)
    (hrest : (b - d) + ((a - c) - (b - d)) * sstar = 0) : sel a b c d sstar = sstar := by
  have := sel_sub a b c d sstar sstar hf hrest
  grind

private theorem inv_pos' {D : Rat} (h : 0 < D) : 0 < D⁻¹ := by
  have hne : D ≠ 0 := by grind
  have hi : D * D⁻¹ = 1 := Rat.mul_inv_cancel D hne
  apply Classical.byContradiction; intro hn
  have : D * D⁻¹ ≤ 0 := by
    have h1 : 0 ≤ D * (-D⁻¹) := Rat.mul_nonneg (by grind) (by grind)
    grind
  grind

/-- **Overshoot**: where `f̄ + κ s (1 − s) < 0`, one step lands on the other side of `s*`. -/
theorem overshoot (a b c d s sstar : Rat) (hf : 0 < fbar a b c d s)
    (hrest : (b - d) + ((a - c) - (b - d)) * sstar = 0)
    (hneg : fbar a b c d s + ((a - c) - (b - d)) * s * (1 - s) < 0) (hs : s ≠ sstar) :
    (sel a b c d s - sstar) * (s - sstar) < 0 := by
  rw [sel_sub a b c d s sstar (by grind) hrest]
  have hip := inv_pos' hf
  have hsq : 0 < (s - sstar) * (s - sstar) := by
    by_cases h : 0 < s - sstar
    · exact Rat.mul_pos h h
    · have h' : 0 < -(s - sstar) := by grind
      have := Rat.mul_pos h' h'; grind
  have h1 : 0 < (s - sstar) * (s - sstar) *
      (-(fbar a b c d s + ((a - c) - (b - d)) * s * (1 - s))) := Rat.mul_pos hsq (by grind)
  have h2 := Rat.mul_pos h1 hip
  grind

/-- **No order-preserving square root.** If one step overshoots somewhere, no order-preserving
map `g` of the mixes has `g (g s) = sel s` for every `s`: the selection step is not one step of any
flow on the line. -/
theorem no_order_preserving_root (a b c d s sstar : Rat) (hf : 0 < fbar a b c d s)
    (hfs : fbar a b c d sstar ≠ 0)
    (hrest : (b - d) + ((a - c) - (b - d)) * sstar = 0)
    (hneg : fbar a b c d s + ((a - c) - (b - d)) * s * (1 - s) < 0) (hs : s ≠ sstar) :
    ¬ ∃ g : Rat → Rat, (∀ x y, x ≤ y → g x ≤ g y) ∧ ∀ x, g (g x) = sel a b c d x := by
  rintro ⟨g, hg, hroot⟩
  have hfix := sel_rest a b c d sstar hfs hrest
  have hos := overshoot a b c d s sstar hf hrest hneg hs
  have mono : ∀ x y, x ≤ y → sel a b c d x ≤ sel a b c d y := by
    intro x y hxy; rw [← hroot x, ← hroot y]; exact hg _ _ (hg _ _ hxy)
  by_cases hlt : s < sstar
  · have := mono s sstar (by grind)
    rw [hfix] at this
    have hneg' : sel a b c d s - sstar ≤ 0 := by grind
    have : 0 ≤ (sel a b c d s - sstar) * (s - sstar) := by
      have := Rat.mul_nonneg (show 0 ≤ -(sel a b c d s - sstar) by grind) (show 0 ≤ -(s - sstar) by grind)
      grind
    grind
  · have hgt : sstar < s := by grind
    have := mono sstar s (by grind)
    rw [hfix] at this
    have : 0 ≤ (sel a b c d s - sstar) * (s - sstar) := Rat.mul_nonneg (by grind) (by grind)
    grind

/-- **A witness**: the game `(a, b, c, d) = (−1/4, 1, 1, −1/4)` (strong hawk–dove, interior rest
point `1/2`). At `s = 2/5`, `f̄ = 7/20 > 0` and `f̄ + κ s (1 − s) = −1/4 < 0`: its selection step
is no step of any flow on the mixes. -/
theorem hawk_dove_witness :
    ¬ ∃ g : Rat → Rat, (∀ x y, x ≤ y → g x ≤ g y) ∧ ∀ x, g (g x) = sel (-1/4) 1 1 (-1/4) x :=
  no_order_preserving_root (-1/4) 1 1 (-1/4) (2/5) (1/2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Obelisk.Readings.Dynamics.Selection
