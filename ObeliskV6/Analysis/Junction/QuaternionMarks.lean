import ObeliskV6.Analysis.Junction.SuperBimodule
import ObeliskV6.Bridges.QuaternionBoundaries

/-!
# Join: the four q-type marks of the junction and the four boundaries `H_φ` of `Q₈ × ℤ/2`

Joins `Junction.SuperBimodule` (item 92: the group `G` of order 32 acting on four q-type marks
by signed permutations on eight dimensions) to `Bridges.QuaternionClass` (the quaternion group
`Q₈` as the spin lift of the two reflections, with characters `x`, `y`) and
`Bridges.QuaternionBoundaries` (the four subgroups `H_φ = {(q, φ(q))}` of `Q₈ × ℤ/2`, the
boundaries that the twist `ω = β ∪ a` glues).

## What matches

* `toG_hom`, `toG_injective`: `i ↦ u` (the transfer), `j ↦ t` (the orientation transport) is an
  injective homomorphism from `QuaternionClass.Q` onto the quaternion subgroup `⟨u, t⟩` of `G`;
  `−1 ↦ p`, the parity.
* `orientation_is_y`: on this `Q₈` the orientation character of `G` (whether an element is
  antiunitary) is the character `y`. So the junction's `Q₈`, together with its antiunitary
  grading, is the graph subgroup `H_y = {(q, y(q))}` of `Q₈ × ℤ/2`: the `ℤ/2` factor of the twist is
  read, on the junction, as time reversal.
* `character_states`: on the even states `|x, 0⟩` of the four marks, the four vectors
  `v_φ(j, s) = (−1)^{φ_x j + φ_y s}` are eigenvectors of the whole `Q₈` with eigenvalue
  `(−1)^{φ(q)}`, one for each character `φ ∈ {0, x, y, x + y}`. So the even sector is the sum of
  the four characters, each once: the four marks are the four boundaries `H_φ`, read through
  their characters, with the mark coordinate `j` dual to `x` and `s` dual to `y`.
* `odd_trace`: on the odd (q-type) states the trace of `q` is `4, −4, 0` for `q = 1, −1` and the
  rest: twice the two-dimensional spin representation. Parity `p = −1` is `−1` exactly on the
  q-type states (`SuperBimodule.R_p`).

## What does not match, and where the join stops

* `involutions`: the only involution of `G` is `p`. `no_embedding`: so `Q₈ × ℤ/2`, which has three
  involutions, has no injective homomorphism into `G`.
* `centraliser_of_Q8`: the elements of `G` commuting with `u` and `t` are the four elements of
  `⟨ê − m̂⟩ ≅ ℤ/4`, whose square is `p`. So `G` contains `Q₈ ∘ ℤ/4`, not `Q₈ × ℤ/2`.
* `t_not_central`: the orientation transport `t` of `G` does not commute with `u`. The move of
  `QuaternionBoundaries` shifts `ψ` by `i_t ω = β` along a **central** `t` of `Q₈ × ℤ/2`. On the
  junction the corresponding generator is not central, so that move has no counterpart in `G`.
  The boundaries `H_φ` are matched (by the character states); the gluing of `(H_φ, 0)` with
  `(H_φ, β)` is not realised by the junction group.

Next: a central `ℤ/2` beside the junction's `Q₈`, for instance the product with a second copy of
the marks, as a candidate carrier of the slant move; and whether the class `β` appears in the
signs `ε` of item 92 once they are read as a cochain on `Q₈`.
-/

namespace Obelisk.Junction.QuaternionMarks

open Obelisk.Junction.Seam
open ObeliskV6.Bridges.QuaternionClass (Q mul x y)

/-- `Q₈` into the junction group: `i ↦ u`, `j ↦ t`, `k ↦ u t`, `−1 ↦ p`. -/
def toG (q : Q) : Seam.G :=
  match q.val with
  | 0 => (0, 0, 0) | 1 => (1, 1, 0) | 2 => (0, 0, 1) | 3 => (1, 1, 1)
  | 4 => (2, 2, 0) | 5 => (3, 3, 0) | 6 => (2, 2, 1) | _ => (3, 3, 1)

theorem toG_gens : toG 1 = gu ∧ toG 2 = gt ∧ toG 4 = gp := by decide

/-- **The junction's quaternion subgroup is `Q₈`.** -/
theorem toG_hom : ∀ a b : Q, toG (mul a b) = gmul (toG a) (toG b) := by decide +kernel

theorem toG_injective : ∀ a b : Q, toG a = toG b → a = b := by decide

/-- **On this `Q₈`, being antiunitary is the character `y`.** -/
theorem orientation_is_y : ∀ q : Q, (toG q).2.2 = (y q : ZMod 2) := by decide

/-- The four characters `0, x, y, x + y` of `Q₈`, as `(φ_x, φ_y)`. -/
def chr (c : ZMod 2 × ZMod 2) (q : Q) : ZMod 2 := c.1 * (x q : ZMod 2) + c.2 * (y q : ZMod 2)

/-- The even state of the character `φ`: `v_φ(j, s) = (−1)^{φ_x j + φ_y s}`. -/
def vchar (c : ZMod 2 × ZMod 2) (m : Mark) : ℤ := if c.1 * m.1 + c.2 * m.2 = 0 then 1 else -1

/-- The sign `(−1)^a`. -/
def sgn (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

/-- **The even sector is the sum of the four characters.** Each `v_φ` is an eigenvector of every
`q ∈ Q₈` (which permutes the even states `|x, 0⟩` with sign `1`) with eigenvalue `(−1)^{φ(q)}`. -/
theorem character_states : ∀ (c : ZMod 2 × ZMod 2) (q : Q) (m : Mark),
    (R (toG q) (m, 0)).1 = 1 ∧ vchar c (act (toG q) m) = sgn (chr c q) * vchar c m := by
  decide +kernel

/-- The four character states are distinct: they are linearly independent sign vectors. -/
theorem vchar_injective : ∀ c d : ZMod 2 × ZMod 2, (∀ m, vchar c m = vchar d m) → c = d := by
  decide

/-- The trace of `q` on the odd (q-type) states of the four marks. -/
def oddTrace (q : Q) : ℤ :=
  ((List.finRange 2).flatMap fun j => (List.finRange 2).map fun s => ((j : ZMod 2), (s : ZMod 2))).foldr
    (fun m acc => (if act (toG q) m = m then ε (toG q) m else 0) + acc) 0

/-- **The q-type states carry twice the spin representation**: traces `4, −4, 0`. -/
theorem odd_trace : ∀ q : Q, oddTrace q = if q = 0 then 4 else if q = 4 then -4 else 0 := by
  decide +kernel

/-- **The only involution of the junction group is the parity `p`.** -/
theorem involutions : ∀ g : Seam.G, gmul g g = gone → g = gone ∨ g = gp := by decide +kernel

/-- **`Q₈ × ℤ/2` does not embed in the junction group.** -/
theorem no_embedding (f : ObeliskV6.Bridges.QuaternionFourClass.G → Seam.G)
    (hf : ∀ a b, f (ObeliskV6.Bridges.QuaternionFourClass.gmul a b) = gmul (f a) (f b)) :
    ¬ Function.Injective f := by
  intro hinj
  have h1 : f 0 = gone := by
    have h := hf 0 0
    have e : ObeliskV6.Bridges.QuaternionFourClass.gmul 0 0 = 0 := by decide
    rw [e] at h
    have hl := (G_inv (f 0)).1
    have := congrArg (fun z => gmul z (ginv (f 0))) h
    simp only at this
    rw [hl, G_assoc, hl, (G_one _).2] at this
    exact this
  -- three involutions of `Q₈ × ℤ/2`: `(−1, 0)`, `(1, 1)`, `(−1, 1)`
  have inv : ∀ a : ObeliskV6.Bridges.QuaternionFourClass.G,
      ObeliskV6.Bridges.QuaternionFourClass.gmul a a = 0 → f a = gone ∨ f a = gp := by
    intro a ha
    apply involutions
    rw [← hf, ha, h1]
  have e4 : ObeliskV6.Bridges.QuaternionFourClass.gmul 4 4 = 0 := by decide
  have e8 : ObeliskV6.Bridges.QuaternionFourClass.gmul 8 8 = 0 := by decide
  have e12 : ObeliskV6.Bridges.QuaternionFourClass.gmul 12 12 = 0 := by decide
  have n : ∀ a : ObeliskV6.Bridges.QuaternionFourClass.G, a ≠ 0 → f a ≠ gone := fun a ha h =>
    ha (hinj (h.trans h1.symm))
  rcases inv 4 e4 with h4 | h4
  · exact n 4 (by decide) h4
  rcases inv 8 e8 with h8 | h8
  · exact n 8 (by decide) h8
  exact absurd (hinj (h4.trans h8.symm)) (by decide)

/-- **The centraliser of the junction's `Q₈` is `ℤ/4`**, generated by `ê − m̂`, with square `p`. -/
theorem centraliser_of_Q8 : ∀ g : Seam.G,
    (gmul g gu = gmul gu g ∧ gmul g gt = gmul gt g) ↔
      (g = (0, 0, 0) ∨ g = (1, 3, 0) ∨ g = (2, 2, 0) ∨ g = (3, 1, 0)) := by
  decide +kernel

theorem centre_square : gmul (1, 3, 0) (1, 3, 0) = gp := by decide

/-- **The orientation transport is not central.** -/
theorem t_not_central : gmul gt gu ≠ gmul gu gt := by decide

end Obelisk.Junction.QuaternionMarks
