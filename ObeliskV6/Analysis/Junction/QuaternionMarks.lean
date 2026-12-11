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

* `involutions`: `G` has seven involutions, so counting them does not separate it from `Q₈ × ℤ/2`.
  `q8_central_involution`: a copy of `Q₈` in `G` has no central involution but its own `−1`.
  `no_embedding`: so `Q₈ × ℤ/2` has no injective homomorphism into `G`.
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

/-- **The involutions of the junction group.** There are seven: the parity `p = (2, 2, 0)` and six
more. So the count of involutions does not separate `G` from `Q₈ × ℤ/2`; the next theorem does. -/
theorem involutions : ∀ g : Seam.G, gmul g g = gone ↔
    g ∈ [gone, (0, 2, 0), (0, 2, 1), (1, 3, 1), (2, 0, 0), (2, 0, 1), (2, 2, 0), (3, 1, 1)] := by
  decide +kernel

/-- The 32 elements of the junction group, listed. -/
def els : List Seam.G := (List.finRange 4).flatMap fun x => (List.finRange 4).flatMap fun y =>
  (List.finRange 2).map fun s => ((x : ZMod 4), (y : ZMod 4), (s : ZMod 2))

theorem mem_els : ∀ g : Seam.G, g ∈ els := by decide

/-- The quaternion relations on `a`, `b` and a central involution `c`, as a Boolean. -/
def qcond (a b c : Seam.G) : Bool :=
  gmul a a == gmul b b && gmul (gmul a a) (gmul a a) == gone &&
    gmul b a == gmul (gmul a a) (gmul a b) && gmul c a == gmul a c && gmul c b == gmul b c &&
    gmul c c == gone

/-- The check over all `32³` triples, by the kernel. -/
theorem q8_check : els.all (fun a => els.all fun b => els.all fun c =>
    !qcond a b c || (gmul a a == gone || c == gone || c == gmul a a)) = true := by
  decide +kernel

/-- **A copy of `Q₈` in the junction group has no central involution but its own `−1`.** If `a`, `b`
satisfy the quaternion relations (`a² = b² ≠ 1`, `a⁴ = 1`, `b a = a² a b`) and an involution `c`
commutes with both, then `c` is `1` or `a²`. -/
theorem q8_central_involution (a b c : Seam.G) (h1 : gmul a a = gmul b b) (h2 : gmul a a ≠ gone)
    (h3 : gmul (gmul a a) (gmul a a) = gone) (h4 : gmul b a = gmul (gmul a a) (gmul a b))
    (h5 : gmul c a = gmul a c) (h6 : gmul c b = gmul b c) (h7 : gmul c c = gone) :
    c = gone ∨ c = gmul a a := by
  have h := q8_check
  simp only [List.all_eq_true] at h
  have h' := h a (mem_els a) b (mem_els b) c (mem_els c)
  have hq : qcond a b c = true := by
    simp only [qcond, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [hq] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h'
  rcases h' with (h' | h') | h'
  · exact absurd h' h2
  · exact Or.inl h'
  · exact Or.inr h'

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
    rw [hl, G_assoc, hl, (G_one _).2] at this
    exact this.symm
  -- in `Q₈ × ℤ/2`: `i = 1`, `j = 2`, `−1 = 4`, and the central involution `z = 8`
  have e11 : ObeliskV6.Bridges.QuaternionFourClass.gmul 1 1 = 4 := by decide
  have e22 : ObeliskV6.Bridges.QuaternionFourClass.gmul 2 2 = 4 := by decide
  have e44 : ObeliskV6.Bridges.QuaternionFourClass.gmul 4 4 = 0 := by decide
  have e21 : ObeliskV6.Bridges.QuaternionFourClass.gmul 2 1 =
      ObeliskV6.Bridges.QuaternionFourClass.gmul 4 (ObeliskV6.Bridges.QuaternionFourClass.gmul 1 2) := by
    decide
  have c81 : ObeliskV6.Bridges.QuaternionFourClass.gmul 8 1 =
      ObeliskV6.Bridges.QuaternionFourClass.gmul 1 8 := by decide
  have c82 : ObeliskV6.Bridges.QuaternionFourClass.gmul 8 2 =
      ObeliskV6.Bridges.QuaternionFourClass.gmul 2 8 := by decide
  have e88 : ObeliskV6.Bridges.QuaternionFourClass.gmul 8 8 = 0 := by decide
  have ha : gmul (f 1) (f 1) = f 4 := by rw [← hf 1 1, e11]
  have hb : gmul (f 2) (f 2) = f 4 := by rw [← hf 2 2, e22]
  have key := q8_central_involution (f 1) (f 2) (f 8)
    (by rw [ha, hb])
    (by rw [ha]; intro h; exact absurd (hinj (h.trans h1.symm)) (by decide))
    (by rw [ha, ← hf 4 4, e44, h1])
    (by rw [ha, ← hf 2 1, ← hf 1 2, ← hf 4, e21])
    (by rw [← hf 8 1, ← hf 1 8, c81])
    (by rw [← hf 8 2, ← hf 2 8, c82])
    (by rw [← hf 8 8, e88, h1])
  rcases key with h | h
  · exact absurd (hinj (h.trans h1.symm)) (by decide)
  · rw [ha] at h
    exact absurd (hinj h) (by decide)

/-- **The centraliser of the junction's `Q₈` is `ℤ/4`**, generated by `ê − m̂`, with square `p`. -/
theorem centraliser_of_Q8 : ∀ g : Seam.G,
    (gmul g gu = gmul gu g ∧ gmul g gt = gmul gt g) ↔
      (g = (0, 0, 0) ∨ g = (1, 3, 0) ∨ g = (2, 2, 0) ∨ g = (3, 1, 0)) := by
  decide +kernel

theorem centre_square : gmul (1, 3, 0) (1, 3, 0) = gp := by decide

/-- **The orientation transport is not central.** -/
theorem t_not_central : gmul gt gu ≠ gmul gu gt := by decide

end Obelisk.Junction.QuaternionMarks
