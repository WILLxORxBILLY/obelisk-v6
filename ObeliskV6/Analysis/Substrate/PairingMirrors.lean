import ObeliskV6.Analysis.Substrate.PairingSpace

/-!
# The two pairing mirrors of a line with two fusion channels

Follows `PairingSpace`. A line with two fusion channels and quantum dimension `d` has the
recoupling matrix `recouplingOf d s` (`s² = d² − 1`). Each of the two ways of pairing four
endpoints gives a mirror of the emergent boundary: conjugation by the channel sign `Z` of that pairing. The
two mirrors meet at an angle whose cosine is `2/d² − 1`; their product is a rotation of the emergent
boundary about its axis.

Proved
- `recouplingOf_mul_self`, `recouplingOf_conj`: the recoupling matrix squares to one, and it
  carries `Z` to the operator `u Z + v X` with `u = 2/d² − 1`, `v = 2s/d²`.
- `pairingOp_mirrorOne`, `pairingOp_mirrorAxis`: the two mirrors on `Spin3` are these
  conjugations. `pairRotation_apply`: their product turns the plane by the double angle.
- `pairRotation_ising`, `pairRotation_ising_sq`: for the Ising line (`d² = 2`) the product is
  the half-turn; the two mirrors are at a right angle.
- `mirror_trace_identity`, `two_lt_of_lt_neg_one`: with `d² = 2 + t`, twice the cosine of the
  rotation angle is `y = 2 − 16 (1 + t)/(2 + t)²`, so `y > 2` as soon as `−2 < t < −1`.
- `exists_coprime_between`: for every `n ≥ 5` other than 6 and 10 some `j` coprime to `n` has
  `n/3 < j < n/2`.

Next theorem (found by exact computation at levels 3 to 58, `~/Developer/lean-push/pairing-mirrors`):
for `d² = 2 + 2cos(2π/(k+2))` and every `k ≥ 3` the rotation has infinite order, so in this
family only the Ising line gives the emergent boundary a finite symmetry. The route: at `t_j = 2cos(2πj/n)`
with `j` from `exists_coprime_between`, `y > 2`; a number `2cos` of a rational angle has no
conjugate above 2. The levels `k = 4, 8` (`n = 6, 10`) have `y = −14/9, −6/5`, not integers.
-/

namespace Obelisk.Substrate

open Matrix

noncomputable section

/-- The recoupling matrix of a line with quantum dimension `d`, with `s = √(d² − 1)`. -/
def recouplingOf (d s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 / d, s / d; s / d, -(1 / d)]

/-- The operator `u Z + v X`. -/
def axisOp (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u, v; v, -u]

theorem recouplingOf_mul_self (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    recouplingOf d s * recouplingOf d s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recouplingOf, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith [hs]

/-- The recoupling matrix carries the channel sign `Z` of one pairing to `u Z + v X`,
`u = 2/d² − 1`, `v = 2s/d²`. -/
theorem recouplingOf_conj (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    recouplingOf d s * axisOp 1 0 * recouplingOf d s = axisOp (2 / d ^ 2 - 1) (2 * s / d ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recouplingOf, axisOp, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    nlinarith [hs]

/-- The mirror of the first pairing: `(a, b, c) ↦ (a, b, −c)`. -/
def mirrorOne (x : Spin3) : Spin3 := (x.1, x.2.1, -x.2.2)

/-- The mirror that fixes the axis `(u, v)` of the plane. -/
def mirrorAxis (u v : ℝ) (x : Spin3) : Spin3 :=
  (x.1, (2 * u ^ 2 - 1) * x.2.1 + 2 * u * v * x.2.2, 2 * u * v * x.2.1 + (1 - 2 * u ^ 2) * x.2.2)

theorem pairingOp_mirrorOne (x : Spin3) :
    pairingOp (mirrorOne x) = axisOp 1 0 * pairingOp x * axisOp 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairingOp, mirrorOne, axisOp, Matrix.mul_apply, Fin.sum_univ_two]

theorem pairingOp_mirrorAxis (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Spin3) :
    pairingOp (mirrorAxis u v x) = axisOp u v * pairingOp x * axisOp u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairingOp, mirrorAxis, axisOp, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | linear_combination (x.2.1 - x.1) * h
      | linear_combination (-x.2.2) * h
      | linear_combination (-(x.1 + x.2.1)) * h

/-- The product of the two mirrors. -/
def pairRotation (u v : ℝ) (x : Spin3) : Spin3 := mirrorAxis u v (mirrorOne x)

/-- It turns the plane by the double angle: cosine `2u² − 1`, sine `2uv`. -/
theorem pairRotation_apply (u v : ℝ) (x : Spin3) :
    pairRotation u v x =
      (x.1, (2 * u ^ 2 - 1) * x.2.1 - 2 * u * v * x.2.2,
        2 * u * v * x.2.1 + (2 * u ^ 2 - 1) * x.2.2) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [pairRotation, mirrorAxis, mirrorOne] <;> ring

/-- For the Ising line, `d² = 2`: the axis is `(0, 1)` and the product is the half-turn. -/
theorem pairRotation_ising (x : Spin3) : pairRotation 0 1 x = (x.1, -x.2.1, -x.2.2) := by
  rw [pairRotation_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp

theorem pairRotation_ising_sq (x : Spin3) : pairRotation 0 1 (pairRotation 0 1 x) = x := by
  rw [pairRotation_ising, pairRotation_ising]
  simp

/-- With `d² = 2 + t` the cosine of the angle is `−t/(2 + t)`, and twice the cosine of the
rotation angle is `2 − 16 (1 + t)/(2 + t)²`. -/
theorem mirror_trace_identity (t : ℝ) (ht : 2 + t ≠ 0) :
    2 * (2 * (2 / (2 + t) - 1) ^ 2 - 1) = 2 - 16 * (1 + t) / (2 + t) ^ 2 := by
  field_simp
  ring

theorem two_lt_of_lt_neg_one (t : ℝ) (h1 : -2 < t) (h2 : t < -1) :
    2 < 2 - 16 * (1 + t) / (2 + t) ^ 2 := by
  have hpos : 0 < (2 + t) ^ 2 := pow_pos (by linarith) 2
  have hneg : 16 * (1 + t) / (2 + t) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hpos
  linarith

/-- For every `n ≥ 5` other than 6 and 10 there is `j` coprime to `n` with `n/3 < j < n/2`. -/
theorem exists_coprime_between (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) :
    ∃ j : ℕ, Nat.Coprime j n ∧ n < 3 * j ∧ 2 * j < n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · -- n = 4r: j = 2r - 1
      refine ⟨2 * r - 1, ?_, by omega, by omega⟩
      have h : Nat.Coprime (2 * r - 1) (2 * (2 * r - 1) + 2) := by
        rw [Nat.coprime_mul_right_add_right]
        exact (Nat.coprime_two_right.mpr ⟨r - 1, by omega⟩)
      have e : 2 * (2 * r) = 2 * (2 * r - 1) + 2 := by omega
      rw [e]
      exact h
    · -- n = 4r + 2: j = 2r - 1
      refine ⟨2 * r - 1, ?_, by omega, by omega⟩
      have h : Nat.Coprime (2 * r - 1) (2 * (2 * r - 1) + 4) := by
        rw [Nat.coprime_mul_right_add_right]
        have h2 : Nat.Coprime (2 * r - 1) 2 := Nat.coprime_two_right.mpr ⟨r - 1, by omega⟩
        exact Nat.Coprime.mul_right h2 h2
      have e : 2 * (2 * r + 1) = 2 * (2 * r - 1) + 4 := by omega
      rw [e]
      exact h
  · -- n = 2m + 1: j = m
    refine ⟨m, ?_, by omega, by omega⟩
    rw [Nat.coprime_mul_right_add_right]
    exact Nat.coprime_one_right m

end

end Obelisk.Substrate
