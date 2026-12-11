import ObeliskV6.Analysis.Substrate.PairingInfinite
import ObeliskV6.Fusion.CrossingPowers

/-!
# The crossing on the pairing space: the mirrors are powers of the braids

Follows `PairingMirrors` and `PairingInfinite`, and joins them to `ObeliskV6.Fusion.Crossing` and
`ObeliskV6.Fusion.CrossingPowers`. No new structure: the same line with two fusion channels, its
pairing space of four endpoints, its recoupling matrix `recouplingOf d s` (`s² = d² − 1`), and
one number `A` with inverse `B` tied to the line by `d = −A² − B²`.

**The crossing on the pairing space.** Turning two endpoints back on each other is `d` times the
projector onto the channel `1` of their pairing: `turnOne d` for the first pairing, and
`turnTwo d s`, its image under the recoupling matrix, for the second. The two crossings are
`braidOne = A + B · turnOne` and `braidTwo = A + B · turnTwo`, the elements `σ₁ = A + B e₁` and
`σ₂ = A + B e₂` of `Fusion.Crossing` with `e₁, e₂` read as the two turn-backs.

**Proved.**
1. `turnOne_sq`, `turnTwo_sq`, `turn_one_two_one`, `turn_two_one_two`: the two turn-backs satisfy
   the relations of the three-strand algebra of `Fusion.Crossing` (`e e = d e`,
   `e₁ e₂ e₁ = e₁`, `e₂ e₁ e₂ = e₂`).
2. `braid_pairing`: `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` on the pairing space, whenever `A B = 1` and
   `d = −A² − B²`. `braidTwo_eq`: the second crossing is the first one seen through the recoupling.
3. `onPairing_cross_pow`: the powers of the first crossing are the powers of `Fusion.Crossing`'s
   `σ`, read on the pairing space.
4. **The mirrors are powers of the braids.**
   * `fibonacci_conj_one`, `fibonacci_conj_two`: if `B²⁰ = 1`, the fifth power of each crossing
     carries every operator `pairingOp x` of the emergent law to the mirrored one:
     `σ₁⁵ · pairingOp x = pairingOp (mirrorOne x) · σ₁⁵`, and the same for `σ₂⁵` and the
     mirror of the second pairing. This is `CrossingPowers.fibonacci_fifth` on the pairing space.
   * `ising_conj_one`, `ising_conj_two`: if `B⁸ = −1`, the same holds for the squares.
5. **Infinite at the Fibonacci level.** `fibonacci_braids_infinite`: for the line with
   `d² = 2 + 2cos(2π/5)` and `B²⁰ = 1`, the braid `σ₂⁵ σ₁⁵` has no positive power that is a scalar
   on the pairing space. Its powers act on the emergent law as the powers of the product of the two
   pairing mirrors, which never return to the identity (`PairingInfinite.pairRotation_iterate_ne_id`).
   `fibonacci_parameters`: such `A, B, d, s` exist (`A = e^{πi/10}`, `d = −2 cos(π/5)`, so
   `d² = φ²`, the Fibonacci line's squared dimension).
6. **Finite at the Ising level.** `ising_square_half_turn`: for `d² = 2`, the braid `σ₂² σ₁²`
   acts on the emergent law as the half-turn, so its square acts as the identity; and
   `CrossingPowers.ising_fourth` makes the fourth power of each crossing a scalar.

*Reading (not proved here).* Over the four-dimensional law of Hermitian operators (the law
`abelian_needed` calls for), a crossing is a rotation about its pairing's channel axis by the
angle of `q = −B⁴`, and a mirror is the half-turn about the same axis. At the Ising level the
rotation is a quarter-turn, so `σ₁` and `σ₂` are quarter-turns about two perpendicular axes and
generate the finite rotation group of the octahedron; that the whole braid image is finite is
Coxeter's theorem that the three-strand braid group modulo the fourth powers of its generators
is finite (Coxeter, 1957; not cited in Lean). At the Fibonacci level the rotation is by `3π/5`,
whose fifth multiple is a half-turn, and 5 shows the group is infinite. This is the line between
braids a classical computer can follow and braids that are universal for quantum computation
(Freedman–Larsen–Wang 2002; not cited in Lean).
-/

namespace Obelisk.Substrate

open Matrix Real ObeliskV6.Fusion.Crossing ObeliskV6.Fusion.CrossingPowers

noncomputable section

/-- A real operator on the pairing space, seen over `ℂ`. -/
def toC (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofRealHom

theorem toC_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) : toC (M * N) = toC M * toC N :=
  Matrix.map_mul

theorem toC_one : toC 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toC]

theorem toC_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : toC (-M) = -toC M := by
  ext i j; simp [toC]

theorem toC_injective : Function.Injective toC := by
  intro M N h
  ext i j
  have := congrFun (congrFun h i) j
  simpa [toC] using this

/-- The recoupling matrix squares to one, over `ℂ`. -/
theorem toC_recoupling_sq (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    toC (recouplingOf d s) * toC (recouplingOf d s) = 1 := by
  rw [← toC_mul, recouplingOf_mul_self d s hd hs, toC_one]

/-- Turning back the endpoints of the first pairing: `d` times the projector onto channel `1`. -/
def turnOne (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(d : ℂ), 0; 0, 0]

/-- Turning back the endpoints of the second pairing: the first, seen through the recoupling. -/
def turnTwo (d s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  toC (recouplingOf d s) * turnOne d * toC (recouplingOf d s)

/-- The first crossing on the pairing space, `A + B · turnOne`. -/
def braidOne (A B : ℂ) (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := A • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B • turnOne d

/-- The second crossing on the pairing space, `A + B · turnTwo`. -/
def braidTwo (A B : ℂ) (d s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B • turnTwo d s

theorem turnTwo_eq (d s : ℝ) (hd : d ≠ 0) :
    turnTwo d s = !![(1 / d : ℂ), (s / d : ℂ); (s / d : ℂ), (s ^ 2 / d : ℂ)] := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnTwo, turnOne, toC, recouplingOf, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp

theorem turnOne_sq (d : ℝ) : turnOne d * turnOne d = (d : ℂ) • turnOne d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnOne, Matrix.mul_apply, Fin.sum_univ_two]

theorem toC_recoupling (d s : ℝ) :
    toC (recouplingOf d s)
      = !![((1 / d : ℝ) : ℂ), ((s / d : ℝ) : ℂ); ((s / d : ℝ) : ℂ), ((-(1 / d) : ℝ) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Between two turn-backs of the first pairing, the recoupling contributes `1/d`. -/
theorem turnOne_rec_turnOne (d s : ℝ) (hd : d ≠ 0) :
    turnOne d * toC (recouplingOf d s) * turnOne d = turnOne d := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [toC_recoupling]
  simp only [turnOne, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The same, with the products grouped to the right. -/
theorem turnOne_rec_turnOne_right (d s : ℝ) (hd : d ≠ 0) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    turnOne d * (toC (recouplingOf d s) * (turnOne d * X)) = turnOne d * X := by
  rw [← Matrix.mul_assoc (toC (recouplingOf d s)) (turnOne d) X,
    ← Matrix.mul_assoc (turnOne d) (toC (recouplingOf d s) * turnOne d) X,
    ← Matrix.mul_assoc (turnOne d) (toC (recouplingOf d s)), turnOne_rec_turnOne d s hd]

section Turns
variable (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1)
include hd hs

/-- `e₂ e₂ = d e₂`. -/
theorem turnTwo_sq : turnTwo d s * turnTwo d s = (d : ℂ) • turnTwo d s := by
  have hF := toC_recoupling_sq d s hd hs
  simp only [turnTwo, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (toC (recouplingOf d s)) (toC (recouplingOf d s)), hF, Matrix.one_mul,
    ← Matrix.mul_assoc (turnOne d) (turnOne d), turnOne_sq, Matrix.smul_mul, Matrix.mul_smul]

omit hs in
/-- `e₁ e₂ e₁ = e₁`. -/
theorem turn_one_two_one : turnOne d * turnTwo d s * turnOne d = turnOne d := by
  have h := turnOne_rec_turnOne d s hd
  simp only [turnTwo, Matrix.mul_assoc]
  rw [turnOne_rec_turnOne_right d s hd, ← Matrix.mul_assoc, h]

omit hs in
/-- `e₂ e₁ e₂ = e₂`. -/
theorem turn_two_one_two : turnTwo d s * turnOne d * turnTwo d s = turnTwo d s := by
  simp only [turnTwo, Matrix.mul_assoc]
  rw [turnOne_rec_turnOne_right d s hd, turnOne_rec_turnOne_right d s hd]

end Turns

/-- From the three-strand relations alone, `A + B e₁` and `A + B e₂` satisfy the braid relation. -/
theorem braid_of_turns {E F : Matrix (Fin 2) (Fin 2) ℂ} {A B d : ℂ} (hAB : A * B = 1)
    (hd : d = -A ^ 2 - B ^ 2) (hE : E * E = d • E) (hF : F * F = d • F)
    (hEFE : E * F * E = E) (hFEF : F * E * F = F) :
    (A • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B • E) * (A • 1 + B • F) * (A • 1 + B • E)
      = (A • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B • F) * (A • 1 + B • E) * (A • 1 + B • F) := by
  have key : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      (A • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B • X) * (A • 1 + B • Y) * (A • 1 + B • X)
        = (A ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (A ^ 2 * B) • (X + Y + X)
          + (A * B ^ 2) • (X * Y + Y * X + X * X) + (B ^ 3) • (X * Y * X) := by
    intro X Y
    simp only [add_mul, mul_add, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    module
  rw [key E F, key F E, hE, hF, hEFE, hFEF]
  subst hd
  match_scalars <;>
    first
      | ring1
      | linear_combination (-(A ^ 2 * B + B ^ 3)) * hAB
      | linear_combination (A ^ 2 * B + B ^ 3) * hAB

/-- **The braid relation on the pairing space**: `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`. -/
theorem braid_pairing (A B : ℂ) (d s : ℝ) (hAB : A * B = 1) (hdA : (d : ℂ) = -A ^ 2 - B ^ 2)
    (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    braidOne A B d * braidTwo A B d s * braidOne A B d
      = braidTwo A B d s * braidOne A B d * braidTwo A B d s :=
  braid_of_turns hAB hdA (turnOne_sq d) (turnTwo_sq d s hd hs) (turn_one_two_one d s hd)
    (turn_two_one_two d s hd)

/-- The second crossing is the first one seen through the recoupling. -/
theorem braidTwo_eq (A B : ℂ) (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    braidTwo A B d s = toC (recouplingOf d s) * braidOne A B d * toC (recouplingOf d s) := by
  have hF := toC_recoupling_sq d s hd hs
  simp only [braidTwo, braidOne, turnTwo, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hF, Matrix.mul_assoc]

theorem braidTwo_pow (A B : ℂ) (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (k : ℕ) :
    braidTwo A B d s ^ k
      = toC (recouplingOf d s) * braidOne A B d ^ k * toC (recouplingOf d s) := by
  have hF := toC_recoupling_sq d s hd hs
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    rw [pow_succ, ih, braidTwo_eq A B d s hd hs, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (toC (recouplingOf d s)) (toC (recouplingOf d s)), hF, Matrix.one_mul]

/-! ### The powers of the crossing, from `Fusion.CrossingPowers` -/

/-- A two-strand element `x.one · 1 + x.e · e` read on the pairing space, `e ↦ turnOne`. -/
def onPairing (d : ℝ) (x : Two ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  x.one • (1 : Matrix (Fin 2) (Fin 2) ℂ) + x.e • turnOne d

theorem onPairing_mul (d : ℝ) (x y : Two ℂ) :
    onPairing d (Two.mul (d : ℂ) x y) = onPairing d x * onPairing d y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [onPairing, Two.mul, turnOne, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem braidOne_pow (A B : ℂ) (d : ℝ) (hdA : (d : ℂ) = -A ^ 2 - B ^ 2) (k : ℕ) :
    braidOne A B d ^ k = onPairing d (crossPow A B k) := by
  have hl : loop A B = (d : ℂ) := by rw [hdA]; simp only [loop]; ring
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [onPairing, crossPow, Two.unit]
  | succ k ih =>
    rw [pow_succ', ih]
    simp only [crossPow]
    rw [hl, onPairing_mul]
    rfl

/-- The channel sign of the first pairing, `1 − 2·(projector onto channel 1)`. -/
theorem onPairing_reflection (d : ℝ) (hd : d ≠ 0) (c : ℂ) :
    onPairing d ⟨c, -(2 * c) / d⟩ = c • toC (-(axisOp 1 0)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [onPairing, turnOne, toC, axisOp]; field_simp; ring

/-- At `B²⁰ = 1` the fifth power of the first crossing is `A⁵` times the channel sign. -/
theorem braidOne_fifth (A B : ℂ) (d : ℝ) (hAB : A * B = 1) (hdA : (d : ℂ) = -A ^ 2 - B ^ 2)
    (hd : d ≠ 0) (h20 : B ^ 20 = 1) :
    braidOne A B d ^ 5 = A ^ 5 • toC (-(axisOp 1 0)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hl : loop A B = (d : ℂ) := by rw [hdA]; simp only [loop]; ring
  have h20' : B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B = 1 := by
    rw [← h20]; ring
  obtain ⟨-, he⟩ := fibonacci_fifth hAB h20'
  rw [hl] at he
  have hone : (crossPow A B 5).one = A ^ 5 := crossPow_one A B 5
  have heq : crossPow A B 5 = ⟨A ^ 5, -(2 * A ^ 5) / d⟩ := by
    cases h : crossPow A B 5 with
    | mk o e =>
      rw [h] at hone he
      simp only at hone he
      simp only [Two.mk.injEq]
      refine ⟨hone, ?_⟩
      field_simp
      linear_combination he
  rw [braidOne_pow A B d hdA, heq, onPairing_reflection d hd]

/-- At `B⁸ = −1` the square of the first crossing is `A²` times the channel sign. -/
theorem braidOne_square (A B : ℂ) (d : ℝ) (hAB : A * B = 1) (hdA : (d : ℂ) = -A ^ 2 - B ^ 2)
    (hd : d ≠ 0) (h8 : B ^ 8 = -1) :
    braidOne A B d ^ 2 = A ^ 2 • toC (-(axisOp 1 0)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hl : loop A B = (d : ℂ) := by rw [hdA]; simp only [loop]; ring
  have h8' : B * B * B * B * B * B * B * B = -1 := by rw [← h8]; ring
  obtain ⟨-, he⟩ := ising_square hAB h8'
  rw [hl] at he
  have hone : (crossPow A B 2).one = A ^ 2 := crossPow_one A B 2
  have heq : crossPow A B 2 = ⟨A ^ 2, -(2 * A ^ 2) / d⟩ := by
    cases h : crossPow A B 2 with
    | mk o e =>
      rw [h] at hone he
      simp only at hone he
      simp only [Two.mk.injEq]
      refine ⟨hone, ?_⟩
      field_simp
      linear_combination he
  rw [braidOne_pow A B d hdA, heq, onPairing_reflection d hd]

/-! ### Mirrors as powers of the braids -/

theorem axisOp_sq (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : axisOp u v * axisOp u v = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [axisOp, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h

/-- A scalar times a channel sign `−S` carries `pairingOp x` to `S (pairingOp x) S`. -/
theorem intertwine_sign (c : ℂ) (S P : Matrix (Fin 2) (Fin 2) ℝ) (hS : S * S = 1) :
    (c • toC (-S)) * toC P = toC (S * P * S) * (c • toC (-S)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, ← toC_mul, ← toC_mul]
  congr 2
  rw [Matrix.mul_neg, Matrix.mul_assoc (S * P) S S, hS, Matrix.mul_one, Matrix.neg_mul]

theorem conj_one (A : ℂ) (k : ℕ) (x : Spin3) :
    (A ^ k • toC (-(axisOp 1 0))) * toC (pairingOp x)
      = toC (pairingOp (mirrorOne x)) * (A ^ k • toC (-(axisOp 1 0))) := by
  rw [pairingOp_mirrorOne]
  exact intertwine_sign _ _ _ (axisOp_sq 1 0 (by norm_num))

theorem conj_two (A : ℂ) (k : ℕ) (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (x : Spin3) :
    (toC (recouplingOf d s) * (A ^ k • toC (-(axisOp 1 0))) * toC (recouplingOf d s))
        * toC (pairingOp x)
      = toC (pairingOp (mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x))
        * (toC (recouplingOf d s) * (A ^ k • toC (-(axisOp 1 0))) * toC (recouplingOf d s)) := by
  have hu := mirror_axis_unit d s hd hs
  have hc := recouplingOf_conj d s hd hs
  have e : toC (recouplingOf d s) * (A ^ k • toC (-(axisOp 1 0))) * toC (recouplingOf d s)
      = A ^ k • toC (-(axisOp (2 / d ^ 2 - 1) (2 * s / d ^ 2))) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← toC_mul, ← toC_mul, Matrix.mul_neg, Matrix.neg_mul, hc]
  rw [e, pairingOp_mirrorAxis _ _ hu]
  exact intertwine_sign _ _ _ (axisOp_sq _ _ hu)

/-- **Fibonacci level: the fifth power of the first crossing is the first pairing mirror.** -/
theorem fibonacci_conj_one (A B : ℂ) (d : ℝ) (hAB : A * B = 1) (hdA : (d : ℂ) = -A ^ 2 - B ^ 2)
    (hd : d ≠ 0) (h20 : B ^ 20 = 1) (x : Spin3) :
    braidOne A B d ^ 5 * toC (pairingOp x) = toC (pairingOp (mirrorOne x)) * braidOne A B d ^ 5 := by
  rw [braidOne_fifth A B d hAB hdA hd h20]; exact conj_one A 5 x

/-- **Fibonacci level: the fifth power of the second crossing is the second pairing mirror.** -/
theorem fibonacci_conj_two (A B : ℂ) (d s : ℝ) (hAB : A * B = 1)
    (hdA : (d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (h20 : B ^ 20 = 1)
    (x : Spin3) :
    braidTwo A B d s ^ 5 * toC (pairingOp x)
      = toC (pairingOp (mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x)) * braidTwo A B d s ^ 5 := by
  rw [braidTwo_pow A B d s hd hs, braidOne_fifth A B d hAB hdA hd h20]
  exact conj_two A 5 d s hd hs x

/-- **Ising level: the square of the first crossing is the first pairing mirror.** -/
theorem ising_conj_one (A B : ℂ) (d : ℝ) (hAB : A * B = 1) (hdA : (d : ℂ) = -A ^ 2 - B ^ 2)
    (hd : d ≠ 0) (h8 : B ^ 8 = -1) (x : Spin3) :
    braidOne A B d ^ 2 * toC (pairingOp x) = toC (pairingOp (mirrorOne x)) * braidOne A B d ^ 2 := by
  rw [braidOne_square A B d hAB hdA hd h8]; exact conj_one A 2 x

/-- **Ising level: the square of the second crossing is the second pairing mirror.** -/
theorem ising_conj_two (A B : ℂ) (d s : ℝ) (hAB : A * B = 1)
    (hdA : (d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (h8 : B ^ 8 = -1)
    (x : Spin3) :
    braidTwo A B d s ^ 2 * toC (pairingOp x)
      = toC (pairingOp (mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x)) * braidTwo A B d s ^ 2 := by
  rw [braidTwo_pow A B d s hd hs, braidOne_square A B d hAB hdA hd h8]
  exact conj_two A 2 d s hd hs x

/-! ### Infinite at the Fibonacci level, a half-turn at the Ising level -/

/-- The braid `σ₂ᵏ σ₁ᵏ` intertwines `pairingOp` with the product of the two mirrors, iterated. -/
theorem iterate_intertwine (h : Matrix (Fin 2) (Fin 2) ℂ) (f : Spin3 → Spin3)
    (hf : ∀ x, h * toC (pairingOp x) = toC (pairingOp (f x)) * h) (k : ℕ) (x : Spin3) :
    h ^ k * toC (pairingOp x) = toC (pairingOp (f^[k] x)) * h ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hf, Function.iterate_succ_apply',
      Matrix.mul_assoc]

theorem det_sign (c : ℂ) (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    (c • toC (-(axisOp u v))).det = -c ^ 2 := by
  rw [Matrix.det_smul, Matrix.det_fin_two]
  simp [toC, axisOp]
  have : ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) = 1 := by exact_mod_cast h
  linear_combination (-c ^ 2) * this

/-- **Infinite at the Fibonacci level.** For the line with `d² = 2 + 2cos(2π/5)` and `B²⁰ = 1`,
no positive power of the braid `σ₂⁵ σ₁⁵` on the pairing space is a scalar. -/
theorem fibonacci_braids_infinite (A B : ℂ) (d s : ℝ) (hAB : A * B = 1)
    (hdA : (d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (h20 : B ^ 20 = 1)
    (h5 : d ^ 2 = 2 + 2 * Real.cos (2 * π / ((5 : ℕ) : ℝ))) (k : ℕ) (hk : 0 < k) (c : ℂ) :
    (braidTwo A B d s ^ 5 * braidOne A B d ^ 5) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro hc
  have hf : ∀ x, (braidTwo A B d s ^ 5 * braidOne A B d ^ 5) * toC (pairingOp x)
      = toC (pairingOp (pairRotation (2 / d ^ 2 - 1) (2 * s / d ^ 2) x))
        * (braidTwo A B d s ^ 5 * braidOne A B d ^ 5) := by
    intro x
    unfold pairRotation
    rw [Matrix.mul_assoc, fibonacci_conj_one A B d hAB hdA hd h20 x,
      ← Matrix.mul_assoc (braidTwo A B d s ^ 5), fibonacci_conj_two A B d s hAB hdA hd hs h20,
      Matrix.mul_assoc]
  have hA : A ≠ 0 := by rintro rfl; simp at hAB
  have hd1 : (braidOne A B d ^ 5).det = -(A ^ 5) ^ 2 := by
    rw [braidOne_fifth A B d hAB hdA hd h20, det_sign _ 1 0 (by norm_num)]
  have hd2 : (braidTwo A B d s ^ 5).det = -(A ^ 5) ^ 2 := by
    rw [braidTwo_pow A B d s hd hs, Matrix.det_mul, Matrix.det_mul, hd1]
    have hFd : (toC (recouplingOf d s)).det * (toC (recouplingOf d s)).det = 1 := by
      rw [← Matrix.det_mul, toC_recoupling_sq d s hd hs, Matrix.det_one]
    linear_combination (-(A ^ 5) ^ 2) * hFd
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hdet := congrArg Matrix.det hc
    rw [Matrix.det_pow, Matrix.det_mul, hd1, hd2, zero_smul, Matrix.det_zero] at hdet
    have hA5 : -(A ^ 5) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hA))
    exact pow_ne_zero _ (mul_ne_zero hA5 hA5) hdet
  apply pairRotation_iterate_ne_id 5 le_rfl d s h5 hs k hk
  funext x
  have e := iterate_intertwine _ _ hf k x
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at e
  exact (pairingOp_injective (toC_injective (smul_right_injective _ hc0 e))).symm

/-- The parameters of the Fibonacci level exist: `A = e^{πi/10}`, `d = −2 cos(π/5)`. -/
theorem fibonacci_parameters :
    ∃ (A B : ℂ) (d s : ℝ), A * B = 1 ∧ (d : ℂ) = -A ^ 2 - B ^ 2 ∧ d ≠ 0 ∧
      s ^ 2 = d ^ 2 - 1 ∧ B ^ 20 = 1 ∧ d ^ 2 = 2 + 2 * Real.cos (2 * π / ((5 : ℕ) : ℝ)) := by
  have hc : Real.cos (π / 5) = (1 + √5) / 4 := Real.cos_pi_div_five
  have h5 : (0 : ℝ) ≤ √5 := by positivity
  have h55 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 ≤ (-2 * Real.cos (π / 5)) ^ 2 - 1 := by rw [hc]; nlinarith [h5, h55]
  refine ⟨Complex.exp (↑(π / 10) * Complex.I), Complex.exp (-(↑(π / 10) * Complex.I)),
    -2 * Real.cos (π / 5), Real.sqrt ((-2 * Real.cos (π / 5)) ^ 2 - 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Complex.exp_add]; simp
  · have e1 : Complex.exp (↑(π / 10) * Complex.I) ^ 2 = Complex.exp (↑(π / 5) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Complex.exp (-(↑(π / 10) * Complex.I)) ^ 2
        = Complex.exp (-↑(π / 5) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have key := Complex.two_cos (x := ((π / 5 : ℝ) : ℂ))
    rw [e1, e2]
    push_cast at key ⊢
    linear_combination -key
  · rw [hc]; intro h; nlinarith
  · exact Real.sq_sqrt hpos
  · rw [← Complex.exp_nat_mul]
    have : ((20 : ℕ) : ℂ) * -(↑(π / 10) * Complex.I) = -(2 * π * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  · have : 2 * π / ((5 : ℕ) : ℝ) = 2 * (π / 5) := by push_cast; ring
    rw [this, Real.cos_two_mul]; ring

/-- **A half-turn at the Ising level.** For `d² = 2`, the braid `σ₂² σ₁²` acts on the emergent
law as the half-turn `(a, b, c) ↦ (a, −b, −c)`. -/
theorem ising_square_half_turn (A B : ℂ) (d s : ℝ) (hAB : A * B = 1)
    (hdA : (d : ℂ) = -A ^ 2 - B ^ 2) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (h8 : B ^ 8 = -1)
    (h2 : d ^ 2 = 2) (x : Spin3) :
    (braidTwo A B d s ^ 2 * braidOne A B d ^ 2) * toC (pairingOp x)
      = toC (pairingOp (x.1, -x.2.1, -x.2.2)) * (braidTwo A B d s ^ 2 * braidOne A B d ^ 2) := by
  rw [Matrix.mul_assoc, ising_conj_one A B d hAB hdA hd h8,
    ← Matrix.mul_assoc (braidTwo A B d s ^ 2), ising_conj_two A B d s hAB hdA hd hs h8,
    Matrix.mul_assoc (toC (pairingOp _))]
  have e : mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) (mirrorOne x) = (x.1, -x.2.1, -x.2.2) := by
    rw [h2]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [mirrorAxis, mirrorOne]
  rw [e]

end

end Obelisk.Substrate
