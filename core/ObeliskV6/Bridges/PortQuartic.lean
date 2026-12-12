import ObeliskV6.Forms.Traceless

/-!
# Join: the port quartic of two cells, and its Petrov type

Lean core only, rational arithmetic. Polynomial identities are closed by `grind`.

**Setting.** A cell's traceless element `A = [[a, b], [c, −a]]` has the binary quadratic
`fixPoly A (ξ, η) = c ξ² − 2a ξη − b η²` whose roots are its ports (`Forms.Traceless`). Two cells
give the binary quartic `fixPoly A · fixPoly B` (`prod A B`). A binary quartic
`a₀ ξ⁴ + 4a₁ ξ³η + 6a₂ ξ²η² + 4a₃ ξη³ + a₄ η⁴` has the two classical invariants
`I = a₀a₄ − 4a₁a₃ + 3a₂²`, `J = det [[a₀, a₁, a₂], [a₁, a₂, a₃], [a₂, a₃, a₄]]`, and the
discriminant `I³ − 27 J²`, which vanishes exactly when two roots meet. Read as a Weyl spinor, the
roots are the principal null directions and the root multiplicities are the Petrov type.

**Theorems.**
* `prod_val`: the quartic of two cells is the product of their port quadratics, so every port of
  either cell is a root (`port_is_root`).
* `square_invariants`, `square_type_D`: one cell squared has `I = 4 s²/3`, `J = −8 s³/27`
  (`s = sq A`) and discriminant zero: two double roots, type D, when `s ≠ 0`.
* `disc_prod`: `16 (I³ − 27J²) = sq A · sq B · (sq [A, B])²`. The resultant of the two port
  quadratics is `sq [A, B] = tr(AB)² − 4 sq A sq B` (`res_eq_comm_sq`). So two cells give four
  distinct principal null directions (type I) exactly when neither cell is on the boundary
  (`sq ≠ 0`) and the commutator is not null (`type_I_iff`): no shared port.
* `ZX_quartic`: `Z · X` normalised to `ξη(ξ² − η²)` (`= −½ fixPoly Z · fixPoly X`) has `I = 1/4`,
  `J = 0`.
* `cross_ratio_invariants`: the quartic with roots `0, ∞, 1, λ` (`ξη(ξ − η)(ξ − λη)`) has
  `I = (λ² − λ + 1)/12`, `J = (λ − 2)(λ + 1)(2λ − 1)/432` and discriminant `λ²(λ − 1)²/256`: the
  cross-ratio is the Petrov invariant. `harmonic_iff`: `J = 0` exactly at `λ ∈ {−1, 2, 1/2}`, the
  harmonic quadruples; `I_ne_zero`: over `ℚ`, `I ≠ 0` (no equianharmonic rational cross-ratio).
* `multiplicity_table`: the normal forms of the five types, `I` (`ξη(ξ − η)(ξ + η)`), `II`
  (`ξ²η(ξ − η)`), `D` (`ξ²η²`), `III` (`ξ³η`) and `N` (`ξ⁴`): the discriminant is nonzero for `I`
  only; `I` and `J` are not both zero for `II` and `D`; both vanish for `III` and `N`.
-/

namespace ObeliskV6.Bridges.PortQuartic

open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Traceless.Traceless

/-- A binary quartic `a₀ ξ⁴ + 4a₁ ξ³η + 6a₂ ξ²η² + 4a₃ ξη³ + a₄ η⁴`. -/
structure Quartic where
  a0 : Rat
  a1 : Rat
  a2 : Rat
  a3 : Rat
  a4 : Rat

namespace Quartic

def val (Q : Quartic) (x y : Rat) : Rat :=
  Q.a0 * x ^ 4 + 4 * Q.a1 * x ^ 3 * y + 6 * Q.a2 * x ^ 2 * y ^ 2 + 4 * Q.a3 * x * y ^ 3 +
    Q.a4 * y ^ 4

def I (Q : Quartic) : Rat := Q.a0 * Q.a4 - 4 * Q.a1 * Q.a3 + 3 * Q.a2 ^ 2

def J (Q : Quartic) : Rat :=
  Q.a0 * (Q.a2 * Q.a4 - Q.a3 ^ 2) - Q.a1 * (Q.a1 * Q.a4 - Q.a3 * Q.a2) +
    Q.a2 * (Q.a1 * Q.a3 - Q.a2 ^ 2)

def disc (Q : Quartic) : Rat := Q.I ^ 3 - 27 * Q.J ^ 2

end Quartic

open Quartic

/-- The quartic of two cells: `fixPoly A · fixPoly B`. -/
def prod (A B : Traceless) : Quartic :=
  ⟨A.c * B.c, -(A.c * B.a + A.a * B.c) / 2, (4 * A.a * B.a - A.c * B.b - A.b * B.c) / 6,
    (A.a * B.b + A.b * B.a) / 2, A.b * B.b⟩

theorem prod_val (A B : Traceless) (x y : Rat) :
    (prod A B).val x y = A.fixPoly x y * B.fixPoly x y := by
  simp only [prod, val, fixPoly]; grind

theorem port_is_root (A B : Traceless) (x y : Rat) (h : A.fixPoly x y = 0) :
    (prod A B).val x y = 0 := by
  rw [prod_val, h, Rat.zero_mul]

/-! ## One cell squared -/

theorem square_invariants (A : Traceless) :
    (prod A A).I = 4 * A.sq ^ 2 / 3 ∧ (prod A A).J = -8 * A.sq ^ 3 / 27 := by
  constructor <;> simp only [prod, I, J, sq] <;> grind

theorem square_type_D (A : Traceless) : (prod A A).disc = 0 := by
  have ⟨hI, hJ⟩ := square_invariants A
  simp only [disc, hI, hJ]; grind

/-- One cell squared is not of type III or N: `I ≠ 0` off the boundary. -/
theorem square_I_ne_zero (A : Traceless) (h : A.sq ≠ 0) : (prod A A).I ≠ 0 := by
  rw [(square_invariants A).1]
  intro h0
  apply h
  have : A.sq ^ 2 = 0 := by grind
  exact (Rat.mul_eq_zero.mp (show A.sq * A.sq = 0 by grind)).elim id id

/-! ## Two cells -/

/-- The resultant of the two port quadratics. -/
def res (A B : Traceless) : Rat := (trMul A B) ^ 2 - 4 * A.sq * B.sq

/-- The resultant is the square class of the commutator. -/
theorem res_eq_comm_sq (A B : Traceless) : res A B = (comm A B).sq := by
  simp only [res, trMul, sq, comm]; grind

/-- **The discriminant of two cells.** -/
theorem disc_prod (A B : Traceless) :
    16 * (prod A B).disc = A.sq * B.sq * (res A B) ^ 2 := by
  simp only [disc, I, J, prod, res, trMul, sq]; grind

/-- **Type I exactly when no cell is on the boundary and no port is shared.** -/
theorem type_I_iff (A B : Traceless) :
    (prod A B).disc ≠ 0 ↔ A.sq ≠ 0 ∧ B.sq ≠ 0 ∧ (comm A B).sq ≠ 0 := by
  rw [← res_eq_comm_sq]
  have h := disc_prod A B
  constructor
  · intro hd
    refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> apply hd <;> rw [h0] at h <;> grind
  · intro ⟨ha, hb, hr⟩ hd
    rw [hd] at h
    have h1 : A.sq * B.sq ≠ 0 := fun e => (Rat.mul_eq_zero.mp e).elim ha hb
    have h2 : res A B ^ 2 ≠ 0 := by
      intro e; apply hr
      exact (Rat.mul_eq_zero.mp (show res A B * res A B = 0 by grind)).elim id id
    exact (Rat.mul_eq_zero.mp (show A.sq * B.sq * res A B ^ 2 = 0 by grind)).elim h1 h2

/-! ## `Z · X` -/

def Zt : Traceless := ⟨1, 0, 0⟩
def Xt : Traceless := ⟨0, 1, 1⟩

/-- `ξη(ξ² − η²)`. -/
def zx : Quartic := ⟨0, 1 / 4, 0, -1 / 4, 0⟩

theorem ZX_quartic :
    (∀ x y, zx.val x y = -(1 / 2) * (prod Zt Xt).val x y) ∧
      (∀ x y, zx.val x y = x * y * (x ^ 2 - y ^ 2)) ∧ zx.I = 1 / 4 ∧ zx.J = 0 := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_, ?_⟩
  · simp only [zx, prod, Zt, Xt, val]; grind
  · simp only [zx, val]; grind
  · simp only [zx, I]; grind
  · simp only [zx, J]; grind

/-! ## The cross-ratio -/

/-- `ξη(ξ − η)(ξ − λη)`: roots `∞, 0, 1, λ`. -/
def crossQ (l : Rat) : Quartic := ⟨0, 1 / 4, -(1 + l) / 6, l / 4, 0⟩

theorem crossQ_val (l x y : Rat) : (crossQ l).val x y = x * y * (x - y) * (x - l * y) := by
  simp only [crossQ, val]; grind

theorem cross_ratio_invariants (l : Rat) :
    (crossQ l).I = (l ^ 2 - l + 1) / 12 ∧
      (crossQ l).J = (l - 2) * (l + 1) * (2 * l - 1) / 432 ∧
      (crossQ l).disc = l ^ 2 * (l - 1) ^ 2 / 256 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [crossQ, I]; grind
  · simp only [crossQ, J]; grind
  · simp only [crossQ, disc, I, J]; grind

/-- Four distinct roots exactly when `λ ∉ {0, 1}`. -/
theorem cross_type_I_iff (l : Rat) : (crossQ l).disc ≠ 0 ↔ l ≠ 0 ∧ l ≠ 1 := by
  rw [(cross_ratio_invariants l).2.2]
  constructor
  · intro h
    refine ⟨fun e => h (by rw [e]; grind), fun e => h (by rw [e]; grind)⟩
  · intro ⟨h0, h1⟩ e
    have : l * l * ((l - 1) * (l - 1)) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e1 | e1
    · exact h0 ((Rat.mul_eq_zero.mp e1).elim id id)
    · exact h1 (by have := (Rat.mul_eq_zero.mp e1).elim id id; grind)

/-- **`J = 0` exactly on the harmonic quadruples.** -/
theorem harmonic_iff (l : Rat) : (crossQ l).J = 0 ↔ l = -1 ∨ l = 2 ∨ l = 1 / 2 := by
  rw [(cross_ratio_invariants l).2.1]
  constructor
  · intro h
    have : (l - 2) * ((l + 1) * (2 * l - 1)) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · right; left; grind
    · rcases Rat.mul_eq_zero.mp e with e | e
      · left; grind
      · right; right; grind
  · rintro (e | e | e) <;> subst e <;> grind

/-- **No rational cross-ratio is equianharmonic**: `I ≠ 0` over `ℚ`. -/
theorem I_ne_zero (l : Rat) : (crossQ l).I ≠ 0 := by
  rw [(cross_ratio_invariants l).1]
  intro h
  have h1 : (2 * l - 1) * (2 * l - 1) + 3 = 0 := by grind
  have h2 : 0 ≤ (2 * l - 1) * (2 * l - 1) := by
    by_cases hx : 2 * l - 1 < 0
    · have := Rat.mul_pos (show 0 < -(2 * l - 1) by grind) (show 0 < -(2 * l - 1) by grind)
      grind
    · exact Rat.mul_nonneg (by grind) (by grind)
  grind

/-! ## The multiplicity table -/

/-- Type I: `ξη(ξ − η)(ξ + η)`. -/
def typeI : Quartic := crossQ (-1)
/-- Type II: `ξ²η(ξ − η)`. -/
def typeII : Quartic := ⟨0, 1 / 4, -1 / 6, 0, 0⟩
/-- Type D: `ξ²η²`. -/
def typeD : Quartic := ⟨0, 0, 1 / 6, 0, 0⟩
/-- Type III: `ξ³η`. -/
def typeIII : Quartic := ⟨0, 1 / 4, 0, 0, 0⟩
/-- Type N: `ξ⁴`. -/
def typeN : Quartic := ⟨1, 0, 0, 0, 0⟩

theorem multiplicity_table :
    (∀ x y, typeII.val x y = x ^ 2 * y * (x - y)) ∧ (∀ x y, typeD.val x y = x ^ 2 * y ^ 2) ∧
    (∀ x y, typeIII.val x y = x ^ 3 * y) ∧ (∀ x y, typeN.val x y = x ^ 4) ∧
    typeI.disc ≠ 0 ∧
    typeII.disc = 0 ∧ (typeII.I ≠ 0 ∨ typeII.J ≠ 0) ∧
    typeD.disc = 0 ∧ (typeD.I ≠ 0 ∨ typeD.J ≠ 0) ∧
    typeIII.I = 0 ∧ typeIII.J = 0 ∧ typeN.I = 0 ∧ typeN.J = 0 := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp only [typeII, val]; grind
  · simp only [typeD, val]; grind
  · simp only [typeIII, val]; grind
  · simp only [typeN, val]; grind
  · exact (cross_type_I_iff (-1)).mpr ⟨by decide, by decide⟩
  all_goals simp only [typeII, typeD, typeIII, typeN, disc, I, J]
  all_goals first | grind | (left; grind)

end ObeliskV6.Bridges.PortQuartic
