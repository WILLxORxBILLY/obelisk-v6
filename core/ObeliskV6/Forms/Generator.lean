import ObeliskV6.Forms.Traceless
import ObeliskV6.Forms.Hermitian
import ObeliskV6.Forms.ComplexChange

/-!
# Forms — one generator `A = aX + bZ + jXZ`: its two parts, its square, and its three classes

Lean core only. Rational arithmetic, and the Gaussian rationals `GQ` for the factor `i`.

**The construction.** `X`, `Z` are the two swaps of `Forms.HarmonicQuadruple` and
`XZ = [[0, −1], [1, 0]]`. Every traceless 2 × 2 matrix is `A = aX + bZ + jXZ` for one triple
`(a, b, j)` (`gen`, `gen_onto`); as a `Traceless` it is `⟨b, a − j, a + j⟩`.

**Proved.**
1. `helmholtz_cartan`: the symmetric part of `A` is `aX + bZ`, the antisymmetric part is `jXZ`,
   and `A² = (a² + b² − j²)·I`. `gen_sq`: `sq A = a² + b² − j²`.
2. The class of `A` is the sign of `a² + b² − j²`, and it decides what `A` does:
   * `gen_exterior`: positive (`= s²`, `s ≠ 0`): two distinct ports (`Traceless.exterior_two_ports`).
   * `gen_interior`: negative: no port (`Traceless.interior_no_port`).
   * `gen_boundary`: zero with `A ≠ 0`: `A² = 0`, and the flow `I + tA` is a one-parameter group
     (`(I + sA)(I + tA) = I + (s + t)A`, `gen_boundary_flow`), so `exp(tA) = I + tA`: transport
     along the one port (`Traceless.boundary_square`).
   * `wick_flips`: over `GQ`, `sq (iA) = −sq A`: multiplying by `i` exchanges the exterior and
     the interior and keeps the boundary.
3. The boost continued to rapidity `iπ` is `iZ = diag(i, −i)`.
   * `boost_ipi_square`: `(iZ)² = −I`: the identity on forms, `−1` on ports.
   * `boost_ipi_inverse`: `(−iZ)(iZ) = I`, so `(−iZ)⁻¹ = iZ`.
   * `boost_ipi_reflection`: `iZ · Q · (−iZ)⁻¹ = herm(−t, x, y, −z)` for `Q = herm t x y z`: the
     wedge reflection `(t, z) ↦ (−t, −z)`, `x`, `y` fixed.
   * `real_slice_rotation`: on the real slice `Q ↦ g Q g†` the same `g = iZ` gives
     `herm(t, −x, −y, z)`, a rotation by `π`: the reflection needs the second factor
     (`Q ↦ g Q h⁻¹` with `h ≠ g†`).
   * `boost_ipi_harmonic`: on ports `iZ` acts as `w ↦ −w` (it sends `(u, w)` to `i(u, −w)`):
     it fixes `0` and `∞` and swaps `1` and `−1`.
   * `ipi_conj_XZ`: `g = [[1, i], [i/2, 1/2]]` has determinant 1 and `g · XZ = iZ · g`, with
     inverse `[[1/2, −i], [−i/2, 1]]`: `iZ` is the complex structure `XZ`, conjugated in
     `SL(2, ℚ(i))`.

Not built here: the cited positivity of the exterior's null generator (Borchers; the half-line
semigroup), which is what fixes `2π`; the PT dimer; the causal Lagrangian.
-/
namespace ObeliskV6.Forms.Generator

open ObeliskV6.Forms.HarmonicQuadruple (M2 X Z toRat)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I)

/-! ## 1. The generator over the rationals -/

/-- `A = aX + bZ + jXZ = [[b, a − j], [a + j, −b]]`. -/
def gen (a b j : Rat) : Traceless := ⟨b, a - j, a + j⟩

def addM (M N : M2 Rat) : M2 Rat := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩
def smulR (k : Rat) (M : M2 Rat) : M2 Rat := ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩

/-- `(M + Mᵀ)/2`. -/
def symPart (M : M2 Rat) : M2 Rat := ⟨M.a, (M.b + M.c) / 2, (M.b + M.c) / 2, M.d⟩
/-- `(M − Mᵀ)/2`. -/
def antiPart (M : M2 Rat) : M2 Rat := ⟨0, (M.b - M.c) / 2, (M.c - M.b) / 2, 0⟩

theorem gen_matrix (a b j : Rat) :
    (gen a b j).matrix =
      addM (addM (smulR a (toRat X)) (smulR b (toRat Z))) (smulR j (toRat (X.mul Z))) := by
  simp only [gen, Traceless.matrix, addM, smulR, toRat, X, Z, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> grind

theorem gen_onto (A : Traceless) : gen ((A.b + A.c) / 2) A.a ((A.c - A.b) / 2) = A := by
  obtain ⟨a, b, c⟩ := A
  simp only [gen, Traceless.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem gen_sq (a b j : Rat) : (gen a b j).sq = a * a + b * b - j * j := by
  simp only [gen, Traceless.sq]; grind

/-- **The Helmholtz split is the Cartan split, and the square is `a² + b² − j²`.** -/
theorem helmholtz_cartan (a b j : Rat) :
    symPart (gen a b j).matrix = addM (smulR a (toRat X)) (smulR b (toRat Z)) ∧
      antiPart (gen a b j).matrix = smulR j (toRat (X.mul Z)) ∧
      (gen a b j).matrix.mul (gen a b j).matrix = smulR (a * a + b * b - j * j) M2.one := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gen, Traceless.matrix, symPart, addM, smulR, toRat, X, Z, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> grind
  · simp only [gen, Traceless.matrix, antiPart, smulR, toRat, X, Z, M2.mul, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> grind
  · rw [mul_self, gen_sq]
    simp only [smulR, M2.one, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 2. The three classes -/

theorem gen_exterior (a b j s : Rat) (hs : s ≠ 0) (h : a * a + b * b - j * j = s * s)
    (hc : a + j ≠ 0) :
    ∃ u₁ w₁ u₂ w₂ : Rat, (gen a b j).fixPoly u₁ w₁ = 0 ∧ (gen a b j).fixPoly u₂ w₂ = 0 ∧
      (u₁ ≠ 0 ∨ w₁ ≠ 0) ∧ (u₂ ≠ 0 ∨ w₂ ≠ 0) ∧ ¬ BinaryForm.Same u₁ w₁ u₂ w₂ := by
  obtain ⟨u₁, w₁, u₂, w₂, h1, h2, n1, n2, hn⟩ :=
    exterior_two_ports (gen a b j) s hs (by rw [gen_sq]; exact h) hc
  exact ⟨u₁, w₁, u₂, w₂, h1, h2, n1, n2, hn⟩

theorem gen_interior (a b j : Rat) (h : a * a + b * b - j * j < 0) (u w : Rat)
    (hz : (gen a b j).fixPoly u w = 0) : u = 0 ∧ w = 0 :=
  interior_no_port (gen a b j) (by rw [gen_sq]; exact h) u w hz

theorem gen_boundary (a b j : Rat) (hA : gen a b j ≠ Traceless.zero) (h : a * a + b * b = j * j) :
    (gen a b j).matrix.mul (gen a b j).matrix = ⟨0, 0, 0, 0⟩ ∧
      ∃ lam p q : Rat, lam ≠ 0 ∧ (p ≠ 0 ∨ q ≠ 0) ∧
        ∀ u w, (gen a b j).fixPoly u w = lam * ((p * u + q * w) * (p * u + q * w)) := by
  have hsq : (gen a b j).sq = 0 := by rw [gen_sq]; grind
  refine ⟨?_, boundary_square _ hA hsq⟩
  rw [mul_self, hsq]

/-- `I + tA`. -/
def flow (A : Traceless) (t : Rat) : M2 Rat := ⟨1 + t * A.a, t * A.b, t * A.c, 1 - t * A.a⟩

/-- **On the boundary `exp(tA) = I + tA` is a one-parameter group.** -/
theorem gen_boundary_flow (A : Traceless) (h : A.sq = 0) (s t : Rat) :
    (flow A s).mul (flow A t) = flow A (s + t) := by
  simp only [Traceless.sq] at h
  simp only [flow, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem gen_zero_iff (a b j : Rat) : gen a b j = Traceless.zero ↔ a = 0 ∧ b = 0 ∧ j = 0 := by
  simp only [gen, Traceless.zero, Traceless.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, h1, ?_⟩ <;> grind
  · rintro ⟨rfl, rfl, rfl⟩; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `k A` for a complex traceless `A`. -/
def smulCT (k : GQ) (A : ComplexChange.CT) : ComplexChange.CT := ⟨k * A.a, k * A.b, k * A.c⟩

/-- **Multiplying by `i` flips the class.** -/
theorem wick_flips (A : Traceless) :
    (smulCT I (ComplexChange.ofReal A)).sq = -(ComplexChange.rq A.sq) := by
  have := Hermitian.hI
  simp only [smulCT, ComplexChange.ofReal, ComplexChange.CT.sq, ComplexChange.rq, Traceless.sq]
  ext <;> simp [I] <;> grind

/-! ## 3. The boost at rapidity `iπ` -/

open ObeliskV6.Forms.Hermitian (MC Ic Xc Zc herm smulM)

/-- `iZ = diag(i, −i)`. -/
def iZ : MC := smulM I Zc

theorem boost_ipi_square : iZ.mul iZ = Ic.neg := by
  have := Hermitian.hI
  simp only [iZ, smulM, Zc, Ic, M2.mul, M2.neg, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem boost_ipi_inverse : (smulM (-I) Zc).mul iZ = Ic := by
  have := Hermitian.hI
  simp only [iZ, smulM, Zc, Ic, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The wedge reflection.** `iZ · Q · (−iZ)⁻¹ = iZ · Q · iZ`. -/
theorem boost_ipi_reflection (t x y z : Rat) :
    (iZ.mul (herm t x y z)).mul iZ = herm (-t) x y (-z) := by
  have := Hermitian.hI
  simp only [iZ, smulM, Zc, herm, Hermitian.rq, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [I] <;> grind

/-- **On the real slice the same boost is a rotation by `π`.** `(iZ)† = −iZ`. -/
theorem real_slice_rotation (t x y z : Rat) :
    (iZ.mul (herm t x y z)).mul (smulM (-I) Zc) = herm t (-x) (-y) z := by
  have := Hermitian.hI
  simp only [iZ, smulM, Zc, herm, Hermitian.rq, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [I] <;> grind

/-- The action on ports `(u, w)`. -/
def portAct (M : MC) (p : GQ × GQ) : GQ × GQ := (M.a * p.1 + M.b * p.2, M.c * p.1 + M.d * p.2)

/-- **On ports, `iZ` is `w ↦ −w`.** -/
theorem boost_ipi_harmonic (u w : GQ) : portAct iZ (u, w) = (I * u, I * (-w)) := by
  simp only [portAct, iZ, smulM, Zc, Prod.mk.injEq]
  constructor <;> grind

/-- `XZ` over `GQ`. -/
def XZc : MC := Xc.mul Zc

def gConj : MC := ⟨1, I, I * ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩⟩
def gConjInv : MC := ⟨⟨1 / 2, 0⟩, -I, -(I * ⟨1 / 2, 0⟩), 1⟩

/-- **`iZ` is `XZ` conjugated in `SL(2, ℚ(i))`.** -/
theorem ipi_conj_XZ :
    gConj.mul XZc = iZ.mul gConj ∧ Hermitian.detM gConj = 1 ∧ gConj.mul gConjInv = Ic ∧
      gConjInv.mul gConj = Ic := by
  have := Hermitian.hI
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gConj, XZc, iZ, smulM, Xc, Zc, M2.mul, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [I] <;> grind
  · simp only [gConj, Hermitian.detM]; ext <;> simp [I] <;> grind
  · simp only [gConj, gConjInv, Ic, M2.mul, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [I] <;> grind
  · simp only [gConj, gConjInv, Ic, M2.mul, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [I] <;> grind

end ObeliskV6.Forms.Generator
