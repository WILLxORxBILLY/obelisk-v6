import ObeliskV6.Bridges.BoundaryCharacters
import ObeliskV6.Bridges.QuaternionFourClass
import ObeliskV6.Bridges.RefinementTable
import ObeliskV6.Bridges.SignedWords
import ObeliskV6.Bridges.SpinBoundary

/-!
# Join: the cone's quaternion extension is the `Q₈` factor of the boundary group

Lean core only. Joins `Bridges.QuaternionFourClass` (the boundary group `G = Q₈ × ℤ/2`,
`8a + q`) to `Bridges.RefinementTable` (the cone's extension of the Klein four-group, the
row with extension `Q₈`) and to the traceless words of `Bridges.SpinBoundary`.

**The stated choice:** `(s, a)` in the cone's extension is sent to `(−1)^s i^{a₂} j^{a₁}` in
the encoding of `QuaternionClass.Q`, where `i` is `1`, `j` is `2` and `k = ij` is `3`. The
`ℤ/2` factor of `G` (the nappe bit `aa`) is `0` on this image.

**Proved.**
* `toQ_hom`: `toQ` is a homomorphism from the cone's extension
  `emul (beta (true, true))` to `QuaternionClass.mul`.
* `toQ_injective`, `q8_factor`: it is bijective onto the elements of `G` with nappe bit `0`.
* `cone_q8_hom`: the same map, read through `ι` and `gmul`, is a homomorphism into `G`.
* `cone_lift_reads`, `lift_compatible`: `toQ` is the reading of `RefinementTable.coneLift` as a
  quaternion, and that reading preserves the product.
* `reflections_are_words`: the lifts of `X`, `Z`, `XZ` in `Q₈` are `i`, `j`, `k`, and the integer
  matrices of those words are the traceless elements `tX`, `tZ`, `tXZ`.
* `characters_on_reflections`: the abelianization of those three lifts is `(1,0,0)`, `(0,1,0)`,
  `(1,1,0)`, and the squares of the three traceless words are `+1`, `+1`, `−1`.
* **Group-law distinction (`Q₈` vs `D₈`):** the traceless word matrices `tX, tZ` satisfy
  `tX² = tZ² = +I` and generate the dihedral group `D₈`, whereas `i, j ∈ Q₈` satisfy
  `i² = j² = −1`. Thus `Q₈` and `D₈` are inequivalent central extensions of the Klein four-group
  `K`: the correspondence `(i, j, k) ↔ (tX, tZ, tXZ)` matches their **commutators** (`−1` / `−I`)
  and their projective images in `K`, and is **not** a group homomorphism `Q₈ → D₈`. (Multiplying
  by `√(−1)` yields anti-Hermitian `iX, iZ` with `(iX)² = (iZ)² = −I`, which are no longer
  self-adjoint involutions.)
* `q8_invariant_characters`: the four characters of `G` that ignore the nappe, read on a cone
  element `(s, a)`, are the bits `p a₂ + q a₁`.

Not built here: the action of these characters on a port of `tX` or `tZ`.
-/

namespace ObeliskV6.Bridges.ConeBoundaryGroup

open ObeliskV6.Bridges.QuaternionClass
open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Bridges.RefinementTable
open ObeliskV6.Bridges.BoundaryCharacters
open ObeliskV6.Bridges.SpinBoundary
open ObeliskV6.Forms.HarmonicQuadruple
open ObeliskV6.Forms.Traceless

/-- `(s, (a₁, a₂)) ↦ (−1)^s i^{a₂} j^{a₁}` in the encoding `4s + 2 a₁ + a₂` of `Q₈`. -/
def toQ (x : Bool × ObeliskV6.Cocycles.Z2xZ2.G) : Q :=
  ⟨((if x.1 then 4 else 0) + (if x.2.1 then 2 else 0) + (if x.2.2 then 1 else 0)) % 8,
    Nat.mod_lt _ (by decide)⟩

/-- Read a signed blade of the cone's quaternion lift as an element of `Q₈`. -/
def ofBlade (b : Int × Nat) : Q :=
  let n : Nat :=
    if b.1 == 1 && b.2 == 0 then 0
    else if b.1 == 1 && b.2 == 12 then 1
    else if b.1 == 1 && b.2 == 10 then 2
    else if b.1 == -1 && b.2 == 6 then 3
    else if b.1 == -1 && b.2 == 0 then 4
    else if b.1 == -1 && b.2 == 12 then 5
    else if b.1 == -1 && b.2 == 10 then 6
    else if b.1 == 1 && b.2 == 6 then 7
    else 0
  ⟨n % 8, Nat.mod_lt _ (by decide)⟩

/-- The integer matrix of a signed word, as a rational matrix. -/
def ratMat (M : M2 Int) : M2 Rat :=
  ⟨(M.a : Rat), (M.b : Rat), (M.c : Rat), (M.d : Rat)⟩

/-- **`toQ` is a homomorphism** onto the cone's `Q₈`. -/
theorem toQ_hom (s a1 a2 t b1 b2 : Bool) :
    mul (toQ (s, (a1, a2))) (toQ (t, (b1, b2))) =
      toQ (emul (beta (true, true)) (s, (a1, a2)) (t, (b1, b2))) := by
  decide +revert

theorem toQ_injective (s a1 a2 t b1 b2 : Bool) :
    toQ (s, (a1, a2)) = toQ (t, (b1, b2)) ↔ s = t ∧ a1 = b1 ∧ a2 = b2 := by
  decide +revert

/-- The image of `ι ∘ toQ` is exactly the subgroup killed by the nappe bit. -/
theorem q8_factor (g : G) :
    aa g = 0 ↔ ∃ s a1 a2 : Bool, ι (toQ (s, (a1, a2))) = g := by
  decide +revert

/-- The same homomorphism, as a map into `G = Q₈ × ℤ/2`. -/
theorem cone_q8_hom (s a1 a2 t b1 b2 : Bool) :
    gmul (ι (toQ (s, (a1, a2)))) (ι (toQ (t, (b1, b2)))) =
      ι (toQ (emul (beta (true, true)) (s, (a1, a2)) (t, (b1, b2)))) := by
  decide +revert

/-- `toQ` reads `coneLift`. -/
theorem cone_lift_reads (s a1 a2 : Bool) :
    ofBlade (coneLift (s, (a1, a2))) = toQ (s, (a1, a2)) := by
  decide +revert

/-- The blade product, read as a quaternion, is the quaternion product. -/
theorem lift_compatible (s a1 a2 t b1 b2 : Bool) :
    ofBlade (coneLift (emul (beta (true, true)) (s, (a1, a2)) (t, (b1, b2)))) =
      mul (ofBlade (coneLift (s, (a1, a2)))) (ofBlade (coneLift (t, (b1, b2)))) := by
  decide +revert

theorem word_matrix_X : ratMat (ObeliskV6.Bridges.SignedWords.W gX).matrix = tX.matrix := by
  have hx : (ObeliskV6.Bridges.SignedWords.W gX).matrix = ⟨0, 1, 1, 0⟩ :=
    words_are_traceless.1
  simp only [ratMat, hx, tX, Traceless.matrix]; grind

theorem word_matrix_Z : ratMat (ObeliskV6.Bridges.SignedWords.W gZ).matrix = tZ.matrix := by
  have hz : (ObeliskV6.Bridges.SignedWords.W gZ).matrix = ⟨1, 0, 0, -1⟩ :=
    words_are_traceless.2.1
  simp only [ratMat, hz, tZ, Traceless.matrix]; grind

theorem word_matrix_XZ : ratMat (ObeliskV6.Bridges.SignedWords.W gXZ).matrix = tXZ.matrix := by
  have hxz : (ObeliskV6.Bridges.SignedWords.W gXZ).matrix = ⟨0, -1, 1, 0⟩ :=
    words_are_traceless.2.2
  simp only [ratMat, hxz, tXZ, Traceless.matrix]; grind

/-- **The reflections `X`, `Z`, `XZ` are `i`, `j`, `k`, and their words are the traceless
matrices `tX`, `tZ`, `tXZ`.** -/
theorem reflections_are_words :
    ι (toQ (false, gX)) = 1 ∧ ratMat (ObeliskV6.Bridges.SignedWords.W gX).matrix = tX.matrix ∧
    ι (toQ (false, gZ)) = 2 ∧ ratMat (ObeliskV6.Bridges.SignedWords.W gZ).matrix = tZ.matrix ∧
    ι (toQ (false, gXZ)) = 3 ∧ ratMat (ObeliskV6.Bridges.SignedWords.W gXZ).matrix = tXZ.matrix := by
  refine ⟨?_, word_matrix_X, ?_, word_matrix_Z, ?_, word_matrix_XZ⟩
  · decide
  · decide
  · decide

/-- **The abelianization of those lifts, and the square of each traceless word.** -/
theorem characters_on_reflections :
    ab (ι (toQ (false, gX))) = (true, false, false) ∧ tX.sq = 1 ∧
    ab (ι (toQ (false, gZ))) = (false, true, false) ∧ tZ.sq = 1 ∧
    ab (ι (toQ (false, gXZ))) = (true, true, false) ∧ tXZ.sq = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · simp only [tX, Traceless.sq]; grind
  · decide
  · simp only [tZ, Traceless.sq]; grind
  · decide
  · simp only [tXZ, Traceless.sq]; grind

/-- **The four characters trivial on the nappe, read on the cone.** -/
theorem q8_invariant_characters (p q s a1 a2 : Bool) :
    IsChar (fun g => dot3 (p, q, false) (ab g)) ∧
      dot3 (p, q, false) (ab (ι (toQ (s, (a1, a2))))) = xor (p && a2) (q && a1) := by
  refine ⟨chars_from_ab (p, q, false), ?_⟩
  have h : ab (ι (toQ (s, (a1, a2)))) = (a2, a1, false) := by decide +revert
  cases p <;> cases q <;> cases a1 <;> cases a2 <;> simp [h, dot3]

end ObeliskV6.Bridges.ConeBoundaryGroup
