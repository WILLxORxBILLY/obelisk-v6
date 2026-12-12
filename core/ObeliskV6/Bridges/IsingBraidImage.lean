import ObeliskV6.Fusion.CrossingPowers

/-!
# Join: the Ising braid image is finite — two perpendicular quarter turns give the octahedral group

Lean core only. Continues `Fusion.CrossingPowers`: at the Ising level `σ⁴ = A⁴`, so up to the
scalar each crossing has order 4, and on the pairing space its square is a pairing mirror. On the
Bloch sphere of the pairing space the two crossings act as quarter turns about two perpendicular
axes (the two channel bases). This module proves what that leaves: two perpendicular quarter turns
satisfy the braid relation and generate a group of order 24, the rotation group of the cube.

**Choice.** The two axes are the coordinate axes `x` and `y` of `ℤ³`; `R₁`, `R₂` are the quarter
turns about them. The identification of the crossings with these rotations is the reading of
`Fusion.CrossingPowers` above, not a theorem here.

* `quarter_turns`: `R₁⁴ = R₂⁴ = 1`, `R₁² ≠ 1`, and `R₁R₂R₁ = R₂R₁R₂` (the braid relation).
* `generated`: the closure of `{1}` under right multiplication by `R₁` and `R₂` has exactly 24
  elements, all signed permutation matrices of determinant 1, and is closed under products: the
  image of the three-strand braid group is a finite group of order 24.
* `cube_group`: those 24 are every signed permutation matrix of determinant 1 (the octahedral
  rotation group), and `R₁R₂` has order 3 (a turn about a body diagonal).
-/

namespace ObeliskV6.Bridges.IsingBraidImage

/-- A `3 × 3` integer matrix by rows. -/
structure M3 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  i : Int
  deriving DecidableEq, Repr

def M3.mul (M N : M3) : M3 :=
  ⟨M.a * N.a + M.b * N.d + M.c * N.g, M.a * N.b + M.b * N.e + M.c * N.h,
   M.a * N.c + M.b * N.f + M.c * N.i,
   M.d * N.a + M.e * N.d + M.f * N.g, M.d * N.b + M.e * N.e + M.f * N.h,
   M.d * N.c + M.e * N.f + M.f * N.i,
   M.g * N.a + M.h * N.d + M.i * N.g, M.g * N.b + M.h * N.e + M.i * N.h,
   M.g * N.c + M.h * N.f + M.i * N.i⟩

def M3.one : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def M3.det (M : M3) : Int :=
  M.a * (M.e * M.i - M.f * M.h) - M.b * (M.d * M.i - M.f * M.g) + M.c * (M.d * M.h - M.e * M.g)

/-- The quarter turn about `x`. -/
def R1 : M3 := ⟨1, 0, 0, 0, 0, -1, 0, 1, 0⟩
/-- The quarter turn about `y`. -/
def R2 : M3 := ⟨0, 0, 1, 0, 1, 0, -1, 0, 0⟩

theorem quarter_turns :
    ((R1.mul R1).mul R1).mul R1 = M3.one ∧ ((R2.mul R2).mul R2).mul R2 = M3.one ∧
      R1.mul R1 ≠ M3.one ∧ R2.mul R2 ≠ M3.one ∧
      (R1.mul R2).mul R1 = (R2.mul R1).mul R2 := by decide

/-- One closure step: add the right products by `R₁` and `R₂`. -/
def step (L : List M3) : List M3 :=
  (L ++ L.map (fun M => M.mul R1) ++ L.map (fun M => M.mul R2)).eraseDups

def closureN : Nat → List M3
  | 0 => [M3.one]
  | n + 1 => step (closureN n)

def grp : List M3 := closureN 8

/-- A signed permutation matrix: each row and column has one entry `±1`, the rest `0`. -/
def signedPerms : List M3 :=
  let perms : List (Nat × Nat × Nat) := [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
  let signs : List Int := [1, -1]
  let row : Nat → Int → Int × Int × Int := fun k s =>
    if k = 0 then (s, 0, 0) else if k = 1 then (0, s, 0) else (0, 0, s)
  perms.flatMap fun p => signs.flatMap fun s1 => signs.flatMap fun s2 => signs.map fun s3 =>
    let r1 := row p.1 s1
    let r2 := row p.2.1 s2
    let r3 := row p.2.2 s3
    ⟨r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2, r3.1, r3.2.1, r3.2.2⟩

def rotations : List M3 := signedPerms.filter (fun M => M.det == 1)

/-- **The braid image is a group of order 24.** -/
theorem generated :
    grp.length = 24 ∧ step grp = grp ∧
      grp.all (fun M => grp.all fun N => grp.contains (M.mul N)) = true ∧
      grp.all (fun M => rotations.contains M) = true := by
  decide +kernel

/-- **It is the rotation group of the cube.** -/
theorem cube_group :
    rotations.length = 24 ∧ rotations.all (fun M => grp.contains M) = true ∧
      (R1.mul R2) ≠ M3.one ∧ (R1.mul R2).mul (R1.mul R2) ≠ M3.one ∧
      ((R1.mul R2).mul (R1.mul R2)).mul (R1.mul R2) = M3.one := by
  decide +kernel

end ObeliskV6.Bridges.IsingBraidImage
