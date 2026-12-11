import ObeliskV6.Analysis.Substrate.CliffordCubeMatrix

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordCubeMatrix`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordCubeMatrix — `ObeliskV6/Analysis/Substrate/CliffordCubeMatrix.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.CliffordCarrier.Cube.Index : ℕ → Type :=
fun (x : ℕ) => Nat.brecOn x Obelisk.Substrate.CliffordCarrier.Cube.Index._f
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Cube.Index

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.index_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.index_card

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.index_card (n : ℕ) :
  Fintype.card (Obelisk.Substrate.CliffordCarrier.Cube.Index n) = 2 ^ n
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.index_card

/--
info: def Obelisk.Substrate.CliffordCarrier.Cube.cube.{u_1} : {R : Type u_1} →
  [CommRing R] →
    (n : ℕ) →
      (Fin n → R) →
        Matrix (Obelisk.Substrate.CliffordCarrier.Cube.Index n) (Obelisk.Substrate.CliffordCarrier.Cube.Index n) R :=
fun {R : Type u_1} [CommRing R] (x : ℕ) (x_1 : Fin x → R) =>
  Nat.brecOn (motive := fun (x : ℕ) =>
    (Fin x → R) →
      Matrix (Obelisk.Substrate.CliffordCarrier.Cube.Index x) (Obelisk.Substrate.CliffordCarrier.Cube.Index x) R)
    x Obelisk.Substrate.CliffordCarrier.Cube.cube._f x_1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Cube.cube

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.cube_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.cube_add

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.cube_add.{u_1} {R : Type u_1} [CommRing R] (n : ℕ) (x y : Fin n → R) :
  Obelisk.Substrate.CliffordCarrier.Cube.cube n (x + y) =
    Obelisk.Substrate.CliffordCarrier.Cube.cube n x + Obelisk.Substrate.CliffordCarrier.Cube.cube n y
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.cube_add

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.cube_smul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.cube_smul

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.cube_smul.{u_1} {R : Type u_1} [CommRing R] (n : ℕ) (a : R) (x : Fin n → R) :
  Obelisk.Substrate.CliffordCarrier.Cube.cube n (a • x) = a • Obelisk.Substrate.CliffordCarrier.Cube.cube n x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.cube_smul

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.cube_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.cube_square

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.cube_square.{u_1} {R : Type u_1} [CommRing R] (n : ℕ) (x : Fin n → R) :
  Obelisk.Substrate.CliffordCarrier.Cube.cube n x * Obelisk.Substrate.CliffordCarrier.Cube.cube n x =
    (∑ i : Fin n, x i * x i) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.cube_square

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.cube_transpose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.cube_transpose

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.cube_transpose.{u_1} {R : Type u_1} [CommRing R] (n : ℕ) (x : Fin n → R) :
  (Obelisk.Substrate.CliffordCarrier.Cube.cube n x).transpose = Obelisk.Substrate.CliffordCarrier.Cube.cube n x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.cube_transpose

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.cube_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.cube_trace

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.cube_trace.{u_1} {R : Type u_1} [CommRing R] (n : ℕ) (x : Fin n → R) :
  (Obelisk.Substrate.CliffordCarrier.Cube.cube n x).trace = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.cube_trace

/--
info: def Obelisk.Substrate.CliffordCarrier.Cube.realMatrix : (n : ℕ) →
  Obelisk.Substrate.CliffordCarrier.Contrast n →
    Matrix (Obelisk.Substrate.CliffordCarrier.Cube.Index n) (Obelisk.Substrate.CliffordCarrier.Cube.Index n) ℝ :=
fun (n : ℕ) (x : Obelisk.Substrate.CliffordCarrier.Contrast n) => Obelisk.Substrate.CliffordCarrier.Cube.cube n x
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Cube.realMatrix

/--
info: def Obelisk.Substrate.CliffordCarrier.Cube.complexify.{u_1} : {ι : Type u_1} → Matrix ι ι ℝ → Matrix ι ι ℂ :=
fun {ι : Type u_1} (A : Matrix ι ι ℝ) => A.map Complex.ofReal
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Cube.complexify

/--
info: def Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix : (n : ℕ) →
  Obelisk.Substrate.CliffordCarrier.Contrast n →
    Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index n) :=
fun (n : ℕ) (x : Obelisk.Substrate.CliffordCarrier.Contrast n) =>
  Obelisk.Substrate.CliffordCarrier.Cube.complexify (Obelisk.Substrate.CliffordCarrier.Cube.realMatrix n x)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_eq_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_eq_cube

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_eq_cube (n : ℕ)
  (x : Obelisk.Substrate.CliffordCarrier.Contrast n) :
  Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n x =
    Obelisk.Substrate.CliffordCarrier.Cube.cube n fun (i : Fin n) => (↑(x i) : ℂ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_eq_cube

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_add

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_add (n : ℕ) (x y : Obelisk.Substrate.CliffordCarrier.Contrast n) :
  Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n (x + y) =
    Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n x + Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n y
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_add

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_smul

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_smul (n : ℕ) (a : ℝ)
  (x : Obelisk.Substrate.CliffordCarrier.Contrast n) :
  Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n (a • x) =
    a • Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_smul

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_hermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_hermitian

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_hermitian (n : ℕ)
  (x : Obelisk.Substrate.CliffordCarrier.Contrast n) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n x) =
    Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_hermitian

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_square

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_square (n : ℕ) (x : Obelisk.Substrate.CliffordCarrier.Contrast n) :
  Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n x * Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n x =
    Obelisk.Substrate.CliffordCarrier.dot x x • 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_square

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_trace

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_trace (n : ℕ) (x : Obelisk.Substrate.CliffordCarrier.Contrast n) :
  Matrix.trace (Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n x) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix_trace

/--
info: def Obelisk.Substrate.CliffordCarrier.Cube.balancedCube : (n : ℕ) →
  Obelisk.Substrate.CliffordCarrier.BalancedData n (Obelisk.Substrate.CliffordCarrier.Cube.Index n) :=
fun (n : ℕ) =>
  { gamma := { toFun := Obelisk.Substrate.CliffordCarrier.Cube.complexMatrix n, map_add' := ⋯, map_smul' := ⋯ },
    hermitian := ⋯, square := ⋯, trace_zero := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Cube.balancedCube

/--
info: def Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv : (n : ℕ) →
  Obelisk.CliffordCube.Word n ≃ Obelisk.Substrate.CliffordCarrier.Cube.Index n :=
fun (x : ℕ) => Nat.brecOn x Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv._f
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv_false' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv_false

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv_false (n : ℕ) (w : Obelisk.CliffordCube.Word n) :
  (Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv (n + 1) :
        Obelisk.CliffordCube.Word (n + 1) → Obelisk.Substrate.CliffordCarrier.Cube.Index (n + 1))
      (false, w) =
    Sum.inl
      ((Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv n :
          Obelisk.CliffordCube.Word n → Obelisk.Substrate.CliffordCarrier.Cube.Index n)
        w)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv_false

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv_true' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv_true

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv_true (n : ℕ) (w : Obelisk.CliffordCube.Word n) :
  (Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv (n + 1) :
        Obelisk.CliffordCube.Word (n + 1) → Obelisk.Substrate.CliffordCarrier.Cube.Index (n + 1))
      (true, w) =
    Sum.inr
      ((Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv n :
          Obelisk.CliffordCube.Word n → Obelisk.Substrate.CliffordCarrier.Cube.Index n)
        w)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv_true

/--
info: 'Obelisk.Substrate.CliffordCarrier.Cube.action_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Cube.action_bridge

/--
info: Obelisk.Substrate.CliffordCarrier.Cube.action_bridge (v : List ℝ) (f : Obelisk.CliffordCube.State ℝ v.length)
  (w : Obelisk.CliffordCube.Word v.length) :
  (Obelisk.Substrate.CliffordCarrier.Cube.realMatrix v.length fun (i : Fin v.length) => v.get i).mulVec
      (fun (j : Obelisk.Substrate.CliffordCarrier.Cube.Index v.length) =>
        f
          (((Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv v.length).symm :
              Obelisk.Substrate.CliffordCarrier.Cube.Index v.length → Obelisk.CliffordCube.Word v.length)
            j))
      ((Obelisk.Substrate.CliffordCarrier.Cube.wordEquiv v.length :
          Obelisk.CliffordCube.Word v.length → Obelisk.Substrate.CliffordCarrier.Cube.Index v.length)
        w) =
    Obelisk.CliffordCube.action v f w
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Cube.action_bridge
