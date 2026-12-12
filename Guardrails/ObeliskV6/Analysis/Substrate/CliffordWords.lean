import ObeliskV6.Analysis.Substrate.CliffordWords

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordWords`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordWords — `ObeliskV6/Analysis/Substrate/CliffordWords.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.CliffordCarrier.Words.Mask : ℕ → Type :=
fun (d : ℕ) => Finset (Fin d)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.Mask

/--
info: @[reducible] def Obelisk.Substrate.CliffordCarrier.Words.Carrier : ℕ → Type :=
fun (d : ℕ) => Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.Carrier

/--
info: def Obelisk.Substrate.CliffordCarrier.Words.gen : (d : ℕ) → Fin d → Obelisk.Substrate.CliffordCarrier.Words.Carrier d :=
fun (d : ℕ) (i : Fin d) =>
  ((Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).gamma :
      Obelisk.Substrate.CliffordCarrier.Contrast d →
        Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
    (Obelisk.Substrate.CliffordCarrier.axis i)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.gen

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.gen_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.gen_hermitian

/--
info: Obelisk.Substrate.CliffordCarrier.Words.gen_hermitian (d : ℕ) (i : Fin d) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordCarrier.Words.gen d i) =
    Obelisk.Substrate.CliffordCarrier.Words.gen d i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.gen_hermitian

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.gen_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.gen_square

/--
info: Obelisk.Substrate.CliffordCarrier.Words.gen_square (d : ℕ) (i : Fin d) :
  Obelisk.Substrate.CliffordCarrier.Words.gen d i * Obelisk.Substrate.CliffordCarrier.Words.gen d i = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.gen_square

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.gen_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.gen_transpose

/--
info: Obelisk.Substrate.CliffordCarrier.Words.gen_transpose (d : ℕ) (i : Fin d) :
  Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.gen d i) = Obelisk.Substrate.CliffordCarrier.Words.gen d i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.gen_transpose

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.gen_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.gen_anti

/--
info: Obelisk.Substrate.CliffordCarrier.Words.gen_anti (d : ℕ) (i j : Fin d) (hij : i ≠ j) :
  Obelisk.Substrate.CliffordCarrier.Words.gen d i * Obelisk.Substrate.CliffordCarrier.Words.gen d j =
    -(Obelisk.Substrate.CliffordCarrier.Words.gen d j * Obelisk.Substrate.CliffordCarrier.Words.gen d i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.gen_anti

/--
info: def Obelisk.Substrate.CliffordCarrier.Words.tri : ℕ → ℕ :=
fun (x : ℕ) => Nat.brecOn x Obelisk.Substrate.CliffordCarrier.Words.tri._f
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.tri

/--
info: def Obelisk.Substrate.CliffordCarrier.Words.rawList : (d : ℕ) →
  List (Fin d) → Obelisk.Substrate.CliffordCarrier.Words.Carrier d :=
fun (d : ℕ) (l : List (Fin d)) => (List.map (Obelisk.Substrate.CliffordCarrier.Words.gen d) l).prod
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.rawList

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.raw_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.raw_nil

/--
info: Obelisk.Substrate.CliffordCarrier.Words.raw_nil (d : ℕ) : Obelisk.Substrate.CliffordCarrier.Words.rawList d [] = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.raw_nil

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.raw_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.raw_cons

/--
info: Obelisk.Substrate.CliffordCarrier.Words.raw_cons (d : ℕ) (i : Fin d) (l : List (Fin d)) :
  Obelisk.Substrate.CliffordCarrier.Words.rawList d (i :: l) =
    Obelisk.Substrate.CliffordCarrier.Words.gen d i * Obelisk.Substrate.CliffordCarrier.Words.rawList d l
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.raw_cons

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.raw_mul_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.raw_mul_gen

/--
info: Obelisk.Substrate.CliffordCarrier.Words.raw_mul_gen (d : ℕ) (l : List (Fin d)) (i : Fin d) (hi : i ∉ l) :
  Obelisk.Substrate.CliffordCarrier.Words.rawList d l * Obelisk.Substrate.CliffordCarrier.Words.gen d i =
    (-1) ^ l.length •
      (Obelisk.Substrate.CliffordCarrier.Words.gen d i * Obelisk.Substrate.CliffordCarrier.Words.rawList d l)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.raw_mul_gen

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.raw_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.raw_transpose

/--
info: Obelisk.Substrate.CliffordCarrier.Words.raw_transpose (d : ℕ) (l : List (Fin d)) (hl : l.Nodup) :
  Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.rawList d l) =
    (-1) ^ Obelisk.Substrate.CliffordCarrier.Words.tri l.length • Obelisk.Substrate.CliffordCarrier.Words.rawList d l
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.raw_transpose

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.raw_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.raw_adjoint

/--
info: Obelisk.Substrate.CliffordCarrier.Words.raw_adjoint (d : ℕ) (l : List (Fin d)) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordCarrier.Words.rawList d l) =
    Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.rawList d l)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.raw_adjoint

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.raw_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.raw_orthogonal

/--
info: Obelisk.Substrate.CliffordCarrier.Words.raw_orthogonal (d : ℕ) (l : List (Fin d)) :
  Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.rawList d l) *
      Obelisk.Substrate.CliffordCarrier.Words.rawList d l =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.raw_orthogonal

/--
info: def Obelisk.Substrate.CliffordCarrier.Words.word : (d : ℕ) →
  Obelisk.Substrate.CliffordCarrier.Words.Mask d → Obelisk.Substrate.CliffordCarrier.Words.Carrier d :=
fun (d : ℕ) (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) =>
  Complex.I ^ Obelisk.Substrate.CliffordCarrier.Words.tri (Finset.card S) •
    Obelisk.Substrate.CliffordCarrier.Words.rawList d (Finset.sort S fun (x1 x2 : Fin d) => x1 ≤ x2)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.word

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_empty

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_empty (d : ℕ) : Obelisk.Substrate.CliffordCarrier.Words.word d ∅ = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_empty

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_singleton

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_singleton (d : ℕ) (i : Fin d) :
  Obelisk.Substrate.CliffordCarrier.Words.word d {i} = Obelisk.Substrate.CliffordCarrier.Words.gen d i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_singleton

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_transpose

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_transpose (d : ℕ) (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.word d S) =
    (-1) ^ Obelisk.Substrate.CliffordCarrier.Words.tri (Finset.card S) •
      Obelisk.Substrate.CliffordCarrier.Words.word d S
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_transpose

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_hermitian

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_hermitian (d : ℕ) (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordCarrier.Words.word d S) =
    Obelisk.Substrate.CliffordCarrier.Words.word d S
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_hermitian

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_square

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_square (d : ℕ) (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Obelisk.Substrate.CliffordCarrier.Words.word d S * Obelisk.Substrate.CliffordCarrier.Words.word d S = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_square

/--
info: def Obelisk.Substrate.CliffordCarrier.Words.signC : Bool → ℂ :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.signC

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.signC_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.signC_sq

/--
info: Obelisk.Substrate.CliffordCarrier.Words.signC_sq (b : Bool) :
  Obelisk.Substrate.CliffordCarrier.Words.signC b * Obelisk.Substrate.CliffordCarrier.Words.signC b = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.signC_sq

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.signC_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.signC_star

/--
info: Obelisk.Substrate.CliffordCarrier.Words.signC_star (b : Bool) :
  star (Obelisk.Substrate.CliffordCarrier.Words.signC b) = Obelisk.Substrate.CliffordCarrier.Words.signC b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.signC_star

/--
info: def Obelisk.Substrate.CliffordCarrier.Words.signMatrix : (n : ℕ) →
  (Fin n → Bool) → Obelisk.Substrate.CliffordCarrier.Words.Carrier n :=
fun (x : ℕ) (x_1 : Fin x → Bool) =>
  Nat.brecOn (motive := fun (x : ℕ) => (Fin x → Bool) → Obelisk.Substrate.CliffordCarrier.Words.Carrier x) x
    Obelisk.Substrate.CliffordCarrier.Words.signMatrix._f x_1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.signMatrix

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.signMatrix_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.signMatrix_square

/--
info: Obelisk.Substrate.CliffordCarrier.Words.signMatrix_square (n : ℕ) (s : Fin n → Bool) :
  Obelisk.Substrate.CliffordCarrier.Words.signMatrix n s * Obelisk.Substrate.CliffordCarrier.Words.signMatrix n s = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.signMatrix_square

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.signMatrix_hermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.signMatrix_hermitian

/--
info: Obelisk.Substrate.CliffordCarrier.Words.signMatrix_hermitian (n : ℕ) (s : Fin n → Bool) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordCarrier.Words.signMatrix n s) =
    Obelisk.Substrate.CliffordCarrier.Words.signMatrix n s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.signMatrix_hermitian

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_cube

/--
info: Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_cube (n : ℕ) (s : Fin n → Bool) (x : Fin n → ℂ) :
  Obelisk.Substrate.CliffordCarrier.Words.signMatrix n s * Obelisk.Substrate.CliffordCarrier.Cube.cube n x *
      Obelisk.Substrate.CliffordCarrier.Words.signMatrix n s =
    Obelisk.Substrate.CliffordCarrier.Cube.cube n fun (i : Fin n) =>
      Obelisk.Substrate.CliffordCarrier.Words.signC (s i) * x i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_cube

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_gen

/--
info: Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_gen (d : ℕ) (s : Fin d → Bool) (i : Fin d) :
  Obelisk.Substrate.CliffordCarrier.Words.signMatrix d s * Obelisk.Substrate.CliffordCarrier.Words.gen d i *
      Obelisk.Substrate.CliffordCarrier.Words.signMatrix d s =
    Obelisk.Substrate.CliffordCarrier.Words.signC (s i) • Obelisk.Substrate.CliffordCarrier.Words.gen d i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_gen

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_raw

/--
info: Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_raw (d : ℕ) (s : Fin d → Bool) (l : List (Fin d)) :
  Obelisk.Substrate.CliffordCarrier.Words.signMatrix d s * Obelisk.Substrate.CliffordCarrier.Words.rawList d l *
      Obelisk.Substrate.CliffordCarrier.Words.signMatrix d s =
    (List.map (fun (i : Fin d) => Obelisk.Substrate.CliffordCarrier.Words.signC (s i)) l).prod •
      Obelisk.Substrate.CliffordCarrier.Words.rawList d l
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_raw

/--
info: def Obelisk.Substrate.CliffordCarrier.Words.char : {d : ℕ} →
  Obelisk.Substrate.CliffordCarrier.Words.Mask d → Obelisk.Substrate.CliffordCarrier.Words.Mask d → ℝ :=
fun {d : ℕ} (S T : Obelisk.Substrate.CliffordCarrier.Words.Mask d) => ∏ i ∈ S, if i ∈ T then -1 else 1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.char

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.char_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.char_symm

/--
info: Obelisk.Substrate.CliffordCarrier.Words.char_symm {d : ℕ} (S T : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Obelisk.Substrate.CliffordCarrier.Words.char S T = Obelisk.Substrate.CliffordCarrier.Words.char T S
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.char_symm

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.char_empty_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.char_empty_left

/--
info: Obelisk.Substrate.CliffordCarrier.Words.char_empty_left {d : ℕ} (T : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Obelisk.Substrate.CliffordCarrier.Words.char ∅ T = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.char_empty_left

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.char_empty_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.char_empty_right

/--
info: Obelisk.Substrate.CliffordCarrier.Words.char_empty_right {d : ℕ} (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Obelisk.Substrate.CliffordCarrier.Words.char S ∅ = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.char_empty_right

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.char_single_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.char_single_left

/--
info: Obelisk.Substrate.CliffordCarrier.Words.char_single_left {d : ℕ} (i : Fin d)
  (T : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Obelisk.Substrate.CliffordCarrier.Words.char {i} T = if i ∈ T then -1 else 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.char_single_left

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.char_single_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.char_single_right

/--
info: Obelisk.Substrate.CliffordCarrier.Words.char_single_right {d : ℕ} (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d)
  (i : Fin d) : Obelisk.Substrate.CliffordCarrier.Words.char S {i} = if i ∈ S then -1 else 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.char_single_right

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_word

/--
info: Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_word (d : ℕ)
  (T S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  ((Obelisk.Substrate.CliffordCarrier.Words.signMatrix d fun (i : Fin d) => decide (i ∈ T)) *
        Obelisk.Substrate.CliffordCarrier.Words.word d S *
      Obelisk.Substrate.CliffordCarrier.Words.signMatrix d fun (i : Fin d) => decide (i ∈ T)) =
    (↑(Obelisk.Substrate.CliffordCarrier.Words.char S T) : ℂ) • Obelisk.Substrate.CliffordCarrier.Words.word d S
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.signMatrix_conj_word

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.trace_word_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.trace_word_pair

/--
info: Obelisk.Substrate.CliffordCarrier.Words.trace_word_pair (d : ℕ) (S T : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  (Obelisk.Substrate.CliffordCarrier.Words.word d S * Obelisk.Substrate.CliffordCarrier.Words.word d T).trace =
    if S = T then (↑(2 ^ d) : ℂ) else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.trace_word_pair

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.trace_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.trace_word

/--
info: Obelisk.Substrate.CliffordCarrier.Words.trace_word (d : ℕ) (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Matrix.trace (Obelisk.Substrate.CliffordCarrier.Words.word d S) = if S = ∅ then (↑(2 ^ d) : ℂ) else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.trace_word

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_double_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_double_raw

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_double_raw (d : ℕ) (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.word d S))
      (Obelisk.Substrate.CliffordCarrier.Words.word d S) =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2)
      (Obelisk.Substrate.CliffordCarrier.Words.rawList d (Finset.sort S fun (x1 x2 : Fin d) => x1 ≤ x2))
      (Obelisk.Substrate.CliffordCarrier.Words.rawList d (Finset.sort S fun (x1 x2 : Fin d) => x1 ≤ x2))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_double_raw

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_pair_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_pair_ordered

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_pair_ordered (d : ℕ) (i j : Fin d) (hij : i < j) :
  Obelisk.Substrate.CliffordCarrier.Words.word d {i, j} =
    Complex.I • (Obelisk.Substrate.CliffordCarrier.Words.gen d i * Obelisk.Substrate.CliffordCarrier.Words.gen d j)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_pair_ordered

/--
info: def Obelisk.Substrate.CliffordCarrier.Words.maskOf : {d : ℕ} →
  Obelisk.Substrate.CliffordCarrier.Words.Mask d → Obelisk.Substrate.CliffordSign.Mask d :=
fun {d : ℕ} (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) (i : Fin d) => decide (i ∈ S)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.Words.maskOf

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.gen_eq_sign_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.gen_eq_sign_gen

/--
info: Obelisk.Substrate.CliffordCarrier.Words.gen_eq_sign_gen (d : ℕ) (i : Fin d) :
  Obelisk.Substrate.CliffordCarrier.Words.gen d i =
    Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.gen_eq_sign_gen

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.doubled_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.doubled_eq

/--
info: Obelisk.Substrate.CliffordCarrier.Words.doubled_eq (d : ℕ) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
      (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d) i =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Obelisk.Substrate.CliffordCarrier.Words.gen d i)
      (Obelisk.Substrate.CliffordCarrier.Words.gen d i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.doubled_eq

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.doubled_mul_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.doubled_mul_joint

/--
info: Obelisk.Substrate.CliffordCarrier.Words.doubled_mul_joint (d : ℕ) (i : Fin d)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Obelisk.Substrate.CliffordCarrier.Words.gen d i)
        (Obelisk.Substrate.CliffordCarrier.Words.gen d i) *
      Obelisk.Substrate.CliffordSign.joint
        (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
        s =
    Obelisk.Substrate.CliffordSign.sign (s i) •
      Obelisk.Substrate.CliffordSign.joint
        (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
        s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.doubled_mul_joint

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.raw_double_mul_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.raw_double_mul_joint

/--
info: Obelisk.Substrate.CliffordCarrier.Words.raw_double_mul_joint (d : ℕ) (l : List (Fin d))
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Obelisk.Substrate.CliffordCarrier.Words.rawList d l)
        (Obelisk.Substrate.CliffordCarrier.Words.rawList d l) *
      Obelisk.Substrate.CliffordSign.joint
        (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
        s =
    (List.map (fun (i : Fin d) => Obelisk.Substrate.CliffordSign.sign (s i)) l).prod •
      Obelisk.Substrate.CliffordSign.joint
        (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
        s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.raw_double_mul_joint

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.chi_maskOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.chi_maskOf

/--
info: Obelisk.Substrate.CliffordCarrier.Words.chi_maskOf {d : ℕ} (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi (Obelisk.Substrate.CliffordCarrier.Words.maskOf S) s =
    (List.map (fun (i : Fin d) => Obelisk.Substrate.CliffordSign.sign (s i))
        (Finset.sort S fun (x1 x2 : Fin d) => x1 ≤ x2)).prod
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.chi_maskOf

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_double_eq_sign_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_double_eq_sign_word

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_double_eq_sign_word (d : ℕ)
  (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.word d S))
      (Obelisk.Substrate.CliffordCarrier.Words.word d S) =
    Obelisk.Substrate.CliffordSign.word
      (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
        (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
      (Obelisk.Substrate.CliffordCarrier.Words.maskOf S)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_double_eq_sign_word

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.two_tri' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.two_tri

/--
info: Obelisk.Substrate.CliffordCarrier.Words.two_tri (n : ℕ) :
  2 * Obelisk.Substrate.CliffordCarrier.Words.tri n = n * (n - 1)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.two_tri

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.tri_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.tri_eq

/--
info: Obelisk.Substrate.CliffordCarrier.Words.tri_eq (n : ℕ) : Obelisk.Substrate.CliffordCarrier.Words.tri n = n * (n - 1) / 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.tri_eq

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.word_transpose_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.word_transpose_closed

/--
info: Obelisk.Substrate.CliffordCarrier.Words.word_transpose_closed (d : ℕ)
  (S : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.word d S) =
    (-1) ^ (Finset.card S * (Finset.card S - 1) / 2) • Obelisk.Substrate.CliffordCarrier.Words.word d S
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.word_transpose_closed

/--
info: 'Obelisk.Substrate.CliffordCarrier.Words.cube_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.Words.cube_words

/--
info: Obelisk.Substrate.CliffordCarrier.Words.cube_words (d : ℕ) (S T : Obelisk.Substrate.CliffordCarrier.Words.Mask d) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordCarrier.Words.word d S) =
      Obelisk.Substrate.CliffordCarrier.Words.word d S ∧
    Obelisk.Substrate.CliffordCarrier.Words.word d S * Obelisk.Substrate.CliffordCarrier.Words.word d S = 1 ∧
      Matrix.transpose (Obelisk.Substrate.CliffordCarrier.Words.word d S) =
          (-1) ^ (Finset.card S * (Finset.card S - 1) / 2) • Obelisk.Substrate.CliffordCarrier.Words.word d S ∧
        (Obelisk.Substrate.CliffordCarrier.Words.word d S * Obelisk.Substrate.CliffordCarrier.Words.word d T).trace =
          if S = T then (↑(2 ^ d) : ℂ) else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.Words.cube_words

/--
info: def Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry : ObeliskV6.Bridges.QuaternionClass.Q →
  Fin 2 → Fin 2 → ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) (i j : Fin 2) =>
  have A := ObeliskV6.Analysis.Memory.NonInvertibleCharge.rho g;
  if i = 0 then if j = 0 then A.1 else A.2.1 else if j = 0 then A.2.2.1 else A.2.2.2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex : Type :=
Fin 2 × Fin 2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.NativeJoin.NativeIntMat : Type :=
Matrix Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex ℤ
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.NativeIntMat

/--
info: def Obelisk.Substrate.CliffordSign.NativeJoin.nativeDoubleInt : ObeliskV6.Bridges.QuaternionClass.Q →
  Obelisk.Substrate.CliffordSign.NativeJoin.NativeIntMat :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) (u v : Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex) =>
  have x := Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry g u.1 v.1;
  have y := Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry g u.2 v.2;
  x.1 * y.1 + x.2 * y.2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.nativeDoubleInt

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.nativeDouble_imag_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.nativeDouble_imag_zero

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.nativeDouble_imag_zero (g : ObeliskV6.Bridges.QuaternionClass.Q)
  (u v : Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex) :
  (Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry g u.1 v.1).1 *
        (Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry g u.2 v.2).2 -
      (Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry g u.1 v.1).2 *
        (Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry g u.2 v.2).1 =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.nativeDouble_imag_zero

/--
info: def Obelisk.Substrate.CliffordSign.NativeJoin.giComplex : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI → ℂ :=
fun (z : ObeliskV6.Analysis.Memory.NonInvertibleCharge.GI) => (↑z.1 : ℂ) + (↑z.2 : ℂ) * Complex.I
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.giComplex

/--
info: def Obelisk.Substrate.CliffordSign.NativeJoin.nativeRho : ObeliskV6.Bridges.QuaternionClass.Q →
  Obelisk.Substrate.CliffordCarrier.Mat (Fin 2) :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) (i j : Fin 2) =>
  Obelisk.Substrate.CliffordSign.NativeJoin.giComplex (Obelisk.Substrate.CliffordSign.NativeJoin.rhoEntry g i j)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.nativeRho

/--
info: def Obelisk.Substrate.CliffordSign.NativeJoin.castNative : Obelisk.Substrate.CliffordSign.NativeJoin.NativeIntMat →
  Obelisk.Substrate.CliffordCarrier.Mat Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex :=
fun (A : Obelisk.Substrate.CliffordSign.NativeJoin.NativeIntMat) => Matrix.map A (⇑(Int.castRingHom ℂ) : ℤ → ℂ)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.castNative

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.nativeDouble_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.nativeDouble_tensor

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.nativeDouble_tensor (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  Obelisk.Substrate.CliffordSign.NativeJoin.castNative (Obelisk.Substrate.CliffordSign.NativeJoin.nativeDoubleInt g) =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2)
      (Matrix.map (Obelisk.Substrate.CliffordSign.NativeJoin.nativeRho g) (⇑(starRingEnd ℂ) : ℂ → ℂ))
      (Obelisk.Substrate.CliffordSign.NativeJoin.nativeRho g)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.nativeDouble_tensor

/--
info: def Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector : Obelisk.Substrate.CliffordSign.Mask 2 →
  Obelisk.Substrate.CliffordSign.NativeJoin.NativeIntMat :=
fun (s : Obelisk.Substrate.CliffordSign.Mask 2) =>
  (1 +
      Obelisk.Substrate.CliffordSign.signInt (s 0) •
        Obelisk.Substrate.CliffordSign.NativeJoin.nativeDoubleInt
          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 0)) *
    (1 +
      Obelisk.Substrate.CliffordSign.signInt (s 1) •
        Obelisk.Substrate.CliffordSign.NativeJoin.nativeDoubleInt
          (ObeliskV6.Analysis.Memory.NonInvertibleCharge.unitQ 1))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.native_sector_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.native_sector_certificate

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.native_sector_certificate :
  (∀ (s : Obelisk.Substrate.CliffordSign.Mask 2)
      (uv :
        Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex × Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex),
      (Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s *
            Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s)
          uv.1 uv.2 =
        4 * Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s uv.1 uv.2) ∧
    (∀ (s : Obelisk.Substrate.CliffordSign.Mask 2)
        (uv :
          Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex ×
            Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex),
        Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s uv.2 uv.1 =
          Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s uv.1 uv.2) ∧
      (∀ (s : Obelisk.Substrate.CliffordSign.Mask 2),
          Matrix.trace (Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s) = 4) ∧
        (∀ (s : Obelisk.Substrate.CliffordSign.Mask 2) (g : ObeliskV6.Bridges.QuaternionClass.Q)
            (uv :
              Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex ×
                Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex),
            (Obelisk.Substrate.CliffordSign.NativeJoin.nativeDoubleInt g *
                  Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s)
                uv.1 uv.2 =
              ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g *
                Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s uv.1 uv.2) ∧
          ∀
            (uv :
              Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex ×
                Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex),
            (∑ s : Obelisk.Substrate.CliffordSign.Mask 2, Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s)
                uv.1 uv.2 =
              4 * 1 uv.1 uv.2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.native_sector_certificate

/--
info: def Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection : Obelisk.Substrate.CliffordSign.Mask 2 →
  Obelisk.Substrate.CliffordCarrier.Mat Obelisk.Substrate.CliffordSign.NativeJoin.NativeIndex :=
fun (s : Obelisk.Substrate.CliffordSign.Mask 2) =>
  (1 / 4) •
    Obelisk.Substrate.CliffordSign.NativeJoin.castNative (Obelisk.Substrate.CliffordSign.NativeJoin.nativeFourSector s)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_hermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_hermitian

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_hermitian (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s) =
    Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_idempotent

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_idempotent (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s *
      Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s =
    Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_idempotent

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_trace

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_trace (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_trace

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_total

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_total :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask 2, Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection_total

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.native_fusion_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.native_fusion_eigen

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.native_fusion_eigen (s : Obelisk.Substrate.CliffordSign.Mask 2)
  (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2)
        (Matrix.map (Obelisk.Substrate.CliffordSign.NativeJoin.nativeRho g) (⇑(starRingEnd ℂ) : ℂ → ℂ))
        (Obelisk.Substrate.CliffordSign.NativeJoin.nativeRho g) *
      Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s =
    (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g) : ℂ) •
      Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.native_fusion_eigen

/--
info: def Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask : ObeliskV6.Bridges.QuaternionClass.Q →
  Obelisk.Substrate.CliffordSign.Mask 2 :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) => ![decide ((↑g : ℕ) % 2 = 1), decide ((↑g : ℕ) % 4 ≥ 2)]
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask_char' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask_char

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask_char (s : Obelisk.Substrate.CliffordSign.Mask 2)
  (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  (∏ i : Fin 2,
      if Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask g i = true then Obelisk.Substrate.CliffordSign.signInt (s i)
      else 1) =
    ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask_char

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.chi_cubeMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.chi_cubeMask

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.chi_cubeMask (s : Obelisk.Substrate.CliffordSign.Mask 2)
  (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  Obelisk.Substrate.CliffordSign.chi (Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask g) s =
    (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.chi_cubeMask

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.NativeJoin.cubeDouble : ObeliskV6.Bridges.QuaternionClass.Q →
  Obelisk.Substrate.CliffordCarrier.Mat
    (Obelisk.Substrate.CliffordCarrier.Cube.Index 2 × Obelisk.Substrate.CliffordCarrier.Cube.Index 2) :=
fun (g : ObeliskV6.Bridges.QuaternionClass.Q) =>
  Obelisk.Substrate.CliffordSign.word
    (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2)
      (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2))
    (Obelisk.Substrate.CliffordSign.NativeJoin.cubeMask g)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.NativeJoin.cubeDouble

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.cube_fusion_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.cube_fusion_eigen

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.cube_fusion_eigen (s : Obelisk.Substrate.CliffordSign.Mask 2)
  (g : ObeliskV6.Bridges.QuaternionClass.Q) :
  Obelisk.Substrate.CliffordSign.NativeJoin.cubeDouble g * Obelisk.Substrate.CliffordSign.P s =
    (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g) : ℝ) •
      Obelisk.Substrate.CliffordSign.P s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.cube_fusion_eigen

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.cube_sector_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.cube_sector_trace

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.cube_sector_trace (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.P s) = 4
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.cube_sector_trace

/--
info: 'Obelisk.Substrate.CliffordSign.NativeJoin.native_cube_fusion_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.NativeJoin.native_cube_fusion_join

/--
info: Obelisk.Substrate.CliffordSign.NativeJoin.native_cube_fusion_join (s : Obelisk.Substrate.CliffordSign.Mask 2) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s) =
      Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s ∧
    Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s *
          Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s =
        Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s ∧
      Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s) = 1 ∧
        Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.P s) = 4 ∧
          ∀ (g : ObeliskV6.Bridges.QuaternionClass.Q),
            Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2)
                    (Matrix.map (Obelisk.Substrate.CliffordSign.NativeJoin.nativeRho g) (⇑(starRingEnd ℂ) : ℂ → ℂ))
                    (Obelisk.Substrate.CliffordSign.NativeJoin.nativeRho g) *
                  Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s =
                (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g) : ℂ) •
                  Obelisk.Substrate.CliffordSign.NativeJoin.nativeProjection s ∧
              Obelisk.Substrate.CliffordSign.NativeJoin.cubeDouble g * Obelisk.Substrate.CliffordSign.P s =
                (↑(ObeliskV6.Analysis.Memory.NonInvertibleCharge.lin (Obelisk.Substrate.CliffordSign.ℓ s) g) : ℝ) •
                  Obelisk.Substrate.CliffordSign.P s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.NativeJoin.native_cube_fusion_join
