import ObeliskV6.Analysis.LadderBound

/-! # Guard entries for `ObeliskV6.Analysis.LadderBound`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.LadderBound — `ObeliskV6/Analysis/LadderBound.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.LadderBound.V : ℕ → Type :=
fun (n : ℕ) => Fin n → ZMod 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.V

/--
info: @[reducible] def ObeliskV6.Analysis.LadderBound.R : ℕ → Type :=
fun (n : ℕ) => MvPolynomial (Fin n) (ZMod 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.R

/--
info: def ObeliskV6.Analysis.LadderBound.form : {n : ℕ} →
  ObeliskV6.Analysis.LadderBound.V n → ObeliskV6.Analysis.LadderBound.R n :=
fun {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) => ∑ i : Fin n, v i • MvPolynomial.X i
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.form

/--
info: def ObeliskV6.Analysis.LadderBound.nonzero : (n : ℕ) → Finset (ObeliskV6.Analysis.LadderBound.V n) :=
fun (n : ℕ) => {x : ObeliskV6.Analysis.LadderBound.V n | x ≠ 0}
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.nonzero

/--
info: def ObeliskV6.Analysis.LadderBound.L : (n : ℕ) → ObeliskV6.Analysis.LadderBound.R n :=
fun (n : ℕ) => ∏ v ∈ ObeliskV6.Analysis.LadderBound.nonzero n, ObeliskV6.Analysis.LadderBound.form v
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.L

/--
info: def ObeliskV6.Analysis.LadderBound.Sq1 : (n : ℕ) →
  Derivation (ZMod 2) (ObeliskV6.Analysis.LadderBound.R n) (ObeliskV6.Analysis.LadderBound.R n) :=
fun (n : ℕ) => MvPolynomial.mkDerivation (ZMod 2) fun (i : Fin n) => MvPolynomial.X i ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.Sq1

/--
info: 'ObeliskV6.Analysis.LadderBound.coeff_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.coeff_form

/--
info: ObeliskV6.Analysis.LadderBound.coeff_form {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) (i : Fin n) :
  (((ObeliskV6.Analysis.LadderBound.form v).coeff : (Fin n →₀ ℕ) → ZMod 2) fun₀ | i => 1) = v i
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.coeff_form

/--
info: 'ObeliskV6.Analysis.LadderBound.form_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.form_ne_zero

/--
info: ObeliskV6.Analysis.LadderBound.form_ne_zero {n : ℕ} {v : ObeliskV6.Analysis.LadderBound.V n} (hv : v ≠ 0) :
  ObeliskV6.Analysis.LadderBound.form v ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.form_ne_zero

/--
info: 'ObeliskV6.Analysis.LadderBound.totalDegree_form_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.totalDegree_form_le

/--
info: ObeliskV6.Analysis.LadderBound.totalDegree_form_le {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) :
  MvPolynomial.totalDegree (ObeliskV6.Analysis.LadderBound.form v) ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.totalDegree_form_le

/--
info: 'ObeliskV6.Analysis.LadderBound.totalDegree_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.totalDegree_form

/--
info: ObeliskV6.Analysis.LadderBound.totalDegree_form {n : ℕ} {v : ObeliskV6.Analysis.LadderBound.V n} (hv : v ≠ 0) :
  MvPolynomial.totalDegree (ObeliskV6.Analysis.LadderBound.form v) = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.totalDegree_form

/--
info: 'ObeliskV6.Analysis.LadderBound.isUnit_of_totalDegree_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.isUnit_of_totalDegree_zero

/--
info: ObeliskV6.Analysis.LadderBound.isUnit_of_totalDegree_zero {n : ℕ} {a : ObeliskV6.Analysis.LadderBound.R n} (ha : a ≠ 0)
  (h : MvPolynomial.totalDegree a = 0) : IsUnit a
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.isUnit_of_totalDegree_zero

/--
info: 'ObeliskV6.Analysis.LadderBound.form_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.form_irreducible

/--
info: ObeliskV6.Analysis.LadderBound.form_irreducible {n : ℕ} {v : ObeliskV6.Analysis.LadderBound.V n} (hv : v ≠ 0) :
  Irreducible (ObeliskV6.Analysis.LadderBound.form v)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.form_irreducible

/--
info: 'ObeliskV6.Analysis.LadderBound.zmod2_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.zmod2_eq_one

/--
info: ObeliskV6.Analysis.LadderBound.zmod2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.zmod2_eq_one

/--
info: 'ObeliskV6.Analysis.LadderBound.form_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.form_not_dvd

/--
info: ObeliskV6.Analysis.LadderBound.form_not_dvd {n : ℕ} {v w : ObeliskV6.Analysis.LadderBound.V n} (hv : v ≠ 0) (hw : w ≠ 0)
  (hvw : v ≠ w) : ¬ObeliskV6.Analysis.LadderBound.form v ∣ ObeliskV6.Analysis.LadderBound.form w
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.form_not_dvd

/--
info: 'ObeliskV6.Analysis.LadderBound.form_isRelPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.form_isRelPrime

/--
info: ObeliskV6.Analysis.LadderBound.form_isRelPrime {n : ℕ} {v w : ObeliskV6.Analysis.LadderBound.V n} (hv : v ≠ 0)
  (hw : w ≠ 0) (hvw : v ≠ w) :
  IsRelPrime (ObeliskV6.Analysis.LadderBound.form v) (ObeliskV6.Analysis.LadderBound.form w)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.form_isRelPrime

/--
info: 'ObeliskV6.Analysis.LadderBound.L_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.L_dvd

/--
info: ObeliskV6.Analysis.LadderBound.L_dvd {n : ℕ} {P : ObeliskV6.Analysis.LadderBound.R n}
  (h : ∀ (v : ObeliskV6.Analysis.LadderBound.V n), v ≠ 0 → ObeliskV6.Analysis.LadderBound.form v ∣ P) :
  ObeliskV6.Analysis.LadderBound.L n ∣ P
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.L_dvd

/--
info: 'ObeliskV6.Analysis.LadderBound.card_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.card_nonzero

/--
info: ObeliskV6.Analysis.LadderBound.card_nonzero (n : ℕ) : (ObeliskV6.Analysis.LadderBound.nonzero n).card = 2 ^ n - 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.card_nonzero

/--
info: 'ObeliskV6.Analysis.LadderBound.L_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.L_ne_zero

/--
info: ObeliskV6.Analysis.LadderBound.L_ne_zero (n : ℕ) : ObeliskV6.Analysis.LadderBound.L n ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.L_ne_zero

/--
info: 'ObeliskV6.Analysis.LadderBound.totalDegree_prod_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.totalDegree_prod_forms

/--
info: ObeliskV6.Analysis.LadderBound.totalDegree_prod_forms {n : ℕ} (s : Finset (ObeliskV6.Analysis.LadderBound.V n))
  (hs : ∀ v ∈ s, v ≠ 0) : MvPolynomial.totalDegree (∏ v ∈ s, ObeliskV6.Analysis.LadderBound.form v) = s.card
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.totalDegree_prod_forms

/--
info: 'ObeliskV6.Analysis.LadderBound.totalDegree_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.totalDegree_L

/--
info: ObeliskV6.Analysis.LadderBound.totalDegree_L (n : ℕ) :
  MvPolynomial.totalDegree (ObeliskV6.Analysis.LadderBound.L n) = 2 ^ n - 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.totalDegree_L

/--
info: 'ObeliskV6.Analysis.LadderBound.degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.degree_bound

/--
info: ObeliskV6.Analysis.LadderBound.degree_bound {n : ℕ} {P : ObeliskV6.Analysis.LadderBound.R n} (hP : P ≠ 0)
  (h : ∀ (v : ObeliskV6.Analysis.LadderBound.V n), v ≠ 0 → ObeliskV6.Analysis.LadderBound.form v ∣ P) :
  2 ^ n - 1 ≤ MvPolynomial.totalDegree P
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.degree_bound

/--
info: 'ObeliskV6.Analysis.LadderBound.eq_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.eq_L

/--
info: ObeliskV6.Analysis.LadderBound.eq_L {n k : ℕ} {P : ObeliskV6.Analysis.LadderBound.R n} (hP : P ≠ 0) (hk : k = 2 ^ n - 1)
  (hhom : MvPolynomial.IsHomogeneous P k)
  (h : ∀ (v : ObeliskV6.Analysis.LadderBound.V n), v ≠ 0 → ObeliskV6.Analysis.LadderBound.form v ∣ P) :
  P = ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.eq_L

/--
info: 'ObeliskV6.Analysis.LadderBound.Sq1_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.Sq1_X

/--
info: ObeliskV6.Analysis.LadderBound.Sq1_X {n : ℕ} (i : Fin n) :
  (ObeliskV6.Analysis.LadderBound.Sq1 n : ObeliskV6.Analysis.LadderBound.R n → ObeliskV6.Analysis.LadderBound.R n)
      (MvPolynomial.X i) =
    MvPolynomial.X i ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.Sq1_X

/--
info: 'ObeliskV6.Analysis.LadderBound.form_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.form_sq

/--
info: ObeliskV6.Analysis.LadderBound.form_sq {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.form v * ObeliskV6.Analysis.LadderBound.form v =
    ∑ i : Fin n, v i • MvPolynomial.X i ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.form_sq

/--
info: 'ObeliskV6.Analysis.LadderBound.Sq1_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.Sq1_form

/--
info: ObeliskV6.Analysis.LadderBound.Sq1_form {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) :
  (ObeliskV6.Analysis.LadderBound.Sq1 n : ObeliskV6.Analysis.LadderBound.R n → ObeliskV6.Analysis.LadderBound.R n)
      (ObeliskV6.Analysis.LadderBound.form v) =
    ObeliskV6.Analysis.LadderBound.form v * ObeliskV6.Analysis.LadderBound.form v
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.Sq1_form

/--
info: 'ObeliskV6.Analysis.LadderBound.Sq1_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.Sq1_prod

/--
info: ObeliskV6.Analysis.LadderBound.Sq1_prod {n : ℕ} (s : Finset (ObeliskV6.Analysis.LadderBound.V n)) :
  (ObeliskV6.Analysis.LadderBound.Sq1 n : ObeliskV6.Analysis.LadderBound.R n → ObeliskV6.Analysis.LadderBound.R n)
      (∏ v ∈ s, ObeliskV6.Analysis.LadderBound.form v) =
    (∏ v ∈ s, ObeliskV6.Analysis.LadderBound.form v) * ∑ v ∈ s, ObeliskV6.Analysis.LadderBound.form v
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.Sq1_prod

/--
info: 'ObeliskV6.Analysis.LadderBound.sum_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.sum_coord

/--
info: ObeliskV6.Analysis.LadderBound.sum_coord {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
  ∑ v : ObeliskV6.Analysis.LadderBound.V n, v i = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.sum_coord

/--
info: 'ObeliskV6.Analysis.LadderBound.sum_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.sum_forms

/--
info: ObeliskV6.Analysis.LadderBound.sum_forms {n : ℕ} (hn : 2 ≤ n) :
  ∑ v ∈ ObeliskV6.Analysis.LadderBound.nonzero n, ObeliskV6.Analysis.LadderBound.form v = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.sum_forms

/--
info: 'ObeliskV6.Analysis.LadderBound.Sq1_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.Sq1_L

/--
info: ObeliskV6.Analysis.LadderBound.Sq1_L {n : ℕ} (hn : 2 ≤ n) :
  (ObeliskV6.Analysis.LadderBound.Sq1 n : ObeliskV6.Analysis.LadderBound.R n → ObeliskV6.Analysis.LadderBound.R n)
      (ObeliskV6.Analysis.LadderBound.L n) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.Sq1_L

/--
info: def ObeliskV6.Analysis.LadderBound.lin : {n : ℕ} →
  ObeliskV6.Analysis.LadderBound.V n → ObeliskV6.Analysis.LadderBound.V n → ZMod 2 :=
fun {n : ℕ} (v y : ObeliskV6.Analysis.LadderBound.V n) => ∑ i : Fin n, v i * y i
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.lin

/--
info: 'ObeliskV6.Analysis.LadderBound.lin_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.lin_add

/--
info: ObeliskV6.Analysis.LadderBound.lin_add {n : ℕ} (v y z : ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.lin v (y + z) =
    ObeliskV6.Analysis.LadderBound.lin v y + ObeliskV6.Analysis.LadderBound.lin v z
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.lin_add

/--
info: def ObeliskV6.Analysis.LadderBound.proj : {n : ℕ} →
  ObeliskV6.Analysis.LadderBound.V n →
    Fin n → ObeliskV6.Analysis.LadderBound.V n →+ ObeliskV6.Analysis.LadderBound.V n :=
fun {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) (p : Fin n) =>
  { toFun := fun (y : ObeliskV6.Analysis.LadderBound.V n) => y + ObeliskV6.Analysis.LadderBound.lin v y • Pi.single p 1,
    map_zero' := ⋯, map_add' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.proj

/--
info: 'ObeliskV6.Analysis.LadderBound.lin_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.lin_single

/--
info: ObeliskV6.Analysis.LadderBound.lin_single {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) (p : Fin n) :
  ObeliskV6.Analysis.LadderBound.lin v (Pi.single p 1) = v p
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.lin_single

/--
info: 'ObeliskV6.Analysis.LadderBound.lin_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.lin_proj

/--
info: ObeliskV6.Analysis.LadderBound.lin_proj {n : ℕ} {v : ObeliskV6.Analysis.LadderBound.V n} {p : Fin n} (hp : v p = 1)
  (y : ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.lin v
      ((ObeliskV6.Analysis.LadderBound.proj v p :
          ObeliskV6.Analysis.LadderBound.V n → ObeliskV6.Analysis.LadderBound.V n)
        y) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.lin_proj

/--
info: 'ObeliskV6.Analysis.LadderBound.proj_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.proj_not_surjective

/--
info: ObeliskV6.Analysis.LadderBound.proj_not_surjective {n : ℕ} {v : ObeliskV6.Analysis.LadderBound.V n} {p : Fin n}
  (hp : v p = 1) :
  ¬Function.Surjective
      (⇑(ObeliskV6.Analysis.LadderBound.proj v p) :
        ObeliskV6.Analysis.LadderBound.V n → ObeliskV6.Analysis.LadderBound.V n)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.proj_not_surjective

/--
info: def ObeliskV6.Analysis.LadderBound.pullPoly : {m n : ℕ} →
  (ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n) →
    ObeliskV6.Analysis.LadderBound.R n →ₐ[ZMod 2] ObeliskV6.Analysis.LadderBound.R m :=
fun {m n : ℕ} (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n) =>
  MvPolynomial.aeval fun (i : Fin n) =>
    ∑ j : Fin m,
      (φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) (Pi.single j 1) i • MvPolynomial.X j
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.pullPoly

/--
info: 'ObeliskV6.Analysis.LadderBound.pullPoly_proj_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.pullPoly_proj_X

/--
info: ObeliskV6.Analysis.LadderBound.pullPoly_proj_X {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) (p i : Fin n) :
  (ObeliskV6.Analysis.LadderBound.pullPoly (ObeliskV6.Analysis.LadderBound.proj v p) :
        ObeliskV6.Analysis.LadderBound.R n → ObeliskV6.Analysis.LadderBound.R n)
      (MvPolynomial.X i) =
    MvPolynomial.X i + Pi.single p 1 i • ObeliskV6.Analysis.LadderBound.form v
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.pullPoly_proj_X

/--
info: 'ObeliskV6.Analysis.LadderBound.form_dvd_of_pullPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.form_dvd_of_pullPoly

/--
info: ObeliskV6.Analysis.LadderBound.form_dvd_of_pullPoly {n : ℕ} {v : ObeliskV6.Analysis.LadderBound.V n} {p : Fin n}
  {P : ObeliskV6.Analysis.LadderBound.R n}
  (h :
    (ObeliskV6.Analysis.LadderBound.pullPoly (ObeliskV6.Analysis.LadderBound.proj v p) :
          ObeliskV6.Analysis.LadderBound.R n → ObeliskV6.Analysis.LadderBound.R n)
        P =
      0) :
  ObeliskV6.Analysis.LadderBound.form v ∣ P
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.form_dvd_of_pullPoly

/--
info: @[reducible] def ObeliskV6.Analysis.LadderBound.QCochain : ℕ → ℕ → Type :=
fun (n d : ℕ) => (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℚ
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.QCochain

/--
info: @[reducible] def ObeliskV6.Analysis.LadderBound.BCochain : ℕ → ℕ → Type :=
fun (n d : ℕ) => (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ZMod 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.BCochain

/--
info: def ObeliskV6.Analysis.LadderBound.dQ : {n d : ℕ} →
  ObeliskV6.Analysis.LadderBound.QCochain n d → ObeliskV6.Analysis.LadderBound.QCochain n (d + 1) :=
fun {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n d)
    (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) =>
  (f fun (i : Fin d) => g i.succ) +
    ∑ j : Fin (d + 1),
      (-1) ^ ((↑j : ℕ) + 1) * f (j.contractNth (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V n) => x1 + x2) g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.dQ

/--
info: def ObeliskV6.Analysis.LadderBound.dB : {n d : ℕ} →
  ObeliskV6.Analysis.LadderBound.BCochain n d → ObeliskV6.Analysis.LadderBound.BCochain n (d + 1) :=
fun {n d : ℕ} (c : ObeliskV6.Analysis.LadderBound.BCochain n d)
    (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) =>
  (c fun (i : Fin d) => g i.succ) +
    ∑ j : Fin (d + 1), c (j.contractNth (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V n) => x1 + x2) g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.dB

/--
info: def ObeliskV6.Analysis.LadderBound.CocycleQ : {n d : ℕ} → ObeliskV6.Analysis.LadderBound.QCochain n d → Prop :=
fun {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n d) =>
  ∀ (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n), ∃ (k : ℤ), ObeliskV6.Analysis.LadderBound.dQ f g = (↑k : ℚ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.CocycleQ

/--
info: def ObeliskV6.Analysis.LadderBound.CoboundaryQ : {n d : ℕ} → ObeliskV6.Analysis.LadderBound.QCochain n (d + 1) → Prop :=
fun {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)) =>
  ∃ (β : ObeliskV6.Analysis.LadderBound.QCochain n d) (k : (Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) → ℤ),
    ∀ (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n), f g = ObeliskV6.Analysis.LadderBound.dQ β g + (↑(k g) : ℚ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.CoboundaryQ

/--
info: def ObeliskV6.Analysis.LadderBound.CocycleB : {n d : ℕ} → ObeliskV6.Analysis.LadderBound.BCochain n d → Prop :=
fun {n d : ℕ} (c : ObeliskV6.Analysis.LadderBound.BCochain n d) =>
  ∀ (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n), ObeliskV6.Analysis.LadderBound.dB c g = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.CocycleB

/--
info: def ObeliskV6.Analysis.LadderBound.CoboundaryB : {n d : ℕ} → ObeliskV6.Analysis.LadderBound.BCochain n (d + 1) → Prop :=
fun {n d : ℕ} (c : ObeliskV6.Analysis.LadderBound.BCochain n (d + 1)) =>
  ∃ (b : ObeliskV6.Analysis.LadderBound.BCochain n d),
    ∀ (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n), c g = ObeliskV6.Analysis.LadderBound.dB b g
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.CoboundaryB

/--
info: def ObeliskV6.Analysis.LadderBound.bock : {n d : ℕ} →
  ObeliskV6.Analysis.LadderBound.QCochain n d → ObeliskV6.Analysis.LadderBound.BCochain n (d + 1) :=
fun {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n d)
    (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) =>
  (↑⌊ObeliskV6.Analysis.LadderBound.dQ f g⌋ : ZMod 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.bock

/--
info: def ObeliskV6.Analysis.LadderBound.pullQ : {m n d : ℕ} →
  (ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n) →
    ObeliskV6.Analysis.LadderBound.QCochain n d → ObeliskV6.Analysis.LadderBound.QCochain m d :=
fun {m n d : ℕ} (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
    (f : ObeliskV6.Analysis.LadderBound.QCochain n d) (g : Fin d → ObeliskV6.Analysis.LadderBound.V m) =>
  f ((⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) ∘ g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.pullQ

/--
info: def ObeliskV6.Analysis.LadderBound.pullB : {m n d : ℕ} →
  (ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n) →
    ObeliskV6.Analysis.LadderBound.BCochain n d → ObeliskV6.Analysis.LadderBound.BCochain m d :=
fun {m n d : ℕ} (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
    (c : ObeliskV6.Analysis.LadderBound.BCochain n d) (g : Fin d → ObeliskV6.Analysis.LadderBound.V m) =>
  c ((⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) ∘ g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.pullB

/--
info: def ObeliskV6.Analysis.LadderBound.VanishesOnProper : {n d : ℕ} →
  ObeliskV6.Analysis.LadderBound.QCochain n (d + 1) → Prop :=
fun {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)) =>
  ∀ (m : ℕ) (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n),
    ¬Function.Surjective (⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) →
      ObeliskV6.Analysis.LadderBound.CoboundaryQ (ObeliskV6.Analysis.LadderBound.pullQ φ f)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.VanishesOnProper

/--
info: 'ObeliskV6.Analysis.LadderBound.contractNth_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.contractNth_comp

/--
info: ObeliskV6.Analysis.LadderBound.contractNth_comp {m n d : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n) (j : Fin (d + 1))
  (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V m) :
  j.contractNth (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V n) => x1 + x2)
      ((⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) ∘ g) =
    (⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) ∘
      j.contractNth (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V m) => x1 + x2) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.contractNth_comp

/--
info: 'ObeliskV6.Analysis.LadderBound.dQ_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.dQ_pull

/--
info: ObeliskV6.Analysis.LadderBound.dQ_pull {m n d : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
  (f : ObeliskV6.Analysis.LadderBound.QCochain n d) (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderBound.dQ (ObeliskV6.Analysis.LadderBound.pullQ φ f) g =
    ObeliskV6.Analysis.LadderBound.dQ f
      ((⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) ∘ g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.dQ_pull

/--
info: 'ObeliskV6.Analysis.LadderBound.cocycleQ_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.cocycleQ_pull

/--
info: ObeliskV6.Analysis.LadderBound.cocycleQ_pull {m n d : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
  {f : ObeliskV6.Analysis.LadderBound.QCochain n d} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) :
  ObeliskV6.Analysis.LadderBound.CocycleQ (ObeliskV6.Analysis.LadderBound.pullQ φ f)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.cocycleQ_pull

/--
info: 'ObeliskV6.Analysis.LadderBound.bock_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.bock_pull

/--
info: ObeliskV6.Analysis.LadderBound.bock_pull {m n d : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
  (f : ObeliskV6.Analysis.LadderBound.QCochain n d) :
  ObeliskV6.Analysis.LadderBound.bock (ObeliskV6.Analysis.LadderBound.pullQ φ f) =
    ObeliskV6.Analysis.LadderBound.pullB φ (ObeliskV6.Analysis.LadderBound.bock f)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.bock_pull

/--
info: 'ObeliskV6.Analysis.LadderBound.dQ_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.dQ_sub

/--
info: ObeliskV6.Analysis.LadderBound.dQ_sub {n d : ℕ} (f f' : ObeliskV6.Analysis.LadderBound.QCochain n d)
  (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.dQ (f - f') g =
    ObeliskV6.Analysis.LadderBound.dQ f g - ObeliskV6.Analysis.LadderBound.dQ f' g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.dQ_sub

/--
info: 'ObeliskV6.Analysis.LadderBound.cocycleQ_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.cocycleQ_sub

/--
info: ObeliskV6.Analysis.LadderBound.cocycleQ_sub {n d : ℕ} {f f' : ObeliskV6.Analysis.LadderBound.QCochain n d}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) (hf' : ObeliskV6.Analysis.LadderBound.CocycleQ f') :
  ObeliskV6.Analysis.LadderBound.CocycleQ (f - f')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.cocycleQ_sub

/--
info: 'ObeliskV6.Analysis.LadderBound.bock_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.bock_sub

/--
info: ObeliskV6.Analysis.LadderBound.bock_sub {n d : ℕ} {f f' : ObeliskV6.Analysis.LadderBound.QCochain n d}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) (hf' : ObeliskV6.Analysis.LadderBound.CocycleQ f') :
  ObeliskV6.Analysis.LadderBound.bock (f - f') =
    ObeliskV6.Analysis.LadderBound.bock f + ObeliskV6.Analysis.LadderBound.bock f'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.bock_sub

/--
info: 'ObeliskV6.Analysis.LadderBound.dQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.dQ_eq

/--
info: ObeliskV6.Analysis.LadderBound.dQ_eq {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n d)
  (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.dQ f g =
    (ModuleCat.Hom.hom
          (inhomogeneousCochains.d (Rep.trivial ℚ (Multiplicative (ObeliskV6.Analysis.LadderBound.V n)) ℚ) d) :
        (↑↧((Fin d → Multiplicative (ObeliskV6.Analysis.LadderBound.V n)) →
                  (↑(Rep.trivial ℚ (Multiplicative (ObeliskV6.Analysis.LadderBound.V n)) ℚ) : Type)) :
            Type) →
          (↑↧((Fin (d + 1) → Multiplicative (ObeliskV6.Analysis.LadderBound.V n)) →
                  (↑(Rep.trivial ℚ (Multiplicative (ObeliskV6.Analysis.LadderBound.V n)) ℚ) : Type)) :
            Type))
      (fun (h : Fin d → Multiplicative (ObeliskV6.Analysis.LadderBound.V n)) =>
        f fun (i : Fin d) =>
          (Multiplicative.toAdd :
              Multiplicative (ObeliskV6.Analysis.LadderBound.V n) → ObeliskV6.Analysis.LadderBound.V n)
            (h i))
      fun (i : Fin (d + 1)) =>
      (Multiplicative.ofAdd : ObeliskV6.Analysis.LadderBound.V n → Multiplicative (ObeliskV6.Analysis.LadderBound.V n))
        (g i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.dQ_eq

/--
info: 'ObeliskV6.Analysis.LadderBound.dQ_dQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.dQ_dQ

/--
info: ObeliskV6.Analysis.LadderBound.dQ_dQ {n d : ℕ} (f : ObeliskV6.Analysis.LadderBound.QCochain n d)
  (g : Fin (d + 2) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.dQ (ObeliskV6.Analysis.LadderBound.dQ f) g = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.dQ_dQ

/--
info: def ObeliskV6.Analysis.LadderBound.dZ : {n d : ℕ} →
  ((Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ) → (Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) → ℤ :=
fun {n d : ℕ} (K : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ)
    (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) =>
  (K fun (i : Fin d) => g i.succ) +
    ∑ j : Fin (d + 1),
      (-1) ^ ((↑j : ℕ) + 1) * K (j.contractNth (fun (x1 x2 : ObeliskV6.Analysis.LadderBound.V n) => x1 + x2) g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.dZ

/--
info: 'ObeliskV6.Analysis.LadderBound.dQ_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.dQ_cast

/--
info: ObeliskV6.Analysis.LadderBound.dQ_cast {n d : ℕ} (K : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ)
  (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.dQ (fun (x : Fin d → ObeliskV6.Analysis.LadderBound.V n) => (↑(K x) : ℚ)) g =
    (↑(ObeliskV6.Analysis.LadderBound.dZ K g) : ℚ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.dQ_cast

/--
info: 'ObeliskV6.Analysis.LadderBound.dB_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.dB_cast

/--
info: ObeliskV6.Analysis.LadderBound.dB_cast {n d : ℕ} (K : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ)
  (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.dB (fun (x : Fin d → ObeliskV6.Analysis.LadderBound.V n) => (↑(K x) : ZMod 2)) g =
    (↑(ObeliskV6.Analysis.LadderBound.dZ K g) : ZMod 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.dB_cast

/--
info: 'ObeliskV6.Analysis.LadderBound.dQ_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.dQ_add

/--
info: ObeliskV6.Analysis.LadderBound.dQ_add {n d : ℕ} (f f' : ObeliskV6.Analysis.LadderBound.QCochain n d)
  (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) :
  ObeliskV6.Analysis.LadderBound.dQ (f + f') g =
    ObeliskV6.Analysis.LadderBound.dQ f g + ObeliskV6.Analysis.LadderBound.dQ f' g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.dQ_add

/--
info: 'ObeliskV6.Analysis.LadderBound.floor_dQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.floor_dQ

/--
info: ObeliskV6.Analysis.LadderBound.floor_dQ {n d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain n d}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) :
  (fun (x : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V n) => (↑⌊ObeliskV6.Analysis.LadderBound.dQ f x⌋ : ℚ)) =
    ObeliskV6.Analysis.LadderBound.dQ f
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.floor_dQ

/--
info: 'ObeliskV6.Analysis.LadderBound.bock_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.bock_cocycle

/--
info: ObeliskV6.Analysis.LadderBound.bock_cocycle {n d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain n d}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) :
  ObeliskV6.Analysis.LadderBound.CocycleB (ObeliskV6.Analysis.LadderBound.bock f)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.bock_cocycle

/--
info: 'ObeliskV6.Analysis.LadderBound.bock_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.bock_coboundary

/--
info: ObeliskV6.Analysis.LadderBound.bock_coboundary {n d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)}
  (hf : ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.bock_coboundary

/--
info: @[reducible] def ObeliskV6.Analysis.LadderBound.Reading : Type :=
(m k : ℕ) → ObeliskV6.Analysis.LadderBound.BCochain m k → ObeliskV6.Analysis.LadderBound.R m
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.Reading

/--
info: def ObeliskV6.Analysis.LadderBound.QuillenPolynomial : ObeliskV6.Analysis.LadderBound.Reading → Prop :=
fun (Θ : ObeliskV6.Analysis.LadderBound.Reading) =>
  (∀ (m k : ℕ) (c : ObeliskV6.Analysis.LadderBound.BCochain m k),
      ObeliskV6.Analysis.LadderBound.CocycleB c → MvPolynomial.IsHomogeneous (Θ m k c) k) ∧
    (∀ (m k : ℕ) (c c' : ObeliskV6.Analysis.LadderBound.BCochain m k),
        ObeliskV6.Analysis.LadderBound.CocycleB c →
          ObeliskV6.Analysis.LadderBound.CocycleB c' → Θ m k (c + c') = Θ m k c + Θ m k c') ∧
      (∀ (m k : ℕ) (c : ObeliskV6.Analysis.LadderBound.BCochain m (k + 1)),
          ObeliskV6.Analysis.LadderBound.CocycleB c →
            (Θ m (k + 1) c = 0 ↔ ObeliskV6.Analysis.LadderBound.CoboundaryB c)) ∧
        ∀ (m m' k : ℕ) (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
          (c : ObeliskV6.Analysis.LadderBound.BCochain m k),
          ObeliskV6.Analysis.LadderBound.CocycleB c →
            Θ m' k (ObeliskV6.Analysis.LadderBound.pullB φ c) =
              (ObeliskV6.Analysis.LadderBound.pullPoly φ :
                  ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderBound.R m')
                (Θ m k c)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.QuillenPolynomial

/--
info: def ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo : Prop :=
∀ (m d : ℕ) (f : ObeliskV6.Analysis.LadderBound.QCochain m (d + 1)),
  ObeliskV6.Analysis.LadderBound.CocycleQ f →
    ObeliskV6.Analysis.LadderBound.CoboundaryB (ObeliskV6.Analysis.LadderBound.bock f) →
      ObeliskV6.Analysis.LadderBound.CoboundaryQ f
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo

/--
info: 'ObeliskV6.Analysis.LadderBound.reading_essential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.reading_essential

/--
info: ObeliskV6.Analysis.LadderBound.reading_essential {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) (hB : ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo)
  {n d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) ≠ 0 ∧
    MvPolynomial.IsHomogeneous (Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f)) (d + 2) ∧
      ∀ (v : ObeliskV6.Analysis.LadderBound.V n),
        v ≠ 0 → ObeliskV6.Analysis.LadderBound.form v ∣ Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.reading_essential

/--
info: 'ObeliskV6.Analysis.LadderBound.ladder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.ladder_bound

/--
info: ObeliskV6.Analysis.LadderBound.ladder_bound {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) (hB : ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo)
  {n d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  2 ^ n - 2 ≤ d + 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.ladder_bound

/--
info: 'ObeliskV6.Analysis.LadderBound.ladder_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.ladder_reading

/--
info: ObeliskV6.Analysis.LadderBound.ladder_reading {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) (hB : ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo)
  {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f)
  (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) = ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.ladder_reading

/--
info: 'ObeliskV6.Analysis.LadderBound.ladder_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.ladder_unique

/--
info: ObeliskV6.Analysis.LadderBound.ladder_unique {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) (hB : ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo)
  {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f f' : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f)
  (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) (hf' : ObeliskV6.Analysis.LadderBound.CocycleQ f')
  (hvan' : ObeliskV6.Analysis.LadderBound.VanishesOnProper f') (hnz' : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f') :
  ObeliskV6.Analysis.LadderBound.CoboundaryQ (f - f')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.ladder_unique

/--
info: 'ObeliskV6.Analysis.LadderBound.form_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.form_isHomogeneous

/--
info: ObeliskV6.Analysis.LadderBound.form_isHomogeneous {n : ℕ} (v : ObeliskV6.Analysis.LadderBound.V n) :
  MvPolynomial.IsHomogeneous (ObeliskV6.Analysis.LadderBound.form v) 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.form_isHomogeneous

/--
info: 'ObeliskV6.Analysis.LadderBound.L_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.L_isHomogeneous

/--
info: ObeliskV6.Analysis.LadderBound.L_isHomogeneous (n : ℕ) :
  MvPolynomial.IsHomogeneous (ObeliskV6.Analysis.LadderBound.L n) (2 ^ n - 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.L_isHomogeneous

/--
info: 'ObeliskV6.Analysis.LadderBound.pullPoly_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.pullPoly_form

/--
info: ObeliskV6.Analysis.LadderBound.pullPoly_form {m n : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
  (v : ObeliskV6.Analysis.LadderBound.V n) :
  (ObeliskV6.Analysis.LadderBound.pullPoly φ : ObeliskV6.Analysis.LadderBound.R n → ObeliskV6.Analysis.LadderBound.R m)
      (ObeliskV6.Analysis.LadderBound.form v) =
    ∑ j : Fin m,
      ObeliskV6.Analysis.LadderBound.lin v
          ((φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) (Pi.single j 1)) •
        MvPolynomial.X j
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.pullPoly_form

/--
info: 'ObeliskV6.Analysis.LadderBound.exists_annihilator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.exists_annihilator

/--
info: ObeliskV6.Analysis.LadderBound.exists_annihilator {m n : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
  (h : ¬Function.Surjective (⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n)) :
  ∃ (v : ObeliskV6.Analysis.LadderBound.V n),
    v ≠ 0 ∧
      ∀ (y : ObeliskV6.Analysis.LadderBound.V m),
        ObeliskV6.Analysis.LadderBound.lin v
            ((φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) y) =
          0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.exists_annihilator

/--
info: 'ObeliskV6.Analysis.LadderBound.pullPoly_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.pullPoly_L

/--
info: ObeliskV6.Analysis.LadderBound.pullPoly_L {m n : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
  (h : ¬Function.Surjective (⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n)) :
  (ObeliskV6.Analysis.LadderBound.pullPoly φ : ObeliskV6.Analysis.LadderBound.R n → ObeliskV6.Analysis.LadderBound.R m)
      (ObeliskV6.Analysis.LadderBound.L n) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.pullPoly_L

/--
info: def ObeliskV6.Analysis.LadderBound.SqOneImage : ObeliskV6.Analysis.LadderBound.Reading → Prop :=
fun (Θ : ObeliskV6.Analysis.LadderBound.Reading) =>
  ∀ (m d : ℕ) (P : ObeliskV6.Analysis.LadderBound.R m),
    MvPolynomial.IsHomogeneous P (d + 2) →
      (ObeliskV6.Analysis.LadderBound.Sq1 m : ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderBound.R m)
            P =
          0 →
        ∃ (f : ObeliskV6.Analysis.LadderBound.QCochain m (d + 1)),
          ObeliskV6.Analysis.LadderBound.CocycleQ f ∧ Θ m (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) = P
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.SqOneImage

/--
info: 'ObeliskV6.Analysis.LadderBound.ladder_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.ladder_exists

/--
info: ObeliskV6.Analysis.LadderBound.ladder_exists {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) (hB : ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo)
  (hS : ObeliskV6.Analysis.LadderBound.SqOneImage Θ) {n d : ℕ} (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
  ∃ (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)),
    ObeliskV6.Analysis.LadderBound.CocycleQ f ∧
      ObeliskV6.Analysis.LadderBound.VanishesOnProper f ∧
        ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f ∧
          Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) = ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.ladder_exists

/--
info: def ObeliskV6.Analysis.LadderBound.y3 : ObeliskV6.Analysis.LadderBound.R 3 :=
MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 3 +
          MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 3 +
      MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.X 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 +
  MvPolynomial.X 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderBound.y3

/--
info: 'ObeliskV6.Analysis.LadderBound.nonzero_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.nonzero_three

/--
info: ObeliskV6.Analysis.LadderBound.nonzero_three :
  ObeliskV6.Analysis.LadderBound.nonzero 3 =
    {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]}
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.nonzero_three

/--
info: 'ObeliskV6.Analysis.LadderBound.L_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.L_three

/--
info: ObeliskV6.Analysis.LadderBound.L_three :
  ObeliskV6.Analysis.LadderBound.L 3 =
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * (MvPolynomial.X 0 + MvPolynomial.X 1) *
          (MvPolynomial.X 0 + MvPolynomial.X 2) *
        (MvPolynomial.X 1 + MvPolynomial.X 2) *
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.L_three

/--
info: 'ObeliskV6.Analysis.LadderBound.Sq1_y3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.Sq1_y3

/--
info: ObeliskV6.Analysis.LadderBound.Sq1_y3 :
  (ObeliskV6.Analysis.LadderBound.Sq1 3 : ObeliskV6.Analysis.LadderBound.R 3 → ObeliskV6.Analysis.LadderBound.R 3)
      ObeliskV6.Analysis.LadderBound.y3 =
    ObeliskV6.Analysis.LadderBound.L 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.Sq1_y3

/--
info: 'ObeliskV6.Analysis.LadderBound.ladder_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderBound.ladder_three

/--
info: ObeliskV6.Analysis.LadderBound.ladder_three {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) (hB : ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo)
  {d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain 3 (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  6 ≤ d + 1 ∧
    (d + 1 = 6 →
      Θ 3 (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) =
        (ObeliskV6.Analysis.LadderBound.Sq1 3 : ObeliskV6.Analysis.LadderBound.R 3 → ObeliskV6.Analysis.LadderBound.R 3)
          ObeliskV6.Analysis.LadderBound.y3)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderBound.ladder_three
