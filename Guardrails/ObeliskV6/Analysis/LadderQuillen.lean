import ObeliskV6.Analysis.LadderQuillen

/-! # Guard entries for `ObeliskV6.Analysis.LadderQuillen`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.LadderQuillen — `ObeliskV6/Analysis/LadderQuillen.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.LadderQuillen.K : ℕ → Type :=
fun (m : ℕ) => (ℕ → ObeliskV6.Analysis.LadderBound.V m) → ZMod 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.K

/--
info: 'ObeliskV6.Analysis.LadderQuillen.two_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.two_zmod

/--
info: ObeliskV6.Analysis.LadderQuillen.two_zmod : 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.two_zmod

/--
info: 'ObeliskV6.Analysis.LadderQuillen.neg_one_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.neg_one_zmod

/--
info: ObeliskV6.Analysis.LadderQuillen.neg_one_zmod : -1 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.neg_one_zmod

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hd_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hd_two

/--
info: ObeliskV6.Analysis.LadderQuillen.hd_two {m : ℕ} (k : ℕ) (F : ObeliskV6.Analysis.LadderQuillen.K m)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderExponentTwo.hd k F g =
    ∑ i ∈ Finset.range (k + 2), F (ObeliskV6.Analysis.LadderExponentTwo.face i g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hd_two

/--
info: def ObeliskV6.Analysis.LadderQuillen.shift : {m : ℕ} →
  ℕ → (ℕ → ObeliskV6.Analysis.LadderBound.V m) → ℕ → ObeliskV6.Analysis.LadderBound.V m :=
fun {m : ℕ} (j : ℕ) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) (k : ℕ) => g (k + j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.shift

/--
info: def ObeliskV6.Analysis.LadderQuillen.cup1 : {m : ℕ} →
  (ObeliskV6.Analysis.LadderBound.V m → ZMod 2) →
    ObeliskV6.Analysis.LadderQuillen.K m → ObeliskV6.Analysis.LadderQuillen.K m :=
fun {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) (F : ObeliskV6.Analysis.LadderQuillen.K m)
    (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) =>
  f (g 1 - g 0) * F (ObeliskV6.Analysis.LadderQuillen.shift 1 g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.cup1

/--
info: 'ObeliskV6.Analysis.LadderQuillen.face_zero_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.face_zero_eq

/--
info: ObeliskV6.Analysis.LadderQuillen.face_zero_eq {m : ℕ} (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderExponentTwo.face 0 g = ObeliskV6.Analysis.LadderQuillen.shift 1 g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.face_zero_eq

/--
info: 'ObeliskV6.Analysis.LadderQuillen.shift_face_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.shift_face_succ

/--
info: ObeliskV6.Analysis.LadderQuillen.shift_face_succ {m : ℕ} (i : ℕ) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderQuillen.shift 1 (ObeliskV6.Analysis.LadderExponentTwo.face (i + 1) g) =
    ObeliskV6.Analysis.LadderExponentTwo.face i (ObeliskV6.Analysis.LadderQuillen.shift 1 g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.shift_face_succ

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cup1_face_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cup1_face_succ_succ

/--
info: ObeliskV6.Analysis.LadderQuillen.cup1_face_succ_succ {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
  (F : ObeliskV6.Analysis.LadderQuillen.K m) (i : ℕ) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderQuillen.cup1 f F (ObeliskV6.Analysis.LadderExponentTwo.face (i + 1 + 1) g) =
    f (g 1 - g 0) * F (ObeliskV6.Analysis.LadderExponentTwo.face (i + 1) (ObeliskV6.Analysis.LadderQuillen.shift 1 g))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cup1_face_succ_succ

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cup1_face_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cup1_face_one

/--
info: ObeliskV6.Analysis.LadderQuillen.cup1_face_one {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
  (F : ObeliskV6.Analysis.LadderQuillen.K m) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderQuillen.cup1 f F (ObeliskV6.Analysis.LadderExponentTwo.face 1 g) =
    f (g 2 - g 0) * F (ObeliskV6.Analysis.LadderQuillen.shift 2 g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cup1_face_one

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cup1_face_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cup1_face_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.cup1_face_zero {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
  (F : ObeliskV6.Analysis.LadderQuillen.K m) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderQuillen.cup1 f F (ObeliskV6.Analysis.LadderExponentTwo.face 0 g) =
    f (g 2 - g 1) * F (ObeliskV6.Analysis.LadderQuillen.shift 2 g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cup1_face_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hd_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hd_cup1

/--
info: ObeliskV6.Analysis.LadderQuillen.hd_cup1 {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
  (F : ObeliskV6.Analysis.LadderQuillen.K m) (k : ℕ) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderExponentTwo.hd (k + 1) (ObeliskV6.Analysis.LadderQuillen.cup1 f F) g =
    (f (g 1 - g 0) + f (g 2 - g 0) + f (g 2 - g 1)) * F (ObeliskV6.Analysis.LadderQuillen.shift 2 g) +
      f (g 1 - g 0) * ObeliskV6.Analysis.LadderExponentTwo.hd k F (ObeliskV6.Analysis.LadderQuillen.shift 1 g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hd_cup1

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hd_cup1_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hd_cup1_hom

/--
info: ObeliskV6.Analysis.LadderQuillen.hd_cup1_hom {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2)
  (F : ObeliskV6.Analysis.LadderQuillen.K m) (k : ℕ) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderExponentTwo.hd (k + 1)
      (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) F) g =
    (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) (g 1 - g 0) *
      ObeliskV6.Analysis.LadderExponentTwo.hd k F (ObeliskV6.Analysis.LadderQuillen.shift 1 g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hd_cup1_hom

/--
info: def ObeliskV6.Analysis.LadderQuillen.Cocycle : {m : ℕ} → ℕ → ObeliskV6.Analysis.LadderQuillen.K m → Prop :=
fun {m : ℕ} (k : ℕ) (F : ObeliskV6.Analysis.LadderQuillen.K m) =>
  ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V m), ObeliskV6.Analysis.LadderExponentTwo.hd k F g = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.Cocycle

/--
info: 'ObeliskV6.Analysis.LadderQuillen.local_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.local_cup1

/--
info: ObeliskV6.Analysis.LadderQuillen.local_cup1 {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) {k : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (hF : ObeliskV6.Analysis.LadderExponentTwo.Local k F) :
  ObeliskV6.Analysis.LadderExponentTwo.Local (k + 1) (ObeliskV6.Analysis.LadderQuillen.cup1 f F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.local_cup1

/--
info: 'ObeliskV6.Analysis.LadderQuillen.invariant_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.invariant_cup1

/--
info: ObeliskV6.Analysis.LadderQuillen.invariant_cup1 {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (hF : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant (ObeliskV6.Analysis.LadderQuillen.cup1 f F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.invariant_cup1

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycle_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycle_cup1

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycle_cup1 {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2) {k : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (hF : ObeliskV6.Analysis.LadderQuillen.Cocycle k F) :
  ObeliskV6.Analysis.LadderQuillen.Cocycle (k + 1)
    (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycle_cup1

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hd_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hd_add

/--
info: ObeliskV6.Analysis.LadderQuillen.hd_add {m : ℕ} (k : ℕ) (F F' : ObeliskV6.Analysis.LadderQuillen.K m)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderExponentTwo.hd k (F + F') g =
    ObeliskV6.Analysis.LadderExponentTwo.hd k F g + ObeliskV6.Analysis.LadderExponentTwo.hd k F' g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hd_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cup1_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cup1_add

/--
info: ObeliskV6.Analysis.LadderQuillen.cup1_add {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
  (F F' : ObeliskV6.Analysis.LadderQuillen.K m) :
  ObeliskV6.Analysis.LadderQuillen.cup1 f (F + F') =
    ObeliskV6.Analysis.LadderQuillen.cup1 f F + ObeliskV6.Analysis.LadderQuillen.cup1 f F'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cup1_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cup1_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cup1_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.cup1_zero {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) :
  ObeliskV6.Analysis.LadderQuillen.cup1 f 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cup1_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.swap

/--
info: ObeliskV6.Analysis.LadderQuillen.swap {m : ℕ} (a b : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2) {k : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (hF : ObeliskV6.Analysis.LadderQuillen.Cocycle k F)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderQuillen.cup1 (⇑a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
        (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑b : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) F) g +
      ObeliskV6.Analysis.LadderQuillen.cup1 (⇑b : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
        (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) F) g =
    ObeliskV6.Analysis.LadderExponentTwo.hd (k + 1)
      (ObeliskV6.Analysis.LadderQuillen.cup1
        (fun (v : ObeliskV6.Analysis.LadderBound.V m) =>
          (a : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) v * (b : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) v)
        F)
      g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.swap

/--
info: def ObeliskV6.Analysis.LadderQuillen.Exact : {m : ℕ} → ℕ → ObeliskV6.Analysis.LadderQuillen.K m → Prop :=
fun {m : ℕ} (x : ℕ) (x_1 : ObeliskV6.Analysis.LadderQuillen.K m) =>
  match x, x_1 with
  | 0, F => ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V m), F g = 0
  | k.succ, F =>
    ∃ (E : ObeliskV6.Analysis.LadderQuillen.K m),
      ObeliskV6.Analysis.LadderExponentTwo.Local k E ∧
        ObeliskV6.Analysis.LadderExponentTwo.Invariant E ∧
          ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V m), F g = ObeliskV6.Analysis.LadderExponentTwo.hd k E g
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.Exact

/--
info: 'ObeliskV6.Analysis.LadderQuillen.local_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.local_add

/--
info: ObeliskV6.Analysis.LadderQuillen.local_add {m k : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderExponentTwo.Local k F) (h' : ObeliskV6.Analysis.LadderExponentTwo.Local k F') :
  ObeliskV6.Analysis.LadderExponentTwo.Local k (F + F')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.local_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.invariant_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.invariant_add

/--
info: ObeliskV6.Analysis.LadderQuillen.invariant_add {m : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) (h' : ObeliskV6.Analysis.LadderExponentTwo.Invariant F') :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant (F + F')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.invariant_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_add

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_add {m k : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderQuillen.Exact k F) (h' : ObeliskV6.Analysis.LadderQuillen.Exact k F') :
  ObeliskV6.Analysis.LadderQuillen.Exact k (F + F')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_zero {m : ℕ} (k : ℕ) : ObeliskV6.Analysis.LadderQuillen.Exact k 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_congr

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_congr {m k : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderQuillen.Exact k F) (e : ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V m), F g = F' g) :
  ObeliskV6.Analysis.LadderQuillen.Exact k F'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_congr

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_cup1

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_cup1 {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2) {k : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (h : ObeliskV6.Analysis.LadderQuillen.Exact k F) :
  ObeliskV6.Analysis.LadderQuillen.Exact (k + 1)
    (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_cup1

/--
info: 'ObeliskV6.Analysis.LadderQuillen.add_self_K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.add_self_K

/--
info: ObeliskV6.Analysis.LadderQuillen.add_self_K {m : ℕ} (F : ObeliskV6.Analysis.LadderQuillen.K m) : F + F = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.add_self_K

/--
info: def ObeliskV6.Analysis.LadderQuillen.pullH : {m m' : ℕ} →
  (ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) →
    ObeliskV6.Analysis.LadderQuillen.K m → ObeliskV6.Analysis.LadderQuillen.K m' :=
fun {m m' : ℕ} (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
    (F : ObeliskV6.Analysis.LadderQuillen.K m) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m') =>
  F fun (k : ℕ) => (φ : ObeliskV6.Analysis.LadderBound.V m' → ObeliskV6.Analysis.LadderBound.V m) (g k)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.pullH

/--
info: 'ObeliskV6.Analysis.LadderQuillen.face_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.face_comp

/--
info: ObeliskV6.Analysis.LadderQuillen.face_comp {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) (i : ℕ)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m') :
  (ObeliskV6.Analysis.LadderExponentTwo.face i fun (k : ℕ) =>
      (φ : ObeliskV6.Analysis.LadderBound.V m' → ObeliskV6.Analysis.LadderBound.V m) (g k)) =
    fun (k : ℕ) =>
    (φ : ObeliskV6.Analysis.LadderBound.V m' → ObeliskV6.Analysis.LadderBound.V m)
      (ObeliskV6.Analysis.LadderExponentTwo.face i g k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.face_comp

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hd_pullH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hd_pullH

/--
info: ObeliskV6.Analysis.LadderQuillen.hd_pullH {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) (k : ℕ)
  (F : ObeliskV6.Analysis.LadderQuillen.K m) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m') :
  ObeliskV6.Analysis.LadderExponentTwo.hd k (ObeliskV6.Analysis.LadderQuillen.pullH φ F) g =
    ObeliskV6.Analysis.LadderExponentTwo.hd k F fun (j : ℕ) =>
      (φ : ObeliskV6.Analysis.LadderBound.V m' → ObeliskV6.Analysis.LadderBound.V m) (g j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hd_pullH

/--
info: 'ObeliskV6.Analysis.LadderQuillen.local_pullH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.local_pullH

/--
info: ObeliskV6.Analysis.LadderQuillen.local_pullH {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) {k : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (h : ObeliskV6.Analysis.LadderExponentTwo.Local k F) :
  ObeliskV6.Analysis.LadderExponentTwo.Local k (ObeliskV6.Analysis.LadderQuillen.pullH φ F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.local_pullH

/--
info: 'ObeliskV6.Analysis.LadderQuillen.invariant_pullH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.invariant_pullH

/--
info: ObeliskV6.Analysis.LadderQuillen.invariant_pullH {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (h : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant (ObeliskV6.Analysis.LadderQuillen.pullH φ F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.invariant_pullH

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycle_pullH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycle_pullH

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycle_pullH {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) {k : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (h : ObeliskV6.Analysis.LadderQuillen.Cocycle k F) :
  ObeliskV6.Analysis.LadderQuillen.Cocycle k (ObeliskV6.Analysis.LadderQuillen.pullH φ F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycle_pullH

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_pullH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_pullH

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_pullH {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) {k : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K m} (h : ObeliskV6.Analysis.LadderQuillen.Exact k F) :
  ObeliskV6.Analysis.LadderQuillen.Exact k (ObeliskV6.Analysis.LadderQuillen.pullH φ F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_pullH

/--
info: 'ObeliskV6.Analysis.LadderQuillen.pullH_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.pullH_cup1

/--
info: ObeliskV6.Analysis.LadderQuillen.pullH_cup1 {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
  (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) (F : ObeliskV6.Analysis.LadderQuillen.K m) :
  ObeliskV6.Analysis.LadderQuillen.pullH φ (ObeliskV6.Analysis.LadderQuillen.cup1 f F) =
    ObeliskV6.Analysis.LadderQuillen.cup1
      (fun (v : ObeliskV6.Analysis.LadderBound.V m') =>
        f ((φ : ObeliskV6.Analysis.LadderBound.V m' → ObeliskV6.Analysis.LadderBound.V m) v))
      (ObeliskV6.Analysis.LadderQuillen.pullH φ F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.pullH_cup1

/--
info: 'ObeliskV6.Analysis.LadderQuillen.pullH_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.pullH_add

/--
info: ObeliskV6.Analysis.LadderQuillen.pullH_add {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
  (F F' : ObeliskV6.Analysis.LadderQuillen.K m) :
  ObeliskV6.Analysis.LadderQuillen.pullH φ (F + F') =
    ObeliskV6.Analysis.LadderQuillen.pullH φ F + ObeliskV6.Analysis.LadderQuillen.pullH φ F'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.pullH_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.const_of_local_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.const_of_local_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.const_of_local_zero {m : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K m}
  (hl : ObeliskV6.Analysis.LadderExponentTwo.Local 0 F) (hi : ObeliskV6.Analysis.LadderExponentTwo.Invariant F)
  (g g' : ℕ → ObeliskV6.Analysis.LadderBound.V m) : F g = F g'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.const_of_local_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.local_face_stair' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.local_face_stair

/--
info: ObeliskV6.Analysis.LadderQuillen.local_face_stair.{u_1, u_2} {G : Type u_1} [AddCommGroup G] {A : Type u_2} [CommRing A]
  (f : G → G) {q : ℕ} {F : (ℕ → G) → A} (hF : ObeliskV6.Analysis.LadderExponentTwo.Local (q + 1) F) (g : ℕ → G) :
  F (ObeliskV6.Analysis.LadderExponentTwo.face (q + 2) (ObeliskV6.Analysis.LadderExponentTwo.stair f (q + 1) g)) =
    F fun (k : ℕ) => f (g k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.local_face_stair

/--
info: def ObeliskV6.Analysis.LadderQuillen.x0 : {m : ℕ} → ObeliskV6.Analysis.LadderBound.V (m + 1) →+ ZMod 2 :=
fun {m : ℕ} => Pi.evalAddMonoidHom (fun (x : Fin (m + 1)) => ZMod 2) 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.x0

/--
info: def ObeliskV6.Analysis.LadderQuillen.HInv : {m : ℕ} → ObeliskV6.Analysis.LadderQuillen.K (m + 1) → Prop :=
fun {m : ℕ} (B : ObeliskV6.Analysis.LadderQuillen.K (m + 1)) =>
  ∀ (h : ObeliskV6.Analysis.LadderBound.V (m + 1)),
    (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
            ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
          h =
        h →
      ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)), (B fun (k : ℕ) => h + g k) = B g
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.HInv

/--
info: def ObeliskV6.Analysis.LadderQuillen.tr2 : {m : ℕ} →
  ObeliskV6.Analysis.LadderQuillen.K (m + 1) → ObeliskV6.Analysis.LadderQuillen.K (m + 1) :=
fun {m : ℕ} (B : ObeliskV6.Analysis.LadderQuillen.K (m + 1)) (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) =>
  B g + B fun (k : ℕ) => ObeliskV6.Analysis.LadderExponentTwo.e0 + g k
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.tr2

/--
info: def ObeliskV6.Analysis.LadderQuillen.chi : {m : ℕ} →
  ObeliskV6.Analysis.LadderQuillen.K (m + 1) → ObeliskV6.Analysis.LadderQuillen.K (m + 1) :=
fun {m : ℕ} (F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)) (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) =>
  (1 + g 0 0) * F g
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.chi

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hInv_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hInv_of_invariant

/--
info: ObeliskV6.Analysis.LadderQuillen.hInv_of_invariant {m : ℕ} {B : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (h : ObeliskV6.Analysis.LadderExponentTwo.Invariant B) : ObeliskV6.Analysis.LadderQuillen.HInv B
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hInv_of_invariant

/--
info: 'ObeliskV6.Analysis.LadderQuillen.apply_zero_of_killFirst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.apply_zero_of_killFirst

/--
info: ObeliskV6.Analysis.LadderQuillen.apply_zero_of_killFirst {m : ℕ} {h : ObeliskV6.Analysis.LadderBound.V (m + 1)}
  (hh :
    (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
          ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
        h =
      h) :
  h 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.apply_zero_of_killFirst

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hInv_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hInv_add

/--
info: ObeliskV6.Analysis.LadderQuillen.hInv_add {m : ℕ} {B B' : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (h : ObeliskV6.Analysis.LadderQuillen.HInv B) (h' : ObeliskV6.Analysis.LadderQuillen.HInv B') :
  ObeliskV6.Analysis.LadderQuillen.HInv (B + B')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hInv_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.invariant_tr2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.invariant_tr2

/--
info: ObeliskV6.Analysis.LadderQuillen.invariant_tr2 {m : ℕ} {B : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hB : ObeliskV6.Analysis.LadderQuillen.HInv B) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant (ObeliskV6.Analysis.LadderQuillen.tr2 B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.invariant_tr2

/--
info: 'ObeliskV6.Analysis.LadderQuillen.tr2_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.tr2_invariant

/--
info: ObeliskV6.Analysis.LadderQuillen.tr2_invariant {m : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hF : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  ObeliskV6.Analysis.LadderQuillen.tr2 F g = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.tr2_invariant

/--
info: 'ObeliskV6.Analysis.LadderQuillen.local_tr2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.local_tr2

/--
info: ObeliskV6.Analysis.LadderQuillen.local_tr2 {m q : ℕ} {B : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hB : ObeliskV6.Analysis.LadderExponentTwo.Local q B) :
  ObeliskV6.Analysis.LadderExponentTwo.Local q (ObeliskV6.Analysis.LadderQuillen.tr2 B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.local_tr2

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hd_tr2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hd_tr2

/--
info: ObeliskV6.Analysis.LadderQuillen.hd_tr2 {m : ℕ} (q : ℕ) (B : ObeliskV6.Analysis.LadderQuillen.K (m + 1))
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  ObeliskV6.Analysis.LadderExponentTwo.hd q (ObeliskV6.Analysis.LadderQuillen.tr2 B) g =
    ObeliskV6.Analysis.LadderQuillen.tr2 (ObeliskV6.Analysis.LadderExponentTwo.hd q B) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hd_tr2

/--
info: 'ObeliskV6.Analysis.LadderQuillen.invariant_of_tr2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.invariant_of_tr2

/--
info: ObeliskV6.Analysis.LadderQuillen.invariant_of_tr2 {m : ℕ} {B : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hB : ObeliskV6.Analysis.LadderQuillen.HInv B)
  (h0 : ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)), ObeliskV6.Analysis.LadderQuillen.tr2 B g = 0) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant B
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.invariant_of_tr2

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hInv_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hInv_chi

/--
info: ObeliskV6.Analysis.LadderQuillen.hInv_chi {m : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hF : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) :
  ObeliskV6.Analysis.LadderQuillen.HInv (ObeliskV6.Analysis.LadderQuillen.chi F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hInv_chi

/--
info: 'ObeliskV6.Analysis.LadderQuillen.local_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.local_chi

/--
info: ObeliskV6.Analysis.LadderQuillen.local_chi {m k : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hF : ObeliskV6.Analysis.LadderExponentTwo.Local k F) :
  ObeliskV6.Analysis.LadderExponentTwo.Local k (ObeliskV6.Analysis.LadderQuillen.chi F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.local_chi

/--
info: 'ObeliskV6.Analysis.LadderQuillen.tr2_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.tr2_chi

/--
info: ObeliskV6.Analysis.LadderQuillen.tr2_chi {m : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hF : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  ObeliskV6.Analysis.LadderQuillen.tr2 (ObeliskV6.Analysis.LadderQuillen.chi F) g = F g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.tr2_chi

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hd_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hd_chi

/--
info: ObeliskV6.Analysis.LadderQuillen.hd_chi {m k : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hF : ObeliskV6.Analysis.LadderQuillen.Cocycle k F) (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  ObeliskV6.Analysis.LadderExponentTwo.hd k (ObeliskV6.Analysis.LadderQuillen.chi F) g =
    ObeliskV6.Analysis.LadderQuillen.cup1
      (⇑ObeliskV6.Analysis.LadderQuillen.x0 : ObeliskV6.Analysis.LadderBound.V (m + 1) → ZMod 2) F g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hd_chi

/--
info: 'ObeliskV6.Analysis.LadderQuillen.stair_addH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.stair_addH

/--
info: ObeliskV6.Analysis.LadderQuillen.stair_addH {m : ℕ} {h : ObeliskV6.Analysis.LadderBound.V (m + 1)}
  (hh :
    (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
          ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
        h =
      h)
  (j : ℕ) (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  (ObeliskV6.Analysis.LadderExponentTwo.stair
      (⇑ObeliskV6.Analysis.LadderExponentTwo.killFirst :
        ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
      j fun (k : ℕ) => h + g k) =
    fun (k : ℕ) =>
    h +
      ObeliskV6.Analysis.LadderExponentTwo.stair
        (⇑ObeliskV6.Analysis.LadderExponentTwo.killFirst :
          ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
        j g k
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.stair_addH

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hInv_prism' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hInv_prism

/--
info: ObeliskV6.Analysis.LadderQuillen.hInv_prism {m q : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hF : ObeliskV6.Analysis.LadderQuillen.HInv F) :
  ObeliskV6.Analysis.LadderQuillen.HInv
    (ObeliskV6.Analysis.LadderExponentTwo.prism
      (⇑ObeliskV6.Analysis.LadderExponentTwo.killFirst :
        ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
      q F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hInv_prism

/--
info: 'ObeliskV6.Analysis.LadderQuillen.invariant_pull_killFirst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.invariant_pull_killFirst

/--
info: ObeliskV6.Analysis.LadderQuillen.invariant_pull_killFirst {m : ℕ} {B : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hB : ObeliskV6.Analysis.LadderQuillen.HInv B) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant fun (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) =>
    B fun (k : ℕ) =>
      (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
          ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
        (g k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.invariant_pull_killFirst

/--
info: 'ObeliskV6.Analysis.LadderQuillen.prism_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.prism_cocycle

/--
info: ObeliskV6.Analysis.LadderQuillen.prism_cocycle {m q : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hl : ObeliskV6.Analysis.LadderExponentTwo.Local (q + 1) F) (hc : ObeliskV6.Analysis.LadderQuillen.Cocycle (q + 1) F)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  ObeliskV6.Analysis.LadderExponentTwo.hd q
      (ObeliskV6.Analysis.LadderExponentTwo.prism
        (⇑ObeliskV6.Analysis.LadderExponentTwo.killFirst :
          ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
        q F)
      g =
    F g +
      F fun (k : ℕ) =>
        (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
            ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
          (g k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.prism_cocycle

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_of_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_of_cup1

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_of_cup1 {m k : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hl : ObeliskV6.Analysis.LadderExponentTwo.Local k F) (hi : ObeliskV6.Analysis.LadderExponentTwo.Invariant F)
  (hc : ObeliskV6.Analysis.LadderQuillen.Cocycle k F)
  (h :
    ObeliskV6.Analysis.LadderQuillen.Exact (k + 1)
      (ObeliskV6.Analysis.LadderQuillen.cup1
        (⇑ObeliskV6.Analysis.LadderQuillen.x0 : ObeliskV6.Analysis.LadderBound.V (m + 1) → ZMod 2) F)) :
  ObeliskV6.Analysis.LadderQuillen.Exact k F
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_of_cup1

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exists_cup1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exists_cup1

/--
info: ObeliskV6.Analysis.LadderQuillen.exists_cup1 {m k : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (hl : ObeliskV6.Analysis.LadderExponentTwo.Local (k + 1) F) (hi : ObeliskV6.Analysis.LadderExponentTwo.Invariant F)
  (hc : ObeliskV6.Analysis.LadderQuillen.Cocycle (k + 1) F)
  (h :
    ObeliskV6.Analysis.LadderQuillen.Exact (k + 1) fun (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) =>
      F fun (j : ℕ) =>
        (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
            ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
          (g j)) :
  ∃ (F' : ObeliskV6.Analysis.LadderQuillen.K (m + 1)),
    ObeliskV6.Analysis.LadderExponentTwo.Local k F' ∧
      ObeliskV6.Analysis.LadderExponentTwo.Invariant F' ∧
        ObeliskV6.Analysis.LadderQuillen.Cocycle k F' ∧
          ObeliskV6.Analysis.LadderQuillen.Exact (k + 1)
            (F +
              ObeliskV6.Analysis.LadderQuillen.cup1
                (⇑ObeliskV6.Analysis.LadderQuillen.x0 : ObeliskV6.Analysis.LadderBound.V (m + 1) → ZMod 2) F')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exists_cup1

/--
info: def ObeliskV6.Analysis.LadderQuillen.xpow : {m : ℕ} →
  ℕ → ObeliskV6.Analysis.LadderQuillen.K (m + 1) → ObeliskV6.Analysis.LadderQuillen.K (m + 1) :=
fun {m : ℕ} (j : ℕ) (F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)) =>
  (ObeliskV6.Analysis.LadderQuillen.cup1
        (⇑ObeliskV6.Analysis.LadderQuillen.x0 : ObeliskV6.Analysis.LadderBound.V (m + 1) → ZMod 2))^[j]
    F
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.xpow

/--
info: 'ObeliskV6.Analysis.LadderQuillen.xpow_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.xpow_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.xpow_zero {m : ℕ} (F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)) :
  ObeliskV6.Analysis.LadderQuillen.xpow 0 F = F
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.xpow_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.xpow_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.xpow_succ

/--
info: ObeliskV6.Analysis.LadderQuillen.xpow_succ {m : ℕ} (j : ℕ) (F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)) :
  ObeliskV6.Analysis.LadderQuillen.xpow (j + 1) F =
    ObeliskV6.Analysis.LadderQuillen.cup1
      (⇑ObeliskV6.Analysis.LadderQuillen.x0 : ObeliskV6.Analysis.LadderBound.V (m + 1) → ZMod 2)
      (ObeliskV6.Analysis.LadderQuillen.xpow j F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.xpow_succ

/--
info: 'ObeliskV6.Analysis.LadderQuillen.xpow_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.xpow_add

/--
info: ObeliskV6.Analysis.LadderQuillen.xpow_add {m : ℕ} (j : ℕ) (F F' : ObeliskV6.Analysis.LadderQuillen.K (m + 1)) :
  ObeliskV6.Analysis.LadderQuillen.xpow j (F + F') =
    ObeliskV6.Analysis.LadderQuillen.xpow j F + ObeliskV6.Analysis.LadderQuillen.xpow j F'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.xpow_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.xpow_zero_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.xpow_zero_fun

/--
info: ObeliskV6.Analysis.LadderQuillen.xpow_zero_fun {m : ℕ} (j : ℕ) : ObeliskV6.Analysis.LadderQuillen.xpow j 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.xpow_zero_fun

/--
info: 'ObeliskV6.Analysis.LadderQuillen.local_xpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.local_xpow

/--
info: ObeliskV6.Analysis.LadderQuillen.local_xpow {m d : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (h : ObeliskV6.Analysis.LadderExponentTwo.Local d F) (j : ℕ) :
  ObeliskV6.Analysis.LadderExponentTwo.Local (d + j) (ObeliskV6.Analysis.LadderQuillen.xpow j F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.local_xpow

/--
info: 'ObeliskV6.Analysis.LadderQuillen.invariant_xpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.invariant_xpow

/--
info: ObeliskV6.Analysis.LadderQuillen.invariant_xpow {m : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (h : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) (j : ℕ) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant (ObeliskV6.Analysis.LadderQuillen.xpow j F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.invariant_xpow

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycle_xpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycle_xpow

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycle_xpow {m d : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (h : ObeliskV6.Analysis.LadderQuillen.Cocycle d F) (j : ℕ) :
  ObeliskV6.Analysis.LadderQuillen.Cocycle (d + j) (ObeliskV6.Analysis.LadderQuillen.xpow j F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycle_xpow

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_xpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_xpow

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_xpow {m d : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)}
  (h : ObeliskV6.Analysis.LadderQuillen.Exact d F) (j : ℕ) :
  ObeliskV6.Analysis.LadderQuillen.Exact (d + j) (ObeliskV6.Analysis.LadderQuillen.xpow j F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_xpow

/--
info: 'ObeliskV6.Analysis.LadderQuillen.xpow_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.xpow_restrict

/--
info: ObeliskV6.Analysis.LadderQuillen.xpow_restrict {m : ℕ} (j : ℕ) (F : ObeliskV6.Analysis.LadderQuillen.K (m + 1))
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  (ObeliskV6.Analysis.LadderQuillen.xpow (j + 1) F fun (k : ℕ) =>
      (ObeliskV6.Analysis.LadderExponentTwo.zeroFirst :
          ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V (m + 1))
        (g k)) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.xpow_restrict

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cup1_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cup1_sum

/--
info: ObeliskV6.Analysis.LadderQuillen.cup1_sum.{u_1} {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) {ι : Type u_1}
  (s : Finset ι) (F : ι → ObeliskV6.Analysis.LadderQuillen.K m) :
  ObeliskV6.Analysis.LadderQuillen.cup1 f (∑ j ∈ s, F j) = ∑ j ∈ s, ObeliskV6.Analysis.LadderQuillen.cup1 f (F j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cup1_sum

/--
info: 'ObeliskV6.Analysis.LadderQuillen.local_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.local_sum

/--
info: ObeliskV6.Analysis.LadderQuillen.local_sum.{u_1} {m k : ℕ} {ι : Type u_1} (s : Finset ι)
  {F : ι → ObeliskV6.Analysis.LadderQuillen.K m} (h : ∀ j ∈ s, ObeliskV6.Analysis.LadderExponentTwo.Local k (F j)) :
  ObeliskV6.Analysis.LadderExponentTwo.Local k (∑ j ∈ s, F j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.local_sum

/--
info: 'ObeliskV6.Analysis.LadderQuillen.invariant_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.invariant_sum

/--
info: ObeliskV6.Analysis.LadderQuillen.invariant_sum.{u_1} {m : ℕ} {ι : Type u_1} (s : Finset ι)
  {F : ι → ObeliskV6.Analysis.LadderQuillen.K m} (h : ∀ j ∈ s, ObeliskV6.Analysis.LadderExponentTwo.Invariant (F j)) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant (∑ j ∈ s, F j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.invariant_sum

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycle_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycle_add

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycle_add {m k : ℕ} {F F' : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderQuillen.Cocycle k F) (h' : ObeliskV6.Analysis.LadderQuillen.Cocycle k F') :
  ObeliskV6.Analysis.LadderQuillen.Cocycle k (F + F')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycle_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycle_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycle_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycle_zero {m : ℕ} (k : ℕ) : ObeliskV6.Analysis.LadderQuillen.Cocycle k 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycle_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycle_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycle_sum

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycle_sum.{u_1} {m k : ℕ} {ι : Type u_1} (s : Finset ι)
  {F : ι → ObeliskV6.Analysis.LadderQuillen.K m} (h : ∀ j ∈ s, ObeliskV6.Analysis.LadderQuillen.Cocycle k (F j)) :
  ObeliskV6.Analysis.LadderQuillen.Cocycle k (∑ j ∈ s, F j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycle_sum

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_sum

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_sum.{u_1} {m k : ℕ} {ι : Type u_1} (s : Finset ι)
  {F : ι → ObeliskV6.Analysis.LadderQuillen.K m} (h : ∀ j ∈ s, ObeliskV6.Analysis.LadderQuillen.Exact k (F j)) :
  ObeliskV6.Analysis.LadderQuillen.Exact k (∑ j ∈ s, F j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_sum

/--
info: 'ObeliskV6.Analysis.LadderQuillen.pullH_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.pullH_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.pullH_zero {m m' : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderQuillen.pullH φ 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.pullH_zero

/--
info: def ObeliskV6.Analysis.LadderQuillen.phi : (m : ℕ) →
  ℕ → ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderQuillen.K m :=
fun (x x_1 : ℕ) (x_2 : ObeliskV6.Analysis.LadderBound.R x) =>
  Nat.brecOn (motive := fun (x : ℕ) => ℕ → ObeliskV6.Analysis.LadderBound.R x → ObeliskV6.Analysis.LadderQuillen.K x) x
    ObeliskV6.Analysis.LadderQuillen.phi._f x_1 x_2
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.phi

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_succ

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_succ {m : ℕ} (k : ℕ) (P : ObeliskV6.Analysis.LadderBound.R (m + 1)) :
  ObeliskV6.Analysis.LadderQuillen.phi (m + 1) k P =
    ∑ j ∈ Finset.range (k + 1),
      ObeliskV6.Analysis.LadderQuillen.xpow j
        (ObeliskV6.Analysis.LadderQuillen.pullH ObeliskV6.Analysis.LadderExponentTwo.dropFirst
          (ObeliskV6.Analysis.LadderQuillen.phi m (k - j)
            ((((MvPolynomial.finSuccEquiv (ZMod 2) m :
                      MvPolynomial (Fin (m + 1)) (ZMod 2) → Polynomial (MvPolynomial (Fin m) (ZMod 2)))
                    P).coeff :
                ℕ → MvPolynomial (Fin m) (ZMod 2))
              j)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_succ

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_good

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_good (m k : ℕ) (P : ObeliskV6.Analysis.LadderBound.R m) :
  ObeliskV6.Analysis.LadderExponentTwo.Local k (ObeliskV6.Analysis.LadderQuillen.phi m k P) ∧
    ObeliskV6.Analysis.LadderExponentTwo.Invariant (ObeliskV6.Analysis.LadderQuillen.phi m k P) ∧
      ObeliskV6.Analysis.LadderQuillen.Cocycle k (ObeliskV6.Analysis.LadderQuillen.phi m k P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_good

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_add

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_add (m k : ℕ) (P Q : ObeliskV6.Analysis.LadderBound.R m) :
  ObeliskV6.Analysis.LadderQuillen.phi m k (P + Q) =
    ObeliskV6.Analysis.LadderQuillen.phi m k P + ObeliskV6.Analysis.LadderQuillen.phi m k Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_add

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_zero (m k : ℕ) : ObeliskV6.Analysis.LadderQuillen.phi m k 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_smul

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_smul (m k : ℕ) (c : ZMod 2) (P : ObeliskV6.Analysis.LadderBound.R m) :
  ObeliskV6.Analysis.LadderQuillen.phi m k (c • P) = c • ObeliskV6.Analysis.LadderQuillen.phi m k P
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_smul

/--
info: def ObeliskV6.Analysis.LadderQuillen.phiHom : (m : ℕ) →
  ℕ → ObeliskV6.Analysis.LadderBound.R m →+ ObeliskV6.Analysis.LadderQuillen.K m :=
fun (m k : ℕ) => { toFun := ObeliskV6.Analysis.LadderQuillen.phi m k, map_zero' := ⋯, map_add' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.phiHom

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_deg_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_deg_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_deg_zero (m : ℕ) (P : ObeliskV6.Analysis.LadderBound.R m)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderQuillen.phi m 0 P g = (MvPolynomial.constantCoeff : MvPolynomial (Fin m) (ZMod 2) → ZMod 2) P
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_deg_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.finSuccEquiv_C'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.finSuccEquiv_C'

/--
info: ObeliskV6.Analysis.LadderQuillen.finSuccEquiv_C' {m : ℕ} (c : ZMod 2) :
  (MvPolynomial.finSuccEquiv (ZMod 2) m :
        MvPolynomial (Fin (m + 1)) (ZMod 2) → Polynomial (MvPolynomial (Fin m) (ZMod 2)))
      ((MvPolynomial.C : ZMod 2 → MvPolynomial (Fin (m + 1)) (ZMod 2)) c) =
    (Polynomial.C : MvPolynomial (Fin m) (ZMod 2) → Polynomial (MvPolynomial (Fin m) (ZMod 2)))
      ((MvPolynomial.C : ZMod 2 → MvPolynomial (Fin m) (ZMod 2)) c)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.finSuccEquiv_C'

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_C

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_C (m k : ℕ) (c : ZMod 2) (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderQuillen.phi m k ((MvPolynomial.C : ZMod 2 → MvPolynomial (Fin m) (ZMod 2)) c) g =
    if k = 0 then c else 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_C

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_restrict

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_restrict {m : ℕ} (k : ℕ) (P : ObeliskV6.Analysis.LadderBound.R (m + 1)) :
  ObeliskV6.Analysis.LadderQuillen.pullH ObeliskV6.Analysis.LadderExponentTwo.zeroFirst
      (ObeliskV6.Analysis.LadderQuillen.phi (m + 1) k P) =
    ObeliskV6.Analysis.LadderQuillen.phi m k
      ((((MvPolynomial.finSuccEquiv (ZMod 2) m :
                MvPolynomial (Fin (m + 1)) (ZMod 2) → Polynomial (MvPolynomial (Fin m) (ZMod 2)))
              P).coeff :
          ℕ → MvPolynomial (Fin m) (ZMod 2))
        0)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_restrict

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_X0_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_X0_mul

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_X0_mul {m : ℕ} (k : ℕ) (P : ObeliskV6.Analysis.LadderBound.R (m + 1)) :
  ObeliskV6.Analysis.LadderQuillen.phi (m + 1) (k + 1) (MvPolynomial.X 0 * P) =
    ObeliskV6.Analysis.LadderQuillen.cup1
      (⇑ObeliskV6.Analysis.LadderQuillen.x0 : ObeliskV6.Analysis.LadderBound.V (m + 1) → ZMod 2)
      (ObeliskV6.Analysis.LadderQuillen.phi (m + 1) k P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_X0_mul

/--
info: 'ObeliskV6.Analysis.LadderQuillen.finSuccEquiv_rename_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.finSuccEquiv_rename_succ

/--
info: ObeliskV6.Analysis.LadderQuillen.finSuccEquiv_rename_succ {m : ℕ} (Q : ObeliskV6.Analysis.LadderBound.R m) :
  (MvPolynomial.finSuccEquiv (ZMod 2) m :
        MvPolynomial (Fin (m + 1)) (ZMod 2) → Polynomial (MvPolynomial (Fin m) (ZMod 2)))
      ((MvPolynomial.rename Fin.succ : MvPolynomial (Fin m) (ZMod 2) → MvPolynomial (Fin (m + 1)) (ZMod 2)) Q) =
    (Polynomial.C : ObeliskV6.Analysis.LadderBound.R m → Polynomial (ObeliskV6.Analysis.LadderBound.R m)) Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.finSuccEquiv_rename_succ

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_rename' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_rename

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_rename {m : ℕ} (k : ℕ) (Q : ObeliskV6.Analysis.LadderBound.R m) :
  ObeliskV6.Analysis.LadderQuillen.phi (m + 1) k
      ((MvPolynomial.rename Fin.succ : MvPolynomial (Fin m) (ZMod 2) → MvPolynomial (Fin (m + 1)) (ZMod 2)) Q) =
    ObeliskV6.Analysis.LadderQuillen.pullH ObeliskV6.Analysis.LadderExponentTwo.dropFirst
      (ObeliskV6.Analysis.LadderQuillen.phi m k Q)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_rename

/--
info: 'ObeliskV6.Analysis.LadderQuillen.isHomogeneous_of_X_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.isHomogeneous_of_X_mul

/--
info: ObeliskV6.Analysis.LadderQuillen.isHomogeneous_of_X_mul {n : ℕ} {i : Fin n} {P : ObeliskV6.Analysis.LadderBound.R n}
  {k : ℕ} (h : (MvPolynomial.X i * P).IsHomogeneous (k + 1)) : MvPolynomial.IsHomogeneous P k
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.isHomogeneous_of_X_mul

/--
info: 'ObeliskV6.Analysis.LadderQuillen.eq_C_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.eq_C_of_zero

/--
info: ObeliskV6.Analysis.LadderQuillen.eq_C_of_zero {P : ObeliskV6.Analysis.LadderBound.R 0} :
  P =
    (MvPolynomial.C : ZMod 2 → MvPolynomial (Fin 0) (ZMod 2))
      ((MvPolynomial.constantCoeff : MvPolynomial (Fin 0) (ZMod 2) → ZMod 2) P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.eq_C_of_zero

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_inj

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_inj (m k : ℕ) (P : ObeliskV6.Analysis.LadderBound.R m) :
  MvPolynomial.IsHomogeneous P k →
    ObeliskV6.Analysis.LadderQuillen.Exact k (ObeliskV6.Analysis.LadderQuillen.phi m k P) → P = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_inj

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_onto

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_onto (m k : ℕ) (F : ObeliskV6.Analysis.LadderQuillen.K m) :
  ObeliskV6.Analysis.LadderExponentTwo.Local k F →
    ObeliskV6.Analysis.LadderExponentTwo.Invariant F →
      ObeliskV6.Analysis.LadderQuillen.Cocycle k F →
        ∃ (P : ObeliskV6.Analysis.LadderBound.R m),
          MvPolynomial.IsHomogeneous P k ∧
            ObeliskV6.Analysis.LadderQuillen.Exact k (F + ObeliskV6.Analysis.LadderQuillen.phi m k P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_onto

/--
info: def ObeliskV6.Analysis.LadderQuillen.ev : {m : ℕ} → Fin m → ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2 :=
fun {m : ℕ} (i : Fin m) => Pi.evalAddMonoidHom (fun (x : Fin m) => ZMod 2) i
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.ev

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_of_eq

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_of_eq {m k : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V m), F g = 0) : ObeliskV6.Analysis.LadderQuillen.Exact k F
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_of_eq

/--
info: 'ObeliskV6.Analysis.LadderQuillen.swap_xpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.swap_xpow

/--
info: ObeliskV6.Analysis.LadderQuillen.swap_xpow {m : ℕ} (a : ObeliskV6.Analysis.LadderBound.V (m + 1) →+ ZMod 2) {d : ℕ}
  {F : ObeliskV6.Analysis.LadderQuillen.K (m + 1)} (hl : ObeliskV6.Analysis.LadderExponentTwo.Local d F)
  (hi : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) (hc : ObeliskV6.Analysis.LadderQuillen.Cocycle d F) (l : ℕ) :
  ObeliskV6.Analysis.LadderQuillen.Exact (d + l + 1)
    (ObeliskV6.Analysis.LadderQuillen.xpow l
        (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑a : ObeliskV6.Analysis.LadderBound.V (m + 1) → ZMod 2) F) +
      ObeliskV6.Analysis.LadderQuillen.cup1 (⇑a : ObeliskV6.Analysis.LadderBound.V (m + 1) → ZMod 2)
        (ObeliskV6.Analysis.LadderQuillen.xpow l F))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.swap_xpow

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_deg_zero_X_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_deg_zero_X_mul

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_deg_zero_X_mul {m : ℕ} (i : Fin m) (P : ObeliskV6.Analysis.LadderBound.R m)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V m) : ObeliskV6.Analysis.LadderQuillen.phi m 0 (MvPolynomial.X i * P) g = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_deg_zero_X_mul

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cup1_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cup1_coord

/--
info: ObeliskV6.Analysis.LadderQuillen.cup1_coord (m : ℕ) (i : Fin m) (k : ℕ) (P : ObeliskV6.Analysis.LadderBound.R m) :
  ObeliskV6.Analysis.LadderQuillen.Exact (k + 1)
    (ObeliskV6.Analysis.LadderQuillen.cup1
        (⇑(ObeliskV6.Analysis.LadderQuillen.ev i) : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
        (ObeliskV6.Analysis.LadderQuillen.phi m k P) +
      ObeliskV6.Analysis.LadderQuillen.phi m (k + 1) (MvPolynomial.X i * P))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cup1_coord

/--
info: def ObeliskV6.Analysis.LadderQuillen.lin : {m : ℕ} →
  (ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2) → ObeliskV6.Analysis.LadderBound.R m :=
fun {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2) =>
  ∑ i : Fin m, (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) (Pi.single i 1) • MvPolynomial.X i
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.lin

/--
info: 'ObeliskV6.Analysis.LadderQuillen.hom_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.hom_expand

/--
info: ObeliskV6.Analysis.LadderQuillen.hom_expand {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2)
  (v : ObeliskV6.Analysis.LadderBound.V m) :
  (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) v =
    ∑ i : Fin m,
      (f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) (Pi.single i 1) *
        (ObeliskV6.Analysis.LadderQuillen.ev i : ObeliskV6.Analysis.LadderBound.V m → ZMod 2) v
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.hom_expand

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_smul

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_smul {m k : ℕ} (c : ZMod 2) {F : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderQuillen.Exact k F) : ObeliskV6.Analysis.LadderQuillen.Exact k (c • F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_smul

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cup1_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cup1_lin

/--
info: ObeliskV6.Analysis.LadderQuillen.cup1_lin {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2) (k : ℕ)
  (P : ObeliskV6.Analysis.LadderBound.R m) :
  ObeliskV6.Analysis.LadderQuillen.Exact (k + 1)
    (ObeliskV6.Analysis.LadderQuillen.cup1 (⇑f : ObeliskV6.Analysis.LadderBound.V m → ZMod 2)
        (ObeliskV6.Analysis.LadderQuillen.phi m k P) +
      ObeliskV6.Analysis.LadderQuillen.phi m (k + 1) (ObeliskV6.Analysis.LadderQuillen.lin f * P))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cup1_lin

/--
info: 'ObeliskV6.Analysis.LadderQuillen.pullPoly_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.pullPoly_X

/--
info: ObeliskV6.Analysis.LadderQuillen.pullPoly_X {m' m : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) (i : Fin m) :
  (ObeliskV6.Analysis.LadderBound.pullPoly φ : ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderBound.R m')
      (MvPolynomial.X i) =
    ObeliskV6.Analysis.LadderQuillen.lin ((ObeliskV6.Analysis.LadderQuillen.ev i).comp φ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.pullPoly_X

/--
info: 'ObeliskV6.Analysis.LadderQuillen.pullPoly_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.pullPoly_C

/--
info: ObeliskV6.Analysis.LadderQuillen.pullPoly_C {m' m : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m) (c : ZMod 2) :
  (ObeliskV6.Analysis.LadderBound.pullPoly φ : ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderBound.R m')
      ((MvPolynomial.C : ZMod 2 → MvPolynomial (Fin m) (ZMod 2)) c) =
    (MvPolynomial.C : ZMod 2 → MvPolynomial (Fin m') (ZMod 2)) c
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.pullPoly_C

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_trans

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_trans {m k : ℕ} {F G H : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderQuillen.Exact k (F + G)) (h' : ObeliskV6.Analysis.LadderQuillen.Exact k (G + H)) :
  ObeliskV6.Analysis.LadderQuillen.Exact k (F + H)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_trans

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_comm

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_comm {m k : ℕ} {F G : ObeliskV6.Analysis.LadderQuillen.K m}
  (h : ObeliskV6.Analysis.LadderQuillen.Exact k (F + G)) : ObeliskV6.Analysis.LadderQuillen.Exact k (G + F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_comm

/--
info: 'ObeliskV6.Analysis.LadderQuillen.phi_natural' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.phi_natural

/--
info: ObeliskV6.Analysis.LadderQuillen.phi_natural {m' m : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
  (P : ObeliskV6.Analysis.LadderBound.R m) (k : ℕ) :
  ObeliskV6.Analysis.LadderQuillen.Exact k
    (ObeliskV6.Analysis.LadderQuillen.pullH φ (ObeliskV6.Analysis.LadderQuillen.phi m k P) +
      ObeliskV6.Analysis.LadderQuillen.phi m' k
        ((ObeliskV6.Analysis.LadderBound.pullPoly φ :
            ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderBound.R m')
          P))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.phi_natural

/--
info: 'ObeliskV6.Analysis.LadderQuillen.lin_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.lin_isHomogeneous

/--
info: ObeliskV6.Analysis.LadderQuillen.lin_isHomogeneous {m : ℕ} (f : ObeliskV6.Analysis.LadderBound.V m →+ ZMod 2) :
  MvPolynomial.IsHomogeneous (ObeliskV6.Analysis.LadderQuillen.lin f) 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.lin_isHomogeneous

/--
info: 'ObeliskV6.Analysis.LadderQuillen.pullPoly_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.pullPoly_isHomogeneous

/--
info: ObeliskV6.Analysis.LadderQuillen.pullPoly_isHomogeneous {m' m : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
  {P : ObeliskV6.Analysis.LadderBound.R m} {k : ℕ} (h : MvPolynomial.IsHomogeneous P k) :
  MvPolynomial.IsHomogeneous
    ((ObeliskV6.Analysis.LadderBound.pullPoly φ :
        ObeliskV6.Analysis.LadderBound.R m → ObeliskV6.Analysis.LadderBound.R m')
      P)
    k
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.pullPoly_isHomogeneous

/--
info: 'ObeliskV6.Analysis.LadderQuillen.dG_eq_dB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.dG_eq_dB

/--
info: ObeliskV6.Analysis.LadderQuillen.dG_eq_dB {m d : ℕ} (b : ObeliskV6.Analysis.LadderBound.BCochain m d) :
  ObeliskV6.Analysis.LadderExponentTwo.dG b = ObeliskV6.Analysis.LadderBound.dB b
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.dG_eq_dB

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycle_homog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycle_homog

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycle_homog {m k : ℕ} {c : ObeliskV6.Analysis.LadderBound.BCochain m k}
  (hc : ObeliskV6.Analysis.LadderBound.CocycleB c) :
  ObeliskV6.Analysis.LadderQuillen.Cocycle k (ObeliskV6.Analysis.LadderExponentTwo.homog c)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycle_homog

/--
info: 'ObeliskV6.Analysis.LadderQuillen.exact_homog_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.exact_homog_iff

/--
info: ObeliskV6.Analysis.LadderQuillen.exact_homog_iff {m k : ℕ} (c : ObeliskV6.Analysis.LadderBound.BCochain m (k + 1)) :
  ObeliskV6.Analysis.LadderQuillen.Exact (k + 1) (ObeliskV6.Analysis.LadderExponentTwo.homog c) ↔
    ObeliskV6.Analysis.LadderBound.CoboundaryB c
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.exact_homog_iff

/--
info: 'ObeliskV6.Analysis.LadderQuillen.homog_pullB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.homog_pullB

/--
info: ObeliskV6.Analysis.LadderQuillen.homog_pullB {m' m k : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
  (c : ObeliskV6.Analysis.LadderBound.BCochain m k) :
  ObeliskV6.Analysis.LadderExponentTwo.homog (ObeliskV6.Analysis.LadderBound.pullB φ c) =
    ObeliskV6.Analysis.LadderQuillen.pullH φ (ObeliskV6.Analysis.LadderExponentTwo.homog c)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.homog_pullB

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycleB_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycleB_pull

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycleB_pull {m' m k : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m' →+ ObeliskV6.Analysis.LadderBound.V m)
  {c : ObeliskV6.Analysis.LadderBound.BCochain m k} (hc : ObeliskV6.Analysis.LadderBound.CocycleB c) :
  ObeliskV6.Analysis.LadderBound.CocycleB (ObeliskV6.Analysis.LadderBound.pullB φ c)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycleB_pull

/--
info: 'ObeliskV6.Analysis.LadderQuillen.cocycleB_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.cocycleB_add

/--
info: ObeliskV6.Analysis.LadderQuillen.cocycleB_add {m k : ℕ} {c c' : ObeliskV6.Analysis.LadderBound.BCochain m k}
  (hc : ObeliskV6.Analysis.LadderBound.CocycleB c) (hc' : ObeliskV6.Analysis.LadderBound.CocycleB c') :
  ObeliskV6.Analysis.LadderBound.CocycleB (c + c')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.cocycleB_add

/--
info: def ObeliskV6.Analysis.LadderQuillen.theta : ObeliskV6.Analysis.LadderBound.Reading :=
fun (m k : ℕ) (c : ObeliskV6.Analysis.LadderBound.BCochain m k) =>
  if h :
      ∃ (P : ObeliskV6.Analysis.LadderBound.R m),
        MvPolynomial.IsHomogeneous P k ∧
          ObeliskV6.Analysis.LadderQuillen.Exact k
            (ObeliskV6.Analysis.LadderExponentTwo.homog c + ObeliskV6.Analysis.LadderQuillen.phi m k P) then
    h.choose
  else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderQuillen.theta

/--
info: 'ObeliskV6.Analysis.LadderQuillen.theta_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.theta_spec

/--
info: ObeliskV6.Analysis.LadderQuillen.theta_spec {m k : ℕ} {c : ObeliskV6.Analysis.LadderBound.BCochain m k}
  (hc : ObeliskV6.Analysis.LadderBound.CocycleB c) :
  MvPolynomial.IsHomogeneous (ObeliskV6.Analysis.LadderQuillen.theta m k c) k ∧
    ObeliskV6.Analysis.LadderQuillen.Exact k
      (ObeliskV6.Analysis.LadderExponentTwo.homog c +
        ObeliskV6.Analysis.LadderQuillen.phi m k (ObeliskV6.Analysis.LadderQuillen.theta m k c))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.theta_spec

/--
info: 'ObeliskV6.Analysis.LadderQuillen.eq_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.eq_of_exact

/--
info: ObeliskV6.Analysis.LadderQuillen.eq_of_exact {m k : ℕ} {F : ObeliskV6.Analysis.LadderQuillen.K m}
  {P P' : ObeliskV6.Analysis.LadderBound.R m} (hP : MvPolynomial.IsHomogeneous P k)
  (hP' : MvPolynomial.IsHomogeneous P' k)
  (h : ObeliskV6.Analysis.LadderQuillen.Exact k (F + ObeliskV6.Analysis.LadderQuillen.phi m k P))
  (h' : ObeliskV6.Analysis.LadderQuillen.Exact k (F + ObeliskV6.Analysis.LadderQuillen.phi m k P')) : P = P'
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.eq_of_exact

/--
info: 'ObeliskV6.Analysis.LadderQuillen.quillenPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.quillenPolynomial

/--
info: ObeliskV6.Analysis.LadderQuillen.quillenPolynomial :
  ObeliskV6.Analysis.LadderBound.QuillenPolynomial ObeliskV6.Analysis.LadderQuillen.theta
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.quillenPolynomial

/--
info: 'ObeliskV6.Analysis.LadderQuillen.ladder_bound_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.ladder_bound_proved

/--
info: ObeliskV6.Analysis.LadderQuillen.ladder_bound_proved {n d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f)
  (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) : 2 ^ n - 2 ≤ d + 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.ladder_bound_proved

/--
info: 'ObeliskV6.Analysis.LadderQuillen.ladder_reading_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.ladder_reading_proved

/--
info: ObeliskV6.Analysis.LadderQuillen.ladder_reading_proved {n d : ℕ} (hd : d + 1 = 2 ^ n - 2)
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  ObeliskV6.Analysis.LadderQuillen.theta n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) =
    ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.ladder_reading_proved

/--
info: 'ObeliskV6.Analysis.LadderQuillen.ladder_unique_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.ladder_unique_proved

/--
info: ObeliskV6.Analysis.LadderQuillen.ladder_unique_proved {n d : ℕ} (hd : d + 1 = 2 ^ n - 2)
  {f f' : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f)
  (hf' : ObeliskV6.Analysis.LadderBound.CocycleQ f') (hvan' : ObeliskV6.Analysis.LadderBound.VanishesOnProper f')
  (hnz' : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f') : ObeliskV6.Analysis.LadderBound.CoboundaryQ (f - f')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.ladder_unique_proved

/--
info: 'ObeliskV6.Analysis.LadderQuillen.ladder_three_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.ladder_three_proved

/--
info: ObeliskV6.Analysis.LadderQuillen.ladder_three_proved {d : ℕ} {f : ObeliskV6.Analysis.LadderBound.QCochain 3 (d + 1)}
  (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f) (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f)
  (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  6 ≤ d + 1 ∧
    (d + 1 = 6 →
      ObeliskV6.Analysis.LadderQuillen.theta 3 (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) =
        (ObeliskV6.Analysis.LadderBound.Sq1 3 : ObeliskV6.Analysis.LadderBound.R 3 → ObeliskV6.Analysis.LadderBound.R 3)
          ObeliskV6.Analysis.LadderBound.y3)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.ladder_three_proved

/--
info: 'ObeliskV6.Analysis.LadderQuillen.ladder_exists_of_sqOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderQuillen.ladder_exists_of_sqOne

/--
info: ObeliskV6.Analysis.LadderQuillen.ladder_exists_of_sqOne
  (hS : ObeliskV6.Analysis.LadderBound.SqOneImage ObeliskV6.Analysis.LadderQuillen.theta) {n d : ℕ} (hn : 2 ≤ n)
  (hd : d + 1 = 2 ^ n - 2) :
  ∃ (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)),
    ObeliskV6.Analysis.LadderBound.CocycleQ f ∧
      ObeliskV6.Analysis.LadderBound.VanishesOnProper f ∧
        ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f ∧
          ObeliskV6.Analysis.LadderQuillen.theta n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) =
            ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderQuillen.ladder_exists_of_sqOne
