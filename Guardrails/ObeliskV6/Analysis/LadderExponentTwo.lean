import ObeliskV6.Analysis.LadderExponentTwo

/-! # Guard entries for `ObeliskV6.Analysis.LadderExponentTwo`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.LadderExponentTwo — `ObeliskV6/Analysis/LadderExponentTwo.lean` -/

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.face.{u_1} : {G : Type u_1} → ℕ → (ℕ → G) → ℕ → G :=
fun {G : Type u_1} (i : ℕ) (g : ℕ → G) (k : ℕ) => if k < i then g k else g (k + 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.face

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.hd.{u_1, u_2} : {G : Type u_1} →
  {A : Type u_2} → [CommRing A] → ℕ → ((ℕ → G) → A) → (ℕ → G) → A :=
fun {G : Type u_1} {A : Type u_2} [CommRing A] (q : ℕ) (F : (ℕ → G) → A) (g : ℕ → G) =>
  ∑ i ∈ Finset.range (q + 2), (-1) ^ i * F (ObeliskV6.Analysis.LadderExponentTwo.face i g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.hd

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.stair.{u_1} : {G : Type u_1} → (G → G) → ℕ → (ℕ → G) → ℕ → G :=
fun {G : Type u_1} (f : G → G) (j : ℕ) (g : ℕ → G) (k : ℕ) => if k ≤ j then f (g k) else g (k - 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.stair

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.prism.{u_1, u_2} : {G : Type u_1} →
  {A : Type u_2} → [CommRing A] → (G → G) → ℕ → ((ℕ → G) → A) → (ℕ → G) → A :=
fun {G : Type u_1} {A : Type u_2} [CommRing A] (f : G → G) (q : ℕ) (F : (ℕ → G) → A) (g : ℕ → G) =>
  ∑ j ∈ Finset.range (q + 1), (-1) ^ j * F (ObeliskV6.Analysis.LadderExponentTwo.stair f j g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.prism

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.face_stair_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.face_stair_lt

/--
info: ObeliskV6.Analysis.LadderExponentTwo.face_stair_lt.{u_1} {G : Type u_1} (f : G → G) {i j : ℕ} (h : i ≤ j) (g : ℕ → G) :
  ObeliskV6.Analysis.LadderExponentTwo.face i (ObeliskV6.Analysis.LadderExponentTwo.stair f (j + 1) g) =
    ObeliskV6.Analysis.LadderExponentTwo.stair f j (ObeliskV6.Analysis.LadderExponentTwo.face i g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.face_stair_lt

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.face_stair_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.face_stair_gt

/--
info: ObeliskV6.Analysis.LadderExponentTwo.face_stair_gt.{u_1} {G : Type u_1} (f : G → G) {i j : ℕ} (h : j < i) (g : ℕ → G) :
  ObeliskV6.Analysis.LadderExponentTwo.face (i + 1) (ObeliskV6.Analysis.LadderExponentTwo.stair f j g) =
    ObeliskV6.Analysis.LadderExponentTwo.stair f j (ObeliskV6.Analysis.LadderExponentTwo.face i g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.face_stair_gt

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.face_stair_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.face_stair_succ

/--
info: ObeliskV6.Analysis.LadderExponentTwo.face_stair_succ.{u_1} {G : Type u_1} (f : G → G) (j : ℕ) (g : ℕ → G) :
  ObeliskV6.Analysis.LadderExponentTwo.face (j + 1) (ObeliskV6.Analysis.LadderExponentTwo.stair f (j + 1) g) =
    ObeliskV6.Analysis.LadderExponentTwo.face (j + 1) (ObeliskV6.Analysis.LadderExponentTwo.stair f j g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.face_stair_succ

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.face_zero_stair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.face_zero_stair

/--
info: ObeliskV6.Analysis.LadderExponentTwo.face_zero_stair.{u_1} {G : Type u_1} (f : G → G) (g : ℕ → G) :
  ObeliskV6.Analysis.LadderExponentTwo.face 0 (ObeliskV6.Analysis.LadderExponentTwo.stair f 0 g) = g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.face_zero_stair

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.neg_one_pow_mul_pow' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.neg_one_pow_mul_pow

/--
info: ObeliskV6.Analysis.LadderExponentTwo.neg_one_pow_mul_pow.{u_2} {A : Type u_2} [CommRing A] (j : ℕ) (x : A) :
  (-1) ^ j * ((-1) ^ j * x) = x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.neg_one_pow_mul_pow

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.neg_one_pow_mul_pow_succ' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.neg_one_pow_mul_pow_succ

/--
info: ObeliskV6.Analysis.LadderExponentTwo.neg_one_pow_mul_pow_succ.{u_2} {A : Type u_2} [CommRing A] (j : ℕ) (x : A) :
  (-1) ^ j * ((-1) ^ (j + 1) * x) = -x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.neg_one_pow_mul_pow_succ

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.sum_range_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.sum_range_split

/--
info: ObeliskV6.Analysis.LadderExponentTwo.sum_range_split.{u_2} {A : Type u_2} [CommRing A] (a : ℕ → A) {j n : ℕ}
  (h : j + 2 ≤ n) :
  ∑ i ∈ Finset.range n, a i = ∑ i ∈ Finset.range j, a i + a j + a (j + 1) + ∑ i ∈ Finset.Ico (j + 2) n, a i
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.sum_range_split

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.homotopy

/--
info: ObeliskV6.Analysis.LadderExponentTwo.homotopy.{u_1, u_2} {G : Type u_1} {A : Type u_2} [CommRing A] (f : G → G) (q : ℕ)
  (F : (ℕ → G) → A) (g : ℕ → G) :
  ObeliskV6.Analysis.LadderExponentTwo.hd q (ObeliskV6.Analysis.LadderExponentTwo.prism f q F) g +
      ObeliskV6.Analysis.LadderExponentTwo.prism f (q + 1) (ObeliskV6.Analysis.LadderExponentTwo.hd (q + 1) F) g =
    F g - F (ObeliskV6.Analysis.LadderExponentTwo.face (q + 2) (ObeliskV6.Analysis.LadderExponentTwo.stair f (q + 1) g))
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.homotopy

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.Local.{u_1, u_2} : {G : Type u_1} →
  {A : Type u_2} → ℕ → ((ℕ → G) → A) → Prop :=
fun {G : Type u_1} {A : Type u_2} (d : ℕ) (F : (ℕ → G) → A) => ∀ (g g' : ℕ → G), (∀ k ≤ d, g k = g' k) → F g = F g'
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.Local

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.Invariant.{u_1, u_2} : {G : Type u_1} →
  [AddCommGroup G] → {A : Type u_2} → ((ℕ → G) → A) → Prop :=
fun {G : Type u_1} [AddCommGroup G] {A : Type u_2} (F : (ℕ → G) → A) =>
  ∀ (t : G) (g : ℕ → G), (F fun (k : ℕ) => t + g k) = F g
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.Invariant

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.local_prism' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.local_prism

/--
info: ObeliskV6.Analysis.LadderExponentTwo.local_prism.{u_1, u_2} {G : Type u_1} {A : Type u_2} [CommRing A] (f : G → G)
  {q : ℕ} {F : (ℕ → G) → A} (hF : ObeliskV6.Analysis.LadderExponentTwo.Local (q + 1) F) :
  ObeliskV6.Analysis.LadderExponentTwo.Local q (ObeliskV6.Analysis.LadderExponentTwo.prism f q F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.local_prism

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.diffs.{u_1} : {G : Type u_1} →
  [AddCommGroup G] → (d : ℕ) → (ℕ → G) → Fin d → G :=
fun {G : Type u_1} [AddCommGroup G] (d : ℕ) (g : ℕ → G) (i : Fin d) => g ((↑i : ℕ) + 1) - g (↑i : ℕ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.diffs

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.homog.{u_1, u_2} : {G : Type u_1} →
  [AddCommGroup G] → {A : Type u_2} → {d : ℕ} → ((Fin d → G) → A) → (ℕ → G) → A :=
fun {G : Type u_1} [AddCommGroup G] {A : Type u_2} {d : ℕ} (b : (Fin d → G) → A) (g : ℕ → G) =>
  b (ObeliskV6.Analysis.LadderExponentTwo.diffs d g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.homog

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.psum.{u_1} : {G : Type u_1} →
  [AddCommGroup G] → {d : ℕ} → (Fin d → G) → ℕ → G :=
fun {G : Type u_1} [AddCommGroup G] {d : ℕ} (x : Fin d → G) (k : ℕ) =>
  ∑ i ∈ Finset.range k, if h : i < d then x ⟨i, h⟩ else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.psum

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.inhom.{u_1, u_2} : {G : Type u_1} →
  [AddCommGroup G] → {A : Type u_2} → (d : ℕ) → ((ℕ → G) → A) → (Fin d → G) → A :=
fun {G : Type u_1} [AddCommGroup G] {A : Type u_2} (d : ℕ) (B : (ℕ → G) → A) (x : Fin d → G) =>
  B (ObeliskV6.Analysis.LadderExponentTwo.psum x)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.inhom

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.local_homog' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.local_homog

/--
info: ObeliskV6.Analysis.LadderExponentTwo.local_homog.{u_1, u_2} {G : Type u_1} [AddCommGroup G] {A : Type u_2} {d : ℕ}
  (b : (Fin d → G) → A) : ObeliskV6.Analysis.LadderExponentTwo.Local d (ObeliskV6.Analysis.LadderExponentTwo.homog b)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.local_homog

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.invariant_homog' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.invariant_homog

/--
info: ObeliskV6.Analysis.LadderExponentTwo.invariant_homog.{u_1, u_2} {G : Type u_1} [AddCommGroup G] {A : Type u_2} {d : ℕ}
  (b : (Fin d → G) → A) : ObeliskV6.Analysis.LadderExponentTwo.Invariant (ObeliskV6.Analysis.LadderExponentTwo.homog b)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.invariant_homog

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.diffs_psum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.diffs_psum

/--
info: ObeliskV6.Analysis.LadderExponentTwo.diffs_psum.{u_1} {G : Type u_1} [AddCommGroup G] {d : ℕ} (x : Fin d → G) :
  ObeliskV6.Analysis.LadderExponentTwo.diffs d (ObeliskV6.Analysis.LadderExponentTwo.psum x) = x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.diffs_psum

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.psum_diffs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.psum_diffs

/--
info: ObeliskV6.Analysis.LadderExponentTwo.psum_diffs.{u_1} {G : Type u_1} [AddCommGroup G] {d : ℕ} (g : ℕ → G) (k : ℕ) :
  ObeliskV6.Analysis.LadderExponentTwo.psum (ObeliskV6.Analysis.LadderExponentTwo.diffs d g) k = g (min k d) - g 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.psum_diffs

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.homog_inhom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.homog_inhom

/--
info: ObeliskV6.Analysis.LadderExponentTwo.homog_inhom.{u_1, u_2} {G : Type u_1} [AddCommGroup G] {A : Type u_2} {d : ℕ}
  {B : (ℕ → G) → A} (hl : ObeliskV6.Analysis.LadderExponentTwo.Local d B)
  (hi : ObeliskV6.Analysis.LadderExponentTwo.Invariant B) (g : ℕ → G) :
  ObeliskV6.Analysis.LadderExponentTwo.homog (ObeliskV6.Analysis.LadderExponentTwo.inhom d B) g = B g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.homog_inhom

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.dG.{u_1, u_2} : {G : Type u_1} →
  [AddCommGroup G] → {A : Type u_2} → [CommRing A] → {d : ℕ} → ((Fin d → G) → A) → (Fin (d + 1) → G) → A :=
fun {G : Type u_1} [AddCommGroup G] {A : Type u_2} [CommRing A] {d : ℕ} (b : (Fin d → G) → A) (g : Fin (d + 1) → G) =>
  (b fun (i : Fin d) => g i.succ) +
    ∑ j : Fin (d + 1), (-1) ^ ((↑j : ℕ) + 1) * b (j.contractNth (fun (x1 x2 : G) => x1 + x2) g)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.dG

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.diffs_face_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.diffs_face_zero

/--
info: ObeliskV6.Analysis.LadderExponentTwo.diffs_face_zero.{u_1} {G : Type u_1} [AddCommGroup G] {d : ℕ} (g : ℕ → G) :
  ObeliskV6.Analysis.LadderExponentTwo.diffs d (ObeliskV6.Analysis.LadderExponentTwo.face 0 g) = fun (i : Fin d) =>
    ObeliskV6.Analysis.LadderExponentTwo.diffs (d + 1) g i.succ
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.diffs_face_zero

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.diffs_face_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.diffs_face_succ

/--
info: ObeliskV6.Analysis.LadderExponentTwo.diffs_face_succ.{u_1} {G : Type u_1} [AddCommGroup G] {d : ℕ} (g : ℕ → G)
  (j : Fin (d + 1)) :
  ObeliskV6.Analysis.LadderExponentTwo.diffs d (ObeliskV6.Analysis.LadderExponentTwo.face ((↑j : ℕ) + 1) g) =
    j.contractNth (fun (x1 x2 : G) => x1 + x2) (ObeliskV6.Analysis.LadderExponentTwo.diffs (d + 1) g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.diffs_face_succ

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.homog_dG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.homog_dG

/--
info: ObeliskV6.Analysis.LadderExponentTwo.homog_dG.{u_1, u_2} {G : Type u_1} [AddCommGroup G] {A : Type u_2} [CommRing A]
  {d : ℕ} (b : (Fin d → G) → A) (g : ℕ → G) :
  ObeliskV6.Analysis.LadderExponentTwo.homog (ObeliskV6.Analysis.LadderExponentTwo.dG b) g =
    ObeliskV6.Analysis.LadderExponentTwo.hd d (ObeliskV6.Analysis.LadderExponentTwo.homog b) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.homog_dG

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.face_add' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.face_add

/--
info: ObeliskV6.Analysis.LadderExponentTwo.face_add.{u_1} {G : Type u_1} [AddCommGroup G] (t : G) (i : ℕ) (g : ℕ → G) :
  (ObeliskV6.Analysis.LadderExponentTwo.face i fun (k : ℕ) => t + g k) = fun (k : ℕ) =>
    t + ObeliskV6.Analysis.LadderExponentTwo.face i g k
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.face_add

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.dropFirst : {m : ℕ} →
  ObeliskV6.Analysis.LadderBound.V (m + 1) →+ ObeliskV6.Analysis.LadderBound.V m :=
fun {m : ℕ} => { toFun := Fin.tail, map_zero' := ⋯, map_add' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.dropFirst

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.zeroFirst : {m : ℕ} →
  ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V (m + 1) :=
fun {m : ℕ} => { toFun := fun (x : ObeliskV6.Analysis.LadderBound.V m) => Fin.cons 0 x, map_zero' := ⋯, map_add' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.zeroFirst

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.killFirst : {m : ℕ} →
  ObeliskV6.Analysis.LadderBound.V (m + 1) →+ ObeliskV6.Analysis.LadderBound.V (m + 1) :=
fun {m : ℕ} => ObeliskV6.Analysis.LadderExponentTwo.zeroFirst.comp ObeliskV6.Analysis.LadderExponentTwo.dropFirst
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.killFirst

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.e0 : {m : ℕ} → ObeliskV6.Analysis.LadderBound.V (m + 1) :=
fun {m : ℕ} => Fin.cons 1 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.e0

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.killFirst_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.killFirst_apply_zero

/--
info: ObeliskV6.Analysis.LadderExponentTwo.killFirst_apply_zero {m : ℕ} (s : ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
        ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
      s 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.killFirst_apply_zero

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.killFirst_apply_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.killFirst_apply_succ

/--
info: ObeliskV6.Analysis.LadderExponentTwo.killFirst_apply_succ {m : ℕ} (s : ObeliskV6.Analysis.LadderBound.V (m + 1))
  (i : Fin m) :
  (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
        ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
      s i.succ =
    s i.succ
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.killFirst_apply_succ

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.killFirst_killFirst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.killFirst_killFirst

/--
info: ObeliskV6.Analysis.LadderExponentTwo.killFirst_killFirst {m : ℕ} (s : ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
        ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
      ((ObeliskV6.Analysis.LadderExponentTwo.killFirst :
          ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
        s) =
    (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
        ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
      s
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.killFirst_killFirst

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.killFirst_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.killFirst_e0

/--
info: ObeliskV6.Analysis.LadderExponentTwo.killFirst_e0 {m : ℕ} :
  (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
        ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
      ObeliskV6.Analysis.LadderExponentTwo.e0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.killFirst_e0

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.e0_add_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.e0_add_e0

/--
info: ObeliskV6.Analysis.LadderExponentTwo.e0_add_e0 {m : ℕ} :
  ObeliskV6.Analysis.LadderExponentTwo.e0 + ObeliskV6.Analysis.LadderExponentTwo.e0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.e0_add_e0

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.split_elem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.split_elem

/--
info: ObeliskV6.Analysis.LadderExponentTwo.split_elem {m : ℕ} (s : ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  s =
      (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
          ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
        s ∨
    s =
      ObeliskV6.Analysis.LadderExponentTwo.e0 +
        (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
            ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
          s
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.split_elem

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.HInvariant : {m : ℕ} →
  ((ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ) → Prop :=
fun {m : ℕ} (B : (ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ) =>
  ∀ (h : ObeliskV6.Analysis.LadderBound.V (m + 1)),
    (ObeliskV6.Analysis.LadderExponentTwo.killFirst :
            ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
          h =
        h →
      ∀ (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)), (B fun (k : ℕ) => h + g k) = B g
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.HInvariant

/--
info: def ObeliskV6.Analysis.LadderExponentTwo.tr : {m : ℕ} →
  ((ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ) → (ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ :=
fun {m : ℕ} (B : (ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ)
    (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) =>
  B g + B fun (k : ℕ) => ObeliskV6.Analysis.LadderExponentTwo.e0 + g k
-/
#guard_msgs in
#print ObeliskV6.Analysis.LadderExponentTwo.tr

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.invariant_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.invariant_tr

/--
info: ObeliskV6.Analysis.LadderExponentTwo.invariant_tr {m : ℕ} {B : (ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ}
  (hB : ObeliskV6.Analysis.LadderExponentTwo.HInvariant B) :
  ObeliskV6.Analysis.LadderExponentTwo.Invariant (ObeliskV6.Analysis.LadderExponentTwo.tr B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.invariant_tr

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.tr_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.tr_of_invariant

/--
info: ObeliskV6.Analysis.LadderExponentTwo.tr_of_invariant {m : ℕ} {F : (ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ}
  (hF : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  ObeliskV6.Analysis.LadderExponentTwo.tr F g = 2 * F g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.tr_of_invariant

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.local_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.local_tr

/--
info: ObeliskV6.Analysis.LadderExponentTwo.local_tr {m q : ℕ} {B : (ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ}
  (hB : ObeliskV6.Analysis.LadderExponentTwo.Local q B) :
  ObeliskV6.Analysis.LadderExponentTwo.Local q (ObeliskV6.Analysis.LadderExponentTwo.tr B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.local_tr

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.hd_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.hd_tr

/--
info: ObeliskV6.Analysis.LadderExponentTwo.hd_tr {m : ℕ} (q : ℕ) (B : (ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ)
  (g : ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) :
  ObeliskV6.Analysis.LadderExponentTwo.hd q (ObeliskV6.Analysis.LadderExponentTwo.tr B) g =
    ObeliskV6.Analysis.LadderExponentTwo.tr (ObeliskV6.Analysis.LadderExponentTwo.hd q B) g
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.hd_tr

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.stair_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.stair_add

/--
info: ObeliskV6.Analysis.LadderExponentTwo.stair_add {m : ℕ} {h : ObeliskV6.Analysis.LadderBound.V (m + 1)}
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
#check ObeliskV6.Analysis.LadderExponentTwo.stair_add

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.hInvariant_prism' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.hInvariant_prism

/--
info: ObeliskV6.Analysis.LadderExponentTwo.hInvariant_prism {m q : ℕ} {F : (ℕ → ObeliskV6.Analysis.LadderBound.V (m + 1)) → ℤ}
  (hF : ObeliskV6.Analysis.LadderExponentTwo.Invariant F) :
  ObeliskV6.Analysis.LadderExponentTwo.HInvariant
    (ObeliskV6.Analysis.LadderExponentTwo.prism
      (⇑ObeliskV6.Analysis.LadderExponentTwo.killFirst :
        ObeliskV6.Analysis.LadderBound.V (m + 1) → ObeliskV6.Analysis.LadderBound.V (m + 1))
      q F)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.hInvariant_prism

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.dZ_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.dZ_pull

/--
info: ObeliskV6.Analysis.LadderExponentTwo.dZ_pull {m n d : ℕ}
  (φ : ObeliskV6.Analysis.LadderBound.V m →+ ObeliskV6.Analysis.LadderBound.V n)
  (z : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ) (g : Fin (d + 1) → ObeliskV6.Analysis.LadderBound.V m) :
  ObeliskV6.Analysis.LadderBound.dZ
      (fun (x : Fin d → ObeliskV6.Analysis.LadderBound.V m) =>
        z ((⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) ∘ x))
      g =
    ObeliskV6.Analysis.LadderBound.dZ z
      ((⇑φ : ObeliskV6.Analysis.LadderBound.V m → ObeliskV6.Analysis.LadderBound.V n) ∘ g)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.dZ_pull

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.dZ_eq_dG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.dZ_eq_dG

/--
info: ObeliskV6.Analysis.LadderExponentTwo.dZ_eq_dG {n d : ℕ} (b : (Fin d → ObeliskV6.Analysis.LadderBound.V n) → ℤ) :
  ObeliskV6.Analysis.LadderBound.dZ b = ObeliskV6.Analysis.LadderExponentTwo.dG b
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.dZ_eq_dG

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.exists_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.exists_two_mul

/--
info: ObeliskV6.Analysis.LadderExponentTwo.exists_two_mul (m q : ℕ)
  (z : (Fin (q + 1) → ObeliskV6.Analysis.LadderBound.V m) → ℤ)
  (hz : ObeliskV6.Analysis.LadderBoundDischarge.CocycleZ z) :
  ∃ (c : (Fin q → ObeliskV6.Analysis.LadderBound.V m) → ℤ),
    ∀ (x : Fin (q + 1) → ObeliskV6.Analysis.LadderBound.V m), 2 * z x = ObeliskV6.Analysis.LadderBound.dZ c x
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.exists_two_mul

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.integralExponentTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.integralExponentTwo

/--
info: ObeliskV6.Analysis.LadderExponentTwo.integralExponentTwo : ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.integralExponentTwo

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.bocksteinExponentTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.bocksteinExponentTwo

/--
info: ObeliskV6.Analysis.LadderExponentTwo.bocksteinExponentTwo : ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.bocksteinExponentTwo

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.ladder_bound_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.ladder_bound_q

/--
info: ObeliskV6.Analysis.LadderExponentTwo.ladder_bound_q {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {n d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  2 ^ n - 2 ≤ d + 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.ladder_bound_q

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.ladder_reading_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.ladder_reading_q

/--
info: ObeliskV6.Analysis.LadderExponentTwo.ladder_reading_q {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {n d : ℕ} (hd : d + 1 = 2 ^ n - 2)
  {f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) = ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.ladder_reading_q

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.ladder_unique_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.ladder_unique_q

/--
info: ObeliskV6.Analysis.LadderExponentTwo.ladder_unique_q {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {n d : ℕ} (hd : d + 1 = 2 ^ n - 2)
  {f f' : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f)
  (hf' : ObeliskV6.Analysis.LadderBound.CocycleQ f') (hvan' : ObeliskV6.Analysis.LadderBound.VanishesOnProper f')
  (hnz' : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f') : ObeliskV6.Analysis.LadderBound.CoboundaryQ (f - f')
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.ladder_unique_q

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.ladder_exists_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.ladder_exists_q

/--
info: ObeliskV6.Analysis.LadderExponentTwo.ladder_exists_q {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) (hS : ObeliskV6.Analysis.LadderBound.SqOneImage Θ) {n d : ℕ}
  (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
  ∃ (f : ObeliskV6.Analysis.LadderBound.QCochain n (d + 1)),
    ObeliskV6.Analysis.LadderBound.CocycleQ f ∧
      ObeliskV6.Analysis.LadderBound.VanishesOnProper f ∧
        ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f ∧
          Θ n (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) = ObeliskV6.Analysis.LadderBound.L n
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.ladder_exists_q

/--
info: 'ObeliskV6.Analysis.LadderExponentTwo.ladder_three_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LadderExponentTwo.ladder_three_q

/--
info: ObeliskV6.Analysis.LadderExponentTwo.ladder_three_q {Θ : ObeliskV6.Analysis.LadderBound.Reading}
  (hQ : ObeliskV6.Analysis.LadderBound.QuillenPolynomial Θ) {d : ℕ}
  {f : ObeliskV6.Analysis.LadderBound.QCochain 3 (d + 1)} (hf : ObeliskV6.Analysis.LadderBound.CocycleQ f)
  (hvan : ObeliskV6.Analysis.LadderBound.VanishesOnProper f) (hnz : ¬ObeliskV6.Analysis.LadderBound.CoboundaryQ f) :
  6 ≤ d + 1 ∧
    (d + 1 = 6 →
      Θ 3 (d + 2) (ObeliskV6.Analysis.LadderBound.bock f) =
        (ObeliskV6.Analysis.LadderBound.Sq1 3 : ObeliskV6.Analysis.LadderBound.R 3 → ObeliskV6.Analysis.LadderBound.R 3)
          ObeliskV6.Analysis.LadderBound.y3)
-/
#guard_msgs in
#check ObeliskV6.Analysis.LadderExponentTwo.ladder_three_q
