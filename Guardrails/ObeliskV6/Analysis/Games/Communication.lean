import ObeliskV6.Analysis.Games.Communication

/-! # Guard entries for `ObeliskV6.Analysis.Games.Communication`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.Communication — `ObeliskV6/Analysis/Games/Communication.lean` -/

/--
info: def ObeliskV6.Analysis.Games.Communication.send.{u_1, u_2, u_3} : {A : Type u_1} →
  {B : Type u_2} → {M : Type u_3} → [DecidableEq M] → (A → M) → (A × B → ℝ) → A × B × M → ℝ :=
fun {A : Type u_1} {B : Type u_2} {M : Type u_3} [DecidableEq M] (f : A → M) (P : A × B → ℝ) (z : A × B × M) =>
  if f z.1 = z.2.2 then P (z.1, z.2.1) else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Communication.send

/--
info: def ObeliskV6.Analysis.Games.Communication.Q.{u_1, u_2, u_3} : {A : Type u_1} →
  {B : Type u_2} → {M : Type u_3} → [Fintype A] → [DecidableEq M] → (A → M) → (A × B → ℝ) → B → M → ℝ :=
fun {A : Type u_1} {B : Type u_2} {M : Type u_3} [Fintype A] [DecidableEq M] (f : A → M) (P : A × B → ℝ) (b : B)
    (m : M) =>
  ∑ a : A, if f a = m then P (a, b) else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Communication.Q

/--
info: 'ObeliskV6.Analysis.Games.Communication.sum_send' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.sum_send

/--
info: ObeliskV6.Analysis.Games.Communication.sum_send.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3} [Fintype A]
  [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) (P : A × B → ℝ) (h : A × B × M → ℝ) :
  ∑ z : A × B × M, ObeliskV6.Analysis.Games.Communication.send f P z * h z = ∑ z : A × B, P z * h (z.1, z.2, f z.1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.sum_send

/--
info: 'ObeliskV6.Analysis.Games.Communication.rowTot_send' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.rowTot_send

/--
info: ObeliskV6.Analysis.Games.Communication.rowTot_send.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3}
  [Fintype A] [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) (P : A × B → ℝ) (a : A) :
  ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.Communication.send f P) a =
    ObeliskV6.Analysis.Information.Shannon.rowTot P a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.rowTot_send

/--
info: 'ObeliskV6.Analysis.Games.Communication.colTot_send' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.colTot_send

/--
info: ObeliskV6.Analysis.Games.Communication.colTot_send.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3}
  [Fintype A] [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) (P : A × B → ℝ) (b : B) (m : M) :
  ObeliskV6.Analysis.Information.Shannon.colTot (ObeliskV6.Analysis.Games.Communication.send f P) (b, m) =
    ObeliskV6.Analysis.Games.Communication.Q f P b m
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.colTot_send

/--
info: 'ObeliskV6.Analysis.Games.Communication.grand_send' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.grand_send

/--
info: ObeliskV6.Analysis.Games.Communication.grand_send.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3}
  [Fintype A] [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) (P : A × B → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.grand (ObeliskV6.Analysis.Games.Communication.send f P) =
    ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.grand_send

/--
info: 'ObeliskV6.Analysis.Games.Communication.sum_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.sum_Q

/--
info: ObeliskV6.Analysis.Games.Communication.sum_Q.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3} [Fintype A]
  [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) (P : A × B → ℝ) (b : B) :
  ∑ m : M, ObeliskV6.Analysis.Games.Communication.Q f P b m = ObeliskV6.Analysis.Information.Shannon.colTot P b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.sum_Q

/--
info: 'ObeliskV6.Analysis.Games.Communication.le_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.le_Q

/--
info: ObeliskV6.Analysis.Games.Communication.le_Q.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3} [Fintype A]
  [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) {P : A × B → ℝ} (hP : ∀ (z : A × B), 0 ≤ P z) (a : A) (b : B) :
  P (a, b) ≤ ObeliskV6.Analysis.Games.Communication.Q f P b (f a)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.le_Q

/--
info: 'ObeliskV6.Analysis.Games.Communication.Q_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.Q_nonneg

/--
info: ObeliskV6.Analysis.Games.Communication.Q_nonneg.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3} [Fintype A]
  [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) {P : A × B → ℝ} (hP : ∀ (z : A × B), 0 ≤ P z) (b : B) (m : M) :
  0 ≤ ObeliskV6.Analysis.Games.Communication.Q f P b m
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.Q_nonneg

/--
info: def ObeliskV6.Analysis.Games.Communication.condMsg.{u_1, u_2, u_3} : {A : Type u_1} →
  {B : Type u_2} →
    {M : Type u_3} → [Fintype A] → [Fintype B] → [Fintype M] → [DecidableEq M] → (A → M) → (A × B → ℝ) → ℝ :=
fun {A : Type u_1} {B : Type u_2} {M : Type u_3} [Fintype A] [Fintype B] [Fintype M] [DecidableEq M] (f : A → M)
    (P : A × B → ℝ) =>
  ∑ b : B,
    ∑ m : M,
      ObeliskV6.Analysis.Games.Communication.Q f P b m *
        Real.log (ObeliskV6.Analysis.Information.Shannon.colTot P b / ObeliskV6.Analysis.Games.Communication.Q f P b m)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Communication.condMsg

/--
info: 'ObeliskV6.Analysis.Games.Communication.send_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.send_gain

/--
info: ObeliskV6.Analysis.Games.Communication.send_gain.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3}
  [Fintype A] [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) {P : A × B → ℝ} (hP : ∀ (z : A × B), 0 ≤ P z) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Games.Communication.send f P) =
    ObeliskV6.Analysis.Information.Shannon.sharedInfo P + ObeliskV6.Analysis.Games.Communication.condMsg f P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.send_gain

/--
info: 'ObeliskV6.Analysis.Games.Communication.condMsg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.condMsg_le

/--
info: ObeliskV6.Analysis.Games.Communication.condMsg_le.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3}
  [Fintype A] [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) {P : A × B → ℝ} (hP : ∀ (z : A × B), 0 ≤ P z)
  (hg : ObeliskV6.Analysis.Information.Shannon.grand P = 1) :
  ObeliskV6.Analysis.Games.Communication.condMsg f P ≤ Real.log (↑(Fintype.card M) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.condMsg_le

/--
info: 'ObeliskV6.Analysis.Games.Communication.send_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.send_le

/--
info: ObeliskV6.Analysis.Games.Communication.send_le.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3} [Fintype A]
  [Fintype B] [Fintype M] [DecidableEq M] (f : A → M) {P : A × B → ℝ} (hP : ∀ (z : A × B), 0 ≤ P z)
  (hg : ObeliskV6.Analysis.Information.Shannon.grand P = 1) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Games.Communication.send f P) ≤
    ObeliskV6.Analysis.Information.Shannon.sharedInfo P + Real.log (↑(Fintype.card M) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.send_le

/--
info: def ObeliskV6.Analysis.Games.Communication.swapL.{u_1, u_2} : {A : Type u_1} →
  {B : Type u_2} → (A × B → ℝ) → B × A → ℝ :=
fun {A : Type u_1} {B : Type u_2} (P : A × B → ℝ) (z : B × A) => P (z.2, z.1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Communication.swapL

/--
info: 'ObeliskV6.Analysis.Games.Communication.grand_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.grand_swap

/--
info: ObeliskV6.Analysis.Games.Communication.grand_swap.{u_1, u_2} {A : Type u_1} {B : Type u_2} [Fintype A] [Fintype B]
  (P : A × B → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.grand (ObeliskV6.Analysis.Games.Communication.swapL P) =
    ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.grand_swap

/--
info: 'ObeliskV6.Analysis.Games.Communication.swap_sharedInfo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.swap_sharedInfo

/--
info: ObeliskV6.Analysis.Games.Communication.swap_sharedInfo.{u_1, u_2} {A : Type u_1} {B : Type u_2} [Fintype A] [Fintype B]
  (P : A × B → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Games.Communication.swapL P) =
    ObeliskV6.Analysis.Information.Shannon.sharedInfo P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.swap_sharedInfo

/--
info: def ObeliskV6.Analysis.Games.Communication.reply.{u_1, u_2, u_3} : {A : Type u_1} →
  {B : Type u_2} → {M : Type u_3} → [DecidableEq M] → (B → M) → (A × B → ℝ) → (A × M) × B → ℝ :=
fun {A : Type u_1} {B : Type u_2} {M : Type u_3} [DecidableEq M] (g : B → M) (P : A × B → ℝ) =>
  ObeliskV6.Analysis.Games.Communication.swapL
    (ObeliskV6.Analysis.Games.Communication.send g (ObeliskV6.Analysis.Games.Communication.swapL P))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Communication.reply

/--
info: 'ObeliskV6.Analysis.Games.Communication.reply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.reply_le

/--
info: ObeliskV6.Analysis.Games.Communication.reply_le.{u_1, u_2, u_3} {A : Type u_1} {B : Type u_2} {M : Type u_3} [Fintype A]
  [Fintype B] [Fintype M] [DecidableEq M] (g : B → M) {P : A × B → ℝ} (hP : ∀ (z : A × B), 0 ≤ P z)
  (hg : ObeliskV6.Analysis.Information.Shannon.grand P = 1) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Games.Communication.reply g P) ≤
    ObeliskV6.Analysis.Information.Shannon.sharedInfo P + Real.log (↑(Fintype.card M) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.reply_le

/--
info: structure ObeliskV6.Analysis.Games.Communication.Stage : Type 1
number of parameters: 0
fields:
  ObeliskV6.Analysis.Games.Communication.Stage.A : Type
  ObeliskV6.Analysis.Games.Communication.Stage.B : Type
  ObeliskV6.Analysis.Games.Communication.Stage.fA : Fintype self.A
  ObeliskV6.Analysis.Games.Communication.Stage.fB : Fintype self.B
  ObeliskV6.Analysis.Games.Communication.Stage.P : self.A × self.B → ℝ
constructor:
  ObeliskV6.Analysis.Games.Communication.Stage.mk (A B : Type) [fA : Fintype A] [fB : Fintype B] (P : A × B → ℝ) :
    ObeliskV6.Analysis.Games.Communication.Stage
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Communication.Stage

/--
info: inductive ObeliskV6.Analysis.Games.Communication.Reach : ObeliskV6.Analysis.Games.Communication.Stage →
  ObeliskV6.Analysis.Games.Communication.Stage → ℕ → Prop
number of parameters: 1
constructors:
ObeliskV6.Analysis.Games.Communication.Reach.refl : ∀ (s : ObeliskV6.Analysis.Games.Communication.Stage),
  ObeliskV6.Analysis.Games.Communication.Reach s s 0
ObeliskV6.Analysis.Games.Communication.Reach.alice : ∀ {s t : ObeliskV6.Analysis.Games.Communication.Stage} {c : ℕ},
  ObeliskV6.Analysis.Games.Communication.Reach s t c →
    ∀ (f : t.A → Bool),
      ObeliskV6.Analysis.Games.Communication.Reach s
        { A := t.A, B := t.B × Bool, fA := t.fA, fB := instFintypeProd t.B Bool,
          P := ObeliskV6.Analysis.Games.Communication.send f t.P }
        (c + 1)
ObeliskV6.Analysis.Games.Communication.Reach.bob : ∀ {s t : ObeliskV6.Analysis.Games.Communication.Stage} {c : ℕ},
  ObeliskV6.Analysis.Games.Communication.Reach s t c →
    ∀ (g : t.B → Bool),
      ObeliskV6.Analysis.Games.Communication.Reach s
        { A := t.A × Bool, B := t.B, fA := instFintypeProd t.A Bool, fB := t.fB,
          P := ObeliskV6.Analysis.Games.Communication.reply g t.P }
        (c + 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Communication.Reach

/--
info: 'ObeliskV6.Analysis.Games.Communication.reach_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.reach_law

/--
info: ObeliskV6.Analysis.Games.Communication.reach_law {s t : ObeliskV6.Analysis.Games.Communication.Stage} {c : ℕ}
  (h : ObeliskV6.Analysis.Games.Communication.Reach s t c) (hP : ∀ (z : s.A × s.B), 0 ≤ s.P z)
  (hg : ObeliskV6.Analysis.Information.Shannon.grand s.P = 1) :
  (∀ (z : t.A × t.B), 0 ≤ t.P z) ∧ ObeliskV6.Analysis.Information.Shannon.grand t.P = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.reach_law

/--
info: 'ObeliskV6.Analysis.Games.Communication.protocol_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.protocol_le

/--
info: ObeliskV6.Analysis.Games.Communication.protocol_le {s t : ObeliskV6.Analysis.Games.Communication.Stage} {c : ℕ}
  (h : ObeliskV6.Analysis.Games.Communication.Reach s t c) (hP : ∀ (z : s.A × s.B), 0 ≤ s.P z)
  (hg : ObeliskV6.Analysis.Information.Shannon.grand s.P = 1) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo t.P ≤
    ObeliskV6.Analysis.Information.Shannon.sharedInfo s.P + (↑c : ℝ) * Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.protocol_le

/--
info: def ObeliskV6.Analysis.Games.Communication.fair : Bool × Bool → ℝ :=
fun (x : Bool × Bool) => 1 / 4
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Communication.fair

/--
info: 'ObeliskV6.Analysis.Games.Communication.bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Communication.bound_sharp

/--
info: ObeliskV6.Analysis.Games.Communication.bound_sharp :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo ObeliskV6.Analysis.Games.Communication.fair = 0 ∧
    ObeliskV6.Analysis.Information.Shannon.sharedInfo
        (ObeliskV6.Analysis.Games.Communication.send id ObeliskV6.Analysis.Games.Communication.fair) =
      Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Communication.bound_sharp
