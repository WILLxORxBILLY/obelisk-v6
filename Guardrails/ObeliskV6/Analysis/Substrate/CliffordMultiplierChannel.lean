import ObeliskV6.Analysis.Substrate.CliffordMultiplierChannel

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordMultiplierChannel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordMultiplierChannel — `ObeliskV6/Analysis/Substrate/CliffordMultiplierChannel.lean` -/

/--
info: 'Obelisk.Substrate.CliffordSign.tr_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_sum

/--
info: Obelisk.Substrate.CliffordSign.tr_sum.{u, u_1} {ι : Type u} [Fintype ι] [DecidableEq ι] {α : Type u_1} (s : Finset α)
  (f : α → Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (∑ x ∈ s, f x) = ∑ x ∈ s, Obelisk.Substrate.CliffordCarrier.tr (f x)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_sum

/--
info: 'Obelisk.Substrate.CliffordSign.tr_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_neg

/--
info: Obelisk.Substrate.CliffordSign.tr_neg.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (-A) = -Obelisk.Substrate.CliffordCarrier.tr A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_neg

/--
info: 'Obelisk.Substrate.CliffordSign.word_mul_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_mul_conjTranspose

/--
info: Obelisk.Substrate.CliffordSign.word_mul_conjTranspose.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (K : Fin d → Obelisk.Substrate.CliffordCarrier.Mat ι) (hh : ∀ (i : Fin d), Matrix.conjTranspose (K i) = K i)
  (hsq : ∀ (i : Fin d), K i * K i = 1) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.word K a * Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.word K a) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_mul_conjTranspose

/--
info: def Obelisk.Substrate.CliffordSign.WordTraceless.{u} : {ι : Type u} →
  [inst : Fintype ι] → [inst_1 : DecidableEq ι] → {d : ℕ} → Obelisk.Substrate.CliffordCarrier.BalancedData d ι → Prop :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) =>
  ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
    a ≠ Obelisk.Substrate.CliffordSign.zeroMask d →
      Matrix.trace (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen F) a) = 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.WordTraceless

/--
info: 'Obelisk.Substrate.CliffordSign.word_doubled_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_doubled_zero

/--
info: Obelisk.Substrate.CliffordSign.word_doubled_zero.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) :
  Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F)
      (Obelisk.Substrate.CliffordSign.zeroMask d) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_doubled_zero

/--
info: 'Obelisk.Substrate.CliffordSign.trace_word_doubled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_word_doubled

/--
info: Obelisk.Substrate.CliffordSign.trace_word_doubled.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (hF : Obelisk.Substrate.CliffordSign.WordTraceless F)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Matrix.trace (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a) =
    if a = Obelisk.Substrate.CliffordSign.zeroMask d then (↑(Fintype.card ι) : ℂ) * (↑(Fintype.card ι) : ℂ) else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_word_doubled

/--
info: 'Obelisk.Substrate.CliffordSign.tr_word_doubled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_word_doubled

/--
info: Obelisk.Substrate.CliffordSign.tr_word_doubled.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (hF : Obelisk.Substrate.CliffordSign.WordTraceless F)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a) =
    if a = Obelisk.Substrate.CliffordSign.zeroMask d then (↑(Fintype.card ι) : ℝ) * (↑(Fintype.card ι) : ℝ) else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_word_doubled

/--
info: 'Obelisk.Substrate.CliffordSign.tr_joint_doubled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_joint_doubled

/--
info: Obelisk.Substrate.CliffordSign.tr_joint_doubled.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (hF : Obelisk.Substrate.CliffordSign.WordTraceless F)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s) =
    (Obelisk.Substrate.CliffordSign.scale d)⁻¹ * ((↑(Fintype.card ι) : ℝ) * (↑(Fintype.card ι) : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_joint_doubled

/--
info: 'Obelisk.Substrate.CliffordSign.word_mul_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_mul_joint

/--
info: Obelisk.Substrate.CliffordSign.word_mul_joint.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (s a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a *
      Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s =
    Obelisk.Substrate.CliffordSign.chi a s •
      Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_mul_joint

/--
info: 'Obelisk.Substrate.CliffordSign.tr_word_mul_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_word_mul_word

/--
info: Obelisk.Substrate.CliffordSign.tr_word_mul_word.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (hF : Obelisk.Substrate.CliffordSign.WordTraceless F)
  (a b : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a *
        Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) b) =
    if a = b then (↑(Fintype.card ι) : ℝ) * (↑(Fintype.card ι) : ℝ) else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_word_mul_word

/--
info: def Obelisk.Substrate.CliffordSign.tableChoi.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            (Obelisk.Substrate.CliffordSign.Mask d → ℝ) → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) =>
  (↑(Fintype.card ι) : ℝ)⁻¹ •
    ∑ a : Obelisk.Substrate.CliffordSign.Mask d,
      c a • Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.tableChoi

/--
info: def Obelisk.Substrate.CliffordSign.tableMap.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            (Obelisk.Substrate.CliffordSign.Mask d → ℝ) → Obelisk.Substrate.CliffordSign.ChannelMap ι :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) =>
  Obelisk.Substrate.CliffordSign.fromChoi (Obelisk.Substrate.CliffordSign.tableChoi D F c)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.tableMap

/--
info: 'Obelisk.Substrate.CliffordSign.tableChoi_eq_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tableChoi_eq_joint

/--
info: Obelisk.Substrate.CliffordSign.tableChoi_eq_joint.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  Obelisk.Substrate.CliffordSign.tableChoi D F c =
    (Obelisk.Substrate.CliffordSign.scale d / (↑(Fintype.card ι) : ℝ)) •
      ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
        Obelisk.Substrate.CliffordSign.inverse c s •
          Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tableChoi_eq_joint

/--
info: 'Obelisk.Substrate.CliffordSign.tableChoi_mul_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tableChoi_mul_joint

/--
info: Obelisk.Substrate.CliffordSign.tableChoi_mul_joint.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.tableChoi D F c *
      Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s =
    (Obelisk.Substrate.CliffordSign.scale d / (↑(Fintype.card ι) : ℝ) * Obelisk.Substrate.CliffordSign.inverse c s) •
      Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tableChoi_mul_joint

/--
info: 'Obelisk.Substrate.CliffordSign.tableChoi_psd_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tableChoi_psd_of_nonneg

/--
info: Obelisk.Substrate.CliffordSign.tableChoi_psd_of_nonneg.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (hc : ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), 0 ≤ Obelisk.Substrate.CliffordSign.inverse c s) :
  Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.tableChoi D F c)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tableChoi_psd_of_nonneg

/--
info: 'Obelisk.Substrate.CliffordSign.card_ne_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.card_ne_zero'

/--
info: Obelisk.Substrate.CliffordSign.card_ne_zero'.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
  (↑(Fintype.card ι) : ℝ) ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.card_ne_zero'

/--
info: 'Obelisk.Substrate.CliffordSign.tr_joint_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tr_joint_pos

/--
info: Obelisk.Substrate.CliffordSign.tr_joint_pos.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  0 <
    Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tr_joint_pos

/--
info: 'Obelisk.Substrate.CliffordSign.inverse_nonneg_of_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.inverse_nonneg_of_psd

/--
info: Obelisk.Substrate.CliffordSign.inverse_nonneg_of_psd.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (h : Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.tableChoi D F c)) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  0 ≤ Obelisk.Substrate.CliffordSign.inverse c s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.inverse_nonneg_of_psd

/--
info: 'Obelisk.Substrate.CliffordSign.tableMap_cp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tableMap_cp_iff

/--
info: Obelisk.Substrate.CliffordSign.tableMap_cp_iff.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  Obelisk.Substrate.CliffordSign.CompletelyPositive (Obelisk.Substrate.CliffordSign.tableMap D F c) ↔
    ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), 0 ≤ Obelisk.Substrate.CliffordSign.inverse c s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tableMap_cp_iff

/--
info: 'Obelisk.Substrate.CliffordSign.ptrOut_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ptrOut_one

/--
info: Obelisk.Substrate.CliffordSign.ptrOut_one.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
  (Obelisk.Substrate.CliffordSign.ptrOut :
        Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
      1 =
    (↑(Fintype.card ι) : ℝ) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ptrOut_one

/--
info: 'Obelisk.Substrate.CliffordSign.ptrOut_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ptrOut_word

/--
info: Obelisk.Substrate.CliffordSign.ptrOut_word.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  (Obelisk.Substrate.CliffordSign.ptrOut :
        Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
      (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a) =
    if a = Obelisk.Substrate.CliffordSign.zeroMask d then (↑(Fintype.card ι) : ℝ) • 1 else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ptrOut_word

/--
info: 'Obelisk.Substrate.CliffordSign.ptrOut_tableChoi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ptrOut_tableChoi

/--
info: Obelisk.Substrate.CliffordSign.ptrOut_tableChoi.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  (Obelisk.Substrate.CliffordSign.ptrOut :
        Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
      (Obelisk.Substrate.CliffordSign.tableChoi D F c) =
    c (Obelisk.Substrate.CliffordSign.zeroMask d) • 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ptrOut_tableChoi

/--
info: 'Obelisk.Substrate.CliffordSign.tableMap_tp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tableMap_tp

/--
info: Obelisk.Substrate.CliffordSign.tableMap_tp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (h0 : c (Obelisk.Substrate.CliffordSign.zeroMask d) = 1) :
  Obelisk.Substrate.CliffordSign.TracePreserving (Obelisk.Substrate.CliffordSign.tableMap D F c)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tableMap_tp

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_tableMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_tableMap

/--
info: Obelisk.Substrate.CliffordSign.transfer_tableMap.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.transfer D F (Obelisk.Substrate.CliffordSign.tableMap D F c) a = c a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_tableMap

/--
info: 'Obelisk.Substrate.CliffordSign.tableMap_cptp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tableMap_cptp_iff

/--
info: Obelisk.Substrate.CliffordSign.tableMap_cptp_iff.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  Obelisk.Substrate.CliffordSign.CPTP (Obelisk.Substrate.CliffordSign.tableMap D F c) ↔
    ∃ (μ : Obelisk.Substrate.CliffordSign.Law d),
      ∀ (a : Obelisk.Substrate.CliffordSign.Mask d), Obelisk.Substrate.CliffordSign.moment μ.mass a = c a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tableMap_cptp_iff

/--
info: def Obelisk.Substrate.CliffordSign.multiplierChoi.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            Obelisk.Substrate.CliffordSign.Law d → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (μ : Obelisk.Substrate.CliffordSign.Law d) =>
  (Obelisk.Substrate.CliffordSign.scale d / (↑(Fintype.card ι) : ℝ)) •
    ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
      μ.mass s • Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.multiplierChoi

/--
info: def Obelisk.Substrate.CliffordSign.multiplier.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            Obelisk.Substrate.CliffordSign.Law d → Obelisk.Substrate.CliffordSign.ChannelMap ι :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (μ : Obelisk.Substrate.CliffordSign.Law d) =>
  Obelisk.Substrate.CliffordSign.fromChoi (Obelisk.Substrate.CliffordSign.multiplierChoi D F μ)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.multiplier

/--
info: 'Obelisk.Substrate.CliffordSign.multiplierChoi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplierChoi_eq

/--
info: Obelisk.Substrate.CliffordSign.multiplierChoi_eq.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.multiplierChoi D F μ =
    Obelisk.Substrate.CliffordSign.tableChoi D F (Obelisk.Substrate.CliffordSign.moment μ.mass)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplierChoi_eq

/--
info: 'Obelisk.Substrate.CliffordSign.multiplier_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplier_eq

/--
info: Obelisk.Substrate.CliffordSign.multiplier_eq.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.multiplier D F μ =
    Obelisk.Substrate.CliffordSign.tableMap D F (Obelisk.Substrate.CliffordSign.moment μ.mass)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplier_eq

/--
info: 'Obelisk.Substrate.CliffordSign.multiplierChoi_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplierChoi_psd

/--
info: Obelisk.Substrate.CliffordSign.multiplierChoi_psd.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.multiplierChoi D F μ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplierChoi_psd

/--
info: 'Obelisk.Substrate.CliffordSign.multiplier_cp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplier_cp

/--
info: Obelisk.Substrate.CliffordSign.multiplier_cp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.CompletelyPositive (Obelisk.Substrate.CliffordSign.multiplier D F μ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplier_cp

/--
info: 'Obelisk.Substrate.CliffordSign.ptrOut_multiplierChoi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ptrOut_multiplierChoi

/--
info: Obelisk.Substrate.CliffordSign.ptrOut_multiplierChoi.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (μ : Obelisk.Substrate.CliffordSign.Law d) :
  (Obelisk.Substrate.CliffordSign.ptrOut :
        Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
      (Obelisk.Substrate.CliffordSign.multiplierChoi D F μ) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ptrOut_multiplierChoi

/--
info: 'Obelisk.Substrate.CliffordSign.multiplier_tp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplier_tp

/--
info: Obelisk.Substrate.CliffordSign.multiplier_tp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.TracePreserving (Obelisk.Substrate.CliffordSign.multiplier D F μ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplier_tp

/--
info: 'Obelisk.Substrate.CliffordSign.multiplier_cptp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplier_cptp

/--
info: Obelisk.Substrate.CliffordSign.multiplier_cptp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.CPTP (Obelisk.Substrate.CliffordSign.multiplier D F μ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplier_cptp

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_multiplier

/--
info: Obelisk.Substrate.CliffordSign.transfer_multiplier.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (μ : Obelisk.Substrate.CliffordSign.Law d)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.transfer D F (Obelisk.Substrate.CliffordSign.multiplier D F μ) a =
    Obelisk.Substrate.CliffordSign.moment μ.mass a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_multiplier

/--
info: 'Obelisk.Substrate.CliffordSign.word_doubled_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_doubled_hermitian

/--
info: Obelisk.Substrate.CliffordSign.word_doubled_hermitian.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a) =
    Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.doubled D F) a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_doubled_hermitian

/--
info: 'Obelisk.Substrate.CliffordSign.trace_doubled_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_doubled_pairing

/--
info: Obelisk.Substrate.CliffordSign.trace_doubled_pairing.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (X Y : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.conjTranspose X).transpose X *
        (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.conjTranspose Y).transpose Y).conjTranspose).trace =
    star (X * Matrix.conjTranspose Y).trace * (X * Matrix.conjTranspose Y).trace
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_doubled_pairing

/--
info: 'Obelisk.Substrate.CliffordSign.word_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.word_orthogonal

/--
info: Obelisk.Substrate.CliffordSign.word_orthogonal.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (b c : Obelisk.Substrate.CliffordSign.Mask d) :
  (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen F) b *
        Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen F) c)).trace =
    if b = c then (↑(Fintype.card ι) : ℂ) else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.word_orthogonal

/--
info: 'Obelisk.Substrate.CliffordSign.tableMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tableMap_apply

/--
info: Obelisk.Substrate.CliffordSign.tableMap_apply.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (c : Obelisk.Substrate.CliffordSign.Mask d → ℝ) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.tableMap D F c :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      A =
    ∑ b : Obelisk.Substrate.CliffordSign.Mask d,
      ((↑(Fintype.card ι) : ℂ)⁻¹ * (↑(c b) : ℂ) *
          (A *
              Matrix.conjTranspose
                (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen D) b)).trace) •
        Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen F) b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tableMap_apply

/--
info: 'Obelisk.Substrate.CliffordSign.tableMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tableMap_comp

/--
info: Obelisk.Substrate.CliffordSign.tableMap_comp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F G : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (c₁ c₂ : Obelisk.Substrate.CliffordSign.Mask d → ℝ) :
  Obelisk.Substrate.CliffordSign.tableMap F G c₁ ∘ₗ Obelisk.Substrate.CliffordSign.tableMap D F c₂ =
    Obelisk.Substrate.CliffordSign.tableMap D G fun (a : Obelisk.Substrate.CliffordSign.Mask d) => c₁ a * c₂ a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tableMap_comp

/--
info: 'Obelisk.Substrate.CliffordSign.multiplier_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplier_apply

/--
info: Obelisk.Substrate.CliffordSign.multiplier_apply.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] (μ : Obelisk.Substrate.CliffordSign.Law d)
  (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.multiplier D F μ :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      A =
    ∑ b : Obelisk.Substrate.CliffordSign.Mask d,
      ((↑(Fintype.card ι) : ℂ)⁻¹ * (↑(Obelisk.Substrate.CliffordSign.moment μ.mass b) : ℂ) *
          (A *
              Matrix.conjTranspose
                (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen D) b)).trace) •
        Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen F) b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplier_apply

/--
info: 'Obelisk.Substrate.CliffordSign.multiplier_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.multiplier_comp

/--
info: Obelisk.Substrate.CliffordSign.multiplier_comp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F G : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (μ ν : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.multiplier F G μ ∘ₗ Obelisk.Substrate.CliffordSign.multiplier D F ν =
    Obelisk.Substrate.CliffordSign.multiplier D G (Obelisk.Substrate.CliffordSign.convolution μ ν)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.multiplier_comp

/--
info: def Obelisk.Substrate.CliffordSign.firstMap.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι → Obelisk.Substrate.CliffordSign.ChannelMap ι :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) =>
  Obelisk.Substrate.CliffordSign.tableMap D F (Obelisk.Substrate.CliffordSign.firstTable fun (x : Fin d) => 1)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.firstMap

/--
info: 'Obelisk.Substrate.CliffordSign.firstMap_tp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstMap_tp

/--
info: Obelisk.Substrate.CliffordSign.firstMap_tp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) :
  Obelisk.Substrate.CliffordSign.TracePreserving (Obelisk.Substrate.CliffordSign.firstMap D F)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstMap_tp

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_firstMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_firstMap

/--
info: Obelisk.Substrate.CliffordSign.transfer_firstMap.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.transfer D F (Obelisk.Substrate.CliffordSign.firstMap D F) a =
    Obelisk.Substrate.CliffordSign.firstTable (fun (x : Fin d) => 1) a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_firstMap

/--
info: 'Obelisk.Substrate.CliffordSign.firstMap_not_cp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstMap_not_cp

/--
info: Obelisk.Substrate.CliffordSign.firstMap_not_cp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (hd : 2 ≤ d) :
  ¬Obelisk.Substrate.CliffordSign.CompletelyPositive (Obelisk.Substrate.CliffordSign.firstMap D F)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstMap_not_cp

/--
info: 'Obelisk.Substrate.CliffordSign.sum_sign_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_sign_full

/--
info: Obelisk.Substrate.CliffordSign.sum_sign_full {d : ℕ} :
  ∑ i : Fin d, Obelisk.Substrate.CliffordSign.sign (Obelisk.Substrate.CliffordSign.fullMask d i) = -(↑d : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_sign_full

/--
info: 'Obelisk.Substrate.CliffordSign.firstMap_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstMap_eigen

/--
info: Obelisk.Substrate.CliffordSign.firstMap_eigen.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.normalizedChoi (Obelisk.Substrate.CliffordSign.firstMap D F) *
      Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s =
    ((1 + ∑ i : Fin d, Obelisk.Substrate.CliffordSign.sign (s i)) /
        ((↑(Fintype.card ι) : ℝ) * (↑(Fintype.card ι) : ℝ))) •
      Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F) s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstMap_eigen

/--
info: 'Obelisk.Substrate.CliffordSign.firstMap_negative_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstMap_negative_eigen

/--
info: Obelisk.Substrate.CliffordSign.firstMap_negative_eigen.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (hd : 2 ≤ d) :
  Obelisk.Substrate.CliffordSign.normalizedChoi (Obelisk.Substrate.CliffordSign.firstMap D F) *
        Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F)
          (Obelisk.Substrate.CliffordSign.fullMask d) =
      ((1 - (↑d : ℝ)) / ((↑(Fintype.card ι) : ℝ) * (↑(Fintype.card ι) : ℝ))) •
        Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F)
          (Obelisk.Substrate.CliffordSign.fullMask d) ∧
    (1 - (↑d : ℝ)) / ((↑(Fintype.card ι) : ℝ) * (↑(Fintype.card ι) : ℝ)) < 0 ∧
      0 <
        Obelisk.Substrate.CliffordCarrier.tr
          (Obelisk.Substrate.CliffordSign.joint (Obelisk.Substrate.CliffordSign.doubled D F)
            (Obelisk.Substrate.CliffordSign.fullMask d))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstMap_negative_eigen

/--
info: 'Obelisk.Substrate.CliffordSign.diagonal_nuclear_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.diagonal_nuclear_iff

/--
info: Obelisk.Substrate.CliffordSign.diagonal_nuclear_iff.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (hF : Obelisk.Substrate.CliffordSign.WordTraceless F) (v : Fin d → ℝ) :
  (∃ (L : Obelisk.Substrate.CliffordSign.ChannelMap ι),
      Obelisk.Substrate.CliffordSign.CPTP L ∧
        (∀ (i : Fin d),
            Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask i) = v i) ∧
          ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
            Obelisk.Substrate.CliffordSign.Higher a → Obelisk.Substrate.CliffordSign.transfer D F L a = 0) ↔
    ∑ i : Fin d, |v i| ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.diagonal_nuclear_iff

/--
info: 'Obelisk.Substrate.CliffordSign.block_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.block_word

/--
info: Obelisk.Substrate.CliffordSign.block_word.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ] {m : ℕ}
  (C : Fin m → Obelisk.Substrate.CliffordCarrier.Mat κ) (b : Obelisk.Substrate.CliffordSign.Mask m) :
  ∃ (z : ℂ),
    Obelisk.Substrate.CliffordSign.word (fun (j : Fin m) => Matrix.fromBlocks (C j) 0 0 (-C j)) b =
      Matrix.fromBlocks (Obelisk.Substrate.CliffordSign.word C b) 0 0 (z • Obelisk.Substrate.CliffordSign.word C b)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.block_word

/--
info: 'Obelisk.Substrate.CliffordSign.cube_zero_arg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.cube_zero_arg

/--
info: Obelisk.Substrate.CliffordSign.cube_zero_arg (n : ℕ) : Obelisk.Substrate.CliffordCarrier.Cube.cube n 0 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.cube_zero_arg

/--
info: 'Obelisk.Substrate.CliffordSign.gen_cube_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gen_cube_zero

/--
info: Obelisk.Substrate.CliffordSign.gen_cube_zero (n : ℕ) :
  Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube (n + 1)) 0 =
    Matrix.fromBlocks 0 1 1 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gen_cube_zero

/--
info: 'Obelisk.Substrate.CliffordSign.gen_cube_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gen_cube_succ

/--
info: Obelisk.Substrate.CliffordSign.gen_cube_succ (n : ℕ) (j : Fin n) :
  Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube (n + 1)) j.succ =
    Matrix.fromBlocks (Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube n) j) 0 0
      (-Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube n) j)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gen_cube_succ

/--
info: 'Obelisk.Substrate.CliffordSign.trace_fromBlocks_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_fromBlocks_index

/--
info: Obelisk.Substrate.CliffordSign.trace_fromBlocks_index {n : ℕ}
  (A B C E : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index n)) :
  (Matrix.fromBlocks A B C E).trace = Matrix.trace A + Matrix.trace E
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_fromBlocks_index

/--
info: 'Obelisk.Substrate.CliffordSign.cube_wordTraceless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.cube_wordTraceless

/--
info: Obelisk.Substrate.CliffordSign.cube_wordTraceless (n : ℕ) :
  Obelisk.Substrate.CliffordSign.WordTraceless (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube n)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.cube_wordTraceless

/--
info: 'Obelisk.Substrate.CliffordSign.firstMap_cube_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstMap_cube_eigen

/--
info: Obelisk.Substrate.CliffordSign.firstMap_cube_eigen (d : ℕ) (hd : 2 ≤ d) :
  Obelisk.Substrate.CliffordSign.normalizedChoi
          (Obelisk.Substrate.CliffordSign.firstMap (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
            (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)) *
        Obelisk.Substrate.CliffordSign.joint
          (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
            (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
          (Obelisk.Substrate.CliffordSign.fullMask d) =
      ((1 - (↑d : ℝ)) / 4 ^ d) •
        Obelisk.Substrate.CliffordSign.joint
          (Obelisk.Substrate.CliffordSign.doubled (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
            (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
          (Obelisk.Substrate.CliffordSign.fullMask d) ∧
    (1 - (↑d : ℝ)) / 4 ^ d < 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstMap_cube_eigen

/--
info: 'Obelisk.Substrate.CliffordSign.firstMap_cube_not_cp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.firstMap_cube_not_cp

/--
info: Obelisk.Substrate.CliffordSign.firstMap_cube_not_cp (d : ℕ) (hd : 2 ≤ d) :
  ¬Obelisk.Substrate.CliffordSign.CompletelyPositive
      (Obelisk.Substrate.CliffordSign.firstMap (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d)
        (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.firstMap_cube_not_cp
