import ObeliskV6.Analysis.Substrate.CliffordChoiSignLaw

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordChoiSignLaw`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordChoiSignLaw — `ObeliskV6/Analysis/Substrate/CliffordChoiSignLaw.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.ChannelMap.{u} : (ι : Type u) → [Fintype ι] → Type u :=
fun (ι : Type u) [Fintype ι] => Obelisk.Substrate.CliffordCarrier.Mat ι →ₗ[ℂ] Obelisk.Substrate.CliffordCarrier.Mat ι
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.ChannelMap

/--
info: def Obelisk.Substrate.CliffordSign.TracePreserving.{u} : {ι : Type u} →
  [inst : Fintype ι] → Obelisk.Substrate.CliffordSign.ChannelMap ι → Prop :=
fun {ι : Type u} [Fintype ι] (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  ∀ (A : Obelisk.Substrate.CliffordCarrier.Mat ι),
    Matrix.trace ((L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι) A) =
      Matrix.trace A
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.TracePreserving

/--
info: def Obelisk.Substrate.CliffordSign.amplify.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    {κ : Type u} →
      Obelisk.Substrate.CliffordSign.ChannelMap ι →
        Obelisk.Substrate.CliffordCarrier.Mat (κ × ι) → Obelisk.Substrate.CliffordCarrier.Mat (κ × ι) :=
fun {ι : Type u} [Fintype ι] {κ : Type u} (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
    (A : Obelisk.Substrate.CliffordCarrier.Mat (κ × ι)) =>
  (Matrix.of : (κ × ι → κ × ι → ℂ) → Matrix (κ × ι) (κ × ι) ℂ) fun (p q : κ × ι) =>
    (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      ((Matrix.of : (ι → ι → ℂ) → Matrix ι ι ℂ) fun (i j : ι) => A (p.1, i) (q.1, j)) p.2 q.2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.amplify

/--
info: def Obelisk.Substrate.CliffordSign.CompletelyPositive.{u} : {ι : Type u} →
  [inst : Fintype ι] → Obelisk.Substrate.CliffordSign.ChannelMap ι → Prop :=
fun {ι : Type u} [Fintype ι] (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (A : Obelisk.Substrate.CliffordCarrier.Mat (κ × ι)),
    Matrix.PosSemidef A → Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.amplify L A)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.CompletelyPositive

/--
info: def Obelisk.Substrate.CliffordSign.CPTP.{u} : {ι : Type u} →
  [inst : Fintype ι] → Obelisk.Substrate.CliffordSign.ChannelMap ι → Prop :=
fun {ι : Type u} [Fintype ι] (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  Obelisk.Substrate.CliffordSign.CompletelyPositive L ∧ Obelisk.Substrate.CliffordSign.TracePreserving L
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.CPTP

/--
info: def Obelisk.Substrate.CliffordSign.rawChoi.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [DecidableEq ι] → Obelisk.Substrate.CliffordSign.ChannelMap ι → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  (Matrix.of : (ι × ι → ι × ι → ℂ) → Matrix (ι × ι) (ι × ι) ℂ) fun (p q : ι × ι) =>
    (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι) (Matrix.single p.1 q.1 1)
      p.2 q.2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.rawChoi

/--
info: def Obelisk.Substrate.CliffordSign.fromChoi.{u} : {ι : Type u} →
  [inst : Fintype ι] → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordSign.ChannelMap ι :=
fun {ι : Type u} [Fintype ι] (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) =>
  {
    toFun := fun (A : Obelisk.Substrate.CliffordCarrier.Mat ι) =>
      (Matrix.of : (ι → ι → ℂ) → Matrix ι ι ℂ) fun (k l : ι) => ∑ i : ι, ∑ j : ι, A i j * J (i, k) (j, l),
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.fromChoi

/--
info: 'Obelisk.Substrate.CliffordSign.matrix_unit_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.matrix_unit_sum

/--
info: Obelisk.Substrate.CliffordSign.matrix_unit_sum.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (A : Obelisk.Substrate.CliffordCarrier.Mat ι) : ∑ i : ι, ∑ j : ι, A i j • Matrix.single i j 1 = A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.matrix_unit_sum

/--
info: 'Obelisk.Substrate.CliffordSign.fromChoi_rawChoi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.fromChoi_rawChoi

/--
info: Obelisk.Substrate.CliffordSign.fromChoi_rawChoi.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) :
  Obelisk.Substrate.CliffordSign.fromChoi (Obelisk.Substrate.CliffordSign.rawChoi L) = L
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.fromChoi_rawChoi

/--
info: 'Obelisk.Substrate.CliffordSign.rawChoi_fromChoi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.rawChoi_fromChoi

/--
info: Obelisk.Substrate.CliffordSign.rawChoi_fromChoi.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) :
  Obelisk.Substrate.CliffordSign.rawChoi (Obelisk.Substrate.CliffordSign.fromChoi J) = J
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.rawChoi_fromChoi

/--
info: def Obelisk.Substrate.CliffordSign.omegaVector.{u} : {ι : Type u} → [DecidableEq ι] → ι × ι → ℂ :=
fun {ι : Type u} [DecidableEq ι] (p : ι × ι) => if p.1 = p.2 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.omegaVector

/--
info: def Obelisk.Substrate.CliffordSign.omegaMatrix.{u} : {ι : Type u} →
  [DecidableEq ι] → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) :=
fun {ι : Type u} [DecidableEq ι] =>
  Matrix.vecMulVec Obelisk.Substrate.CliffordSign.omegaVector (star Obelisk.Substrate.CliffordSign.omegaVector)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.omegaMatrix

/--
info: 'Obelisk.Substrate.CliffordSign.omegaMatrix_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.omegaMatrix_psd

/--
info: Obelisk.Substrate.CliffordSign.omegaMatrix_psd.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] :
  Matrix.PosSemidef Obelisk.Substrate.CliffordSign.omegaMatrix
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.omegaMatrix_psd

/--
info: 'Obelisk.Substrate.CliffordSign.rawChoi_eq_amplify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.rawChoi_eq_amplify

/--
info: Obelisk.Substrate.CliffordSign.rawChoi_eq_amplify.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) :
  Obelisk.Substrate.CliffordSign.rawChoi L =
    Obelisk.Substrate.CliffordSign.amplify L Obelisk.Substrate.CliffordSign.omegaMatrix
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.rawChoi_eq_amplify

/--
info: 'Obelisk.Substrate.CliffordSign.rawChoi_psd_of_cp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.rawChoi_psd_of_cp

/--
info: Obelisk.Substrate.CliffordSign.rawChoi_psd_of_cp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (h : Obelisk.Substrate.CliffordSign.CompletelyPositive L) :
  Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.rawChoi L)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.rawChoi_psd_of_cp

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.BigIndex.{u} : Type u → Type u → Type u :=
fun (κ ι : Type u) => (κ × ι) × ι × ι
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.BigIndex

/--
info: def Obelisk.Substrate.CliffordSign.contraction.{u} : {ι : Type u} →
  [DecidableEq ι] → {κ : Type u} → [DecidableEq κ] → Matrix (Obelisk.Substrate.CliffordSign.BigIndex κ ι) (κ × ι) ℂ :=
fun {ι : Type u} [DecidableEq ι] {κ : Type u} [DecidableEq κ] =>
  (Matrix.of :
      (Obelisk.Substrate.CliffordSign.BigIndex κ ι → κ × ι → ℂ) →
        Matrix (Obelisk.Substrate.CliffordSign.BigIndex κ ι) (κ × ι) ℂ)
    fun (u : Obelisk.Substrate.CliffordSign.BigIndex κ ι) (v : κ × ι) =>
    if u.1.1 = v.1 ∧ u.1.2 = u.2.1 ∧ u.2.2 = v.2 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.contraction

/--
info: 'Obelisk.Substrate.CliffordSign.contraction_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.contraction_sum

/--
info: Obelisk.Substrate.CliffordSign.contraction_sum.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {κ : Type u} [Fintype κ]
  [DecidableEq κ] (v : κ × ι) (f : Obelisk.Substrate.CliffordSign.BigIndex κ ι → ℂ) :
  (∑ u : Obelisk.Substrate.CliffordSign.BigIndex κ ι, if u.1.1 = v.1 ∧ u.1.2 = u.2.1 ∧ u.2.2 = v.2 then f u else 0) =
    ∑ i : ι, f ((v.1, i), i, v.2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.contraction_sum

/--
info: 'Obelisk.Substrate.CliffordSign.contraction_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.contraction_left

/--
info: Obelisk.Substrate.CliffordSign.contraction_left.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {κ : Type u} [Fintype κ]
  [DecidableEq κ] (B : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordSign.BigIndex κ ι)) (v : κ × ι)
  (w : Obelisk.Substrate.CliffordSign.BigIndex κ ι) :
  (Obelisk.Substrate.CliffordSign.contraction.conjTranspose * B) v w = ∑ i : ι, B ((v.1, i), i, v.2) w
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.contraction_left

/--
info: 'Obelisk.Substrate.CliffordSign.contraction_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.contraction_right

/--
info: Obelisk.Substrate.CliffordSign.contraction_right.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {κ : Type u} [Fintype κ]
  [DecidableEq κ] (B : Matrix (κ × ι) (Obelisk.Substrate.CliffordSign.BigIndex κ ι) ℂ) (v w : κ × ι) :
  (B * Obelisk.Substrate.CliffordSign.contraction) v w = ∑ j : ι, B v ((w.1, j), j, w.2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.contraction_right

/--
info: 'Obelisk.Substrate.CliffordSign.amplify_fromChoi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.amplify_fromChoi

/--
info: Obelisk.Substrate.CliffordSign.amplify_fromChoi.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {κ : Type u} [Fintype κ]
  [DecidableEq κ] (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι))
  (A : Obelisk.Substrate.CliffordCarrier.Mat (κ × ι)) :
  Obelisk.Substrate.CliffordSign.amplify (Obelisk.Substrate.CliffordSign.fromChoi J) A =
    Obelisk.Substrate.CliffordSign.contraction.conjTranspose * Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A J *
      Obelisk.Substrate.CliffordSign.contraction
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.amplify_fromChoi

/--
info: 'Obelisk.Substrate.CliffordSign.cp_fromChoi_of_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.cp_fromChoi_of_psd

/--
info: Obelisk.Substrate.CliffordSign.cp_fromChoi_of_psd.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) (hJ : Matrix.PosSemidef J) :
  Obelisk.Substrate.CliffordSign.CompletelyPositive (Obelisk.Substrate.CliffordSign.fromChoi J)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.cp_fromChoi_of_psd

/--
info: 'Obelisk.Substrate.CliffordSign.cp_iff_rawChoi_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.cp_iff_rawChoi_psd

/--
info: Obelisk.Substrate.CliffordSign.cp_iff_rawChoi_psd.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) :
  Obelisk.Substrate.CliffordSign.CompletelyPositive L ↔ Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.rawChoi L)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.cp_iff_rawChoi_psd

/--
info: def Obelisk.Substrate.CliffordSign.ptrOut.{u} : {ι : Type u} →
  [Fintype ι] → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) →ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {ι : Type u} [Fintype ι] =>
  {
    toFun := fun (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) =>
      (Matrix.of : (ι → ι → ℂ) → Matrix ι ι ℂ) fun (i j : ι) => ∑ k : ι, J (i, k) (j, k),
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.ptrOut

/--
info: def Obelisk.Substrate.CliffordSign.ptrIn.{u} : {ι : Type u} →
  [Fintype ι] → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) →ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {ι : Type u} [Fintype ι] =>
  {
    toFun := fun (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) =>
      (Matrix.of : (ι → ι → ℂ) → Matrix ι ι ℂ) fun (i j : ι) => ∑ k : ι, J (k, i) (k, j),
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.ptrIn

/--
info: 'Obelisk.Substrate.CliffordSign.ptrOut_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ptrOut_kron

/--
info: Obelisk.Substrate.CliffordSign.ptrOut_kron.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.ptrOut :
        Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
      (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A B) =
    Matrix.trace B • A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ptrOut_kron

/--
info: 'Obelisk.Substrate.CliffordSign.ptrIn_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ptrIn_kron

/--
info: Obelisk.Substrate.CliffordSign.ptrIn_kron.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.ptrIn :
        Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
      (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A B) =
    Matrix.trace A • B
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ptrIn_kron

/--
info: 'Obelisk.Substrate.CliffordSign.trace_ptrOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_ptrOut

/--
info: Obelisk.Substrate.CliffordSign.trace_ptrOut.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) :
  Matrix.trace
      ((Obelisk.Substrate.CliffordSign.ptrOut :
          Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
        J) =
    Matrix.trace J
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_ptrOut

/--
info: 'Obelisk.Substrate.CliffordSign.trace_ptrIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_ptrIn

/--
info: Obelisk.Substrate.CliffordSign.trace_ptrIn.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) :
  Matrix.trace
      ((Obelisk.Substrate.CliffordSign.ptrIn :
          Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
        J) =
    Matrix.trace J
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_ptrIn

/--
info: 'Obelisk.Substrate.CliffordSign.trace_fromChoi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_fromChoi

/--
info: Obelisk.Substrate.CliffordSign.trace_fromChoi.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Matrix.trace
      ((Obelisk.Substrate.CliffordSign.fromChoi J :
          Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
        A) =
    ∑ i : ι,
      ∑ j : ι,
        A i j *
          (Obelisk.Substrate.CliffordSign.ptrOut :
              Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
            J i j
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_fromChoi

/--
info: 'Obelisk.Substrate.CliffordSign.tp_fromChoi_of_ptrOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tp_fromChoi_of_ptrOut

/--
info: Obelisk.Substrate.CliffordSign.tp_fromChoi_of_ptrOut.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι))
  (hJ :
    (Obelisk.Substrate.CliffordSign.ptrOut :
          Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
        J =
      1) :
  Obelisk.Substrate.CliffordSign.TracePreserving (Obelisk.Substrate.CliffordSign.fromChoi J)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tp_fromChoi_of_ptrOut

/--
info: 'Obelisk.Substrate.CliffordSign.ptrOut_rawChoi_of_tp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ptrOut_rawChoi_of_tp

/--
info: Obelisk.Substrate.CliffordSign.ptrOut_rawChoi_of_tp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (h : Obelisk.Substrate.CliffordSign.TracePreserving L) :
  (Obelisk.Substrate.CliffordSign.ptrOut :
        Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
      (Obelisk.Substrate.CliffordSign.rawChoi L) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ptrOut_rawChoi_of_tp

/--
info: 'Obelisk.Substrate.CliffordSign.tp_iff_ptrOut_rawChoi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.tp_iff_ptrOut_rawChoi

/--
info: Obelisk.Substrate.CliffordSign.tp_iff_ptrOut_rawChoi.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) :
  Obelisk.Substrate.CliffordSign.TracePreserving L ↔
    (Obelisk.Substrate.CliffordSign.ptrOut :
          Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) → Obelisk.Substrate.CliffordCarrier.Mat ι)
        (Obelisk.Substrate.CliffordSign.rawChoi L) =
      1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.tp_iff_ptrOut_rawChoi

/--
info: 'Obelisk.Substrate.CliffordSign.choi_pairing_fromChoi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.choi_pairing_fromChoi

/--
info: Obelisk.Substrate.CliffordSign.choi_pairing_fromChoi.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (J : Obelisk.Substrate.CliffordCarrier.Mat (ι × ι)) (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose A) B * J).trace =
    (B *
        (Obelisk.Substrate.CliffordSign.fromChoi J :
            Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
          A).trace
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.choi_pairing_fromChoi

/--
info: 'Obelisk.Substrate.CliffordSign.rawChoi_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.rawChoi_pairing

/--
info: Obelisk.Substrate.CliffordSign.rawChoi_pairing.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose A) B *
        Obelisk.Substrate.CliffordSign.rawChoi L).trace =
    (B * (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι) A).trace
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.rawChoi_pairing

/--
info: def Obelisk.Substrate.CliffordSign.normalizedChoi.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [DecidableEq ι] → Obelisk.Substrate.CliffordSign.ChannelMap ι → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  (↑(Fintype.card ι) : ℝ)⁻¹ • Obelisk.Substrate.CliffordSign.rawChoi L
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.normalizedChoi

/--
info: 'Obelisk.Substrate.CliffordSign.normalizedChoi_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.normalizedChoi_psd

/--
info: Obelisk.Substrate.CliffordSign.normalizedChoi_psd.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (h : Obelisk.Substrate.CliffordSign.CompletelyPositive L) :
  Matrix.PosSemidef (Obelisk.Substrate.CliffordSign.normalizedChoi L)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.normalizedChoi_psd

/--
info: 'Obelisk.Substrate.CliffordSign.normalizedChoi_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.normalizedChoi_trace

/--
info: Obelisk.Substrate.CliffordSign.normalizedChoi_trace.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (h : Obelisk.Substrate.CliffordSign.TracePreserving L) :
  Obelisk.Substrate.CliffordCarrier.tr (Obelisk.Substrate.CliffordSign.normalizedChoi L) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.normalizedChoi_trace

/--
info: 'Obelisk.Substrate.CliffordSign.normalizedChoi_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.normalizedChoi_pairing

/--
info: Obelisk.Substrate.CliffordSign.normalizedChoi_pairing.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (A B : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr
      (Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose A) B *
        Obelisk.Substrate.CliffordSign.normalizedChoi L) =
    (↑(Fintype.card ι) : ℝ)⁻¹ *
      Obelisk.Substrate.CliffordCarrier.tr
        (B * (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι) A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.normalizedChoi_pairing

/--
info: def Obelisk.Substrate.CliffordSign.transfer.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {d : ℕ} →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            Obelisk.Substrate.CliffordSign.ChannelMap ι → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (a : Obelisk.Substrate.CliffordSign.Mask d) =>
  (↑(Fintype.card ι) : ℝ)⁻¹ *
    Obelisk.Substrate.CliffordCarrier.tr
      (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen F) a *
        (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
          (Matrix.conjTranspose (Obelisk.Substrate.CliffordSign.word (Obelisk.Substrate.CliffordSign.gen D) a)))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.transfer

/--
info: def Obelisk.Substrate.CliffordSign.channelSignLaw.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      [Nonempty ι] →
        {d : ℕ} →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
              (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) →
                Obelisk.Substrate.CliffordSign.CPTP L → Obelisk.Substrate.CliffordSign.Law d :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
    (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
    (h : Obelisk.Substrate.CliffordSign.CPTP L) =>
  Obelisk.Substrate.CliffordSign.doubledLaw D F (Obelisk.Substrate.CliffordSign.normalizedChoi L) ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.channelSignLaw

/--
info: 'Obelisk.Substrate.CliffordSign.channelSignLaw_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.channelSignLaw_transfer

/--
info: Obelisk.Substrate.CliffordSign.channelSignLaw_transfer.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (h : Obelisk.Substrate.CliffordSign.CPTP L) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.channelSignLaw D F L h).mass a =
    Obelisk.Substrate.CliffordSign.transfer D F L a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.channelSignLaw_transfer

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_positive_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_positive_inverse

/--
info: Obelisk.Substrate.CliffordSign.transfer_positive_inverse.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (h : Obelisk.Substrate.CliffordSign.CPTP L) :
  Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.zeroMask d) = 1 ∧
    ∀ (s : Obelisk.Substrate.CliffordSign.Mask d),
      0 ≤ Obelisk.Substrate.CliffordSign.inverse (Obelisk.Substrate.CliffordSign.transfer D F L) s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_positive_inverse

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_single

/--
info: Obelisk.Substrate.CliffordSign.transfer_single.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (i : Fin d) :
  Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask i) =
    (↑(Fintype.card ι) : ℝ)⁻¹ *
      Obelisk.Substrate.CliffordCarrier.tr
        (Obelisk.Substrate.CliffordSign.gen F i *
          (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
            (Obelisk.Substrate.CliffordSign.gen D i))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_single

/--
info: 'Obelisk.Substrate.CliffordSign.channel_first_order_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.channel_first_order_bound

/--
info: Obelisk.Substrate.CliffordSign.channel_first_order_bound.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (h : Obelisk.Substrate.CliffordSign.CPTP L) (v : Fin d → ℝ)
  (hfirst :
    ∀ (i : Fin d), Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask i) = v i)
  (hhigh :
    ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
      Obelisk.Substrate.CliffordSign.Higher a → Obelisk.Substrate.CliffordSign.transfer D F L a = 0) :
  ∑ i : Fin d, |v i| ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.channel_first_order_bound

/--
info: 'Obelisk.Substrate.CliffordSign.channel_no_lossless_forgetting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.channel_no_lossless_forgetting

/--
info: Obelisk.Substrate.CliffordSign.channel_no_lossless_forgetting.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (h : Obelisk.Substrate.CliffordSign.CPTP L) (hd : 2 ≤ d)
  (hfirst :
    ∀ (i : Fin d), Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask i) = 1)
  (hhigh :
    ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
      Obelisk.Substrate.CliffordSign.Higher a → Obelisk.Substrate.CliffordSign.transfer D F L a = 0) :
  False
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.channel_no_lossless_forgetting

/--
info: 'Obelisk.Substrate.CliffordSign.channel_retention_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.channel_retention_feasible

/--
info: Obelisk.Substrate.CliffordSign.channel_retention_feasible.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d : ℕ} (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (h : Obelisk.Substrate.CliffordSign.CPTP L) (k : ℕ) (p : ℝ)
  (hfirst :
    ∀ (i : Fin d), Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask i) = p)
  (hhigh :
    ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
      k < Obelisk.Substrate.CliffordSign.degree a → Obelisk.Substrate.CliffordSign.transfer D F L a = 0) :
  Obelisk.Substrate.CliffordSign.RetentionFeasible d k p
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.channel_retention_feasible
