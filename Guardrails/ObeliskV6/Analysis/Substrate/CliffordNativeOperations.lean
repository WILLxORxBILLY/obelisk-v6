import ObeliskV6.Analysis.Substrate.CliffordNativeOperations

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordNativeOperations`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordNativeOperations — `ObeliskV6/Analysis/Substrate/CliffordNativeOperations.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.CliffordSign.CMat : ℕ → Type :=
fun (d : ℕ) => Matrix (Fin d) (Fin d) ℝ
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.CMat

/--
info: def Obelisk.Substrate.CliffordSign.pairing : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.CMat d → Obelisk.Substrate.CliffordSign.CMat d → ℝ :=
fun {d : ℕ} (O M : Obelisk.Substrate.CliffordSign.CMat d) => (Matrix.transpose O * M).trace
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.pairing

/--
info: 'Obelisk.Substrate.CliffordSign.pairing_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pairing_eq

/--
info: Obelisk.Substrate.CliffordSign.pairing_eq {d : ℕ} (O M : Obelisk.Substrate.CliffordSign.CMat d) :
  Obelisk.Substrate.CliffordSign.pairing O M = ∑ i : Fin d, ∑ j : Fin d, O j i * M j i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pairing_eq

/--
info: 'Obelisk.Substrate.CliffordSign.orth_entry_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.orth_entry_abs

/--
info: Obelisk.Substrate.CliffordSign.orth_entry_abs {d : ℕ} {O : Obelisk.Substrate.CliffordSign.CMat d}
  (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i j : Fin d) : |O i j| ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.orth_entry_abs

/--
info: 'Obelisk.Substrate.CliffordSign.pairing_le_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pairing_le_entries

/--
info: Obelisk.Substrate.CliffordSign.pairing_le_entries {d : ℕ} {O : Obelisk.Substrate.CliffordSign.CMat d}
  (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (M : Obelisk.Substrate.CliffordSign.CMat d) :
  Obelisk.Substrate.CliffordSign.pairing O M ≤ ∑ i : Fin d, ∑ j : Fin d, |M j i|
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pairing_le_entries

/--
info: def Obelisk.Substrate.CliffordSign.pairingSet : {d : ℕ} → Obelisk.Substrate.CliffordSign.CMat d → Set ℝ :=
fun {d : ℕ} (M : Obelisk.Substrate.CliffordSign.CMat d) =>
  (fun (O : Obelisk.Substrate.CliffordSign.CMat d) => Obelisk.Substrate.CliffordSign.pairing O M) ''
    (↑(Matrix.orthogonalGroup (Fin d) ℝ) : Set (Obelisk.Substrate.CliffordSign.CMat d))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.pairingSet

/--
info: 'Obelisk.Substrate.CliffordSign.pairingSet_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pairingSet_nonempty

/--
info: Obelisk.Substrate.CliffordSign.pairingSet_nonempty {d : ℕ} (M : Obelisk.Substrate.CliffordSign.CMat d) :
  (Obelisk.Substrate.CliffordSign.pairingSet M).Nonempty
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pairingSet_nonempty

/--
info: 'Obelisk.Substrate.CliffordSign.pairingSet_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pairingSet_bdd

/--
info: Obelisk.Substrate.CliffordSign.pairingSet_bdd {d : ℕ} (M : Obelisk.Substrate.CliffordSign.CMat d) :
  BddAbove (Obelisk.Substrate.CliffordSign.pairingSet M)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pairingSet_bdd

/--
info: def Obelisk.Substrate.CliffordSign.nuclearNorm : {d : ℕ} → Obelisk.Substrate.CliffordSign.CMat d → ℝ :=
fun {d : ℕ} (M : Obelisk.Substrate.CliffordSign.CMat d) => sSup (Obelisk.Substrate.CliffordSign.pairingSet M)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.nuclearNorm

/--
info: 'Obelisk.Substrate.CliffordSign.nuclearNorm_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.nuclearNorm_le_iff

/--
info: Obelisk.Substrate.CliffordSign.nuclearNorm_le_iff {d : ℕ} (M : Obelisk.Substrate.CliffordSign.CMat d) (r : ℝ) :
  Obelisk.Substrate.CliffordSign.nuclearNorm M ≤ r ↔
    ∀ O ∈ Matrix.orthogonalGroup (Fin d) ℝ, Obelisk.Substrate.CliffordSign.pairing O M ≤ r
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.nuclearNorm_le_iff

/--
info: 'Obelisk.Substrate.CliffordSign.pairing_le_nuclearNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pairing_le_nuclearNorm

/--
info: Obelisk.Substrate.CliffordSign.pairing_le_nuclearNorm {d : ℕ} (M : Obelisk.Substrate.CliffordSign.CMat d)
  {O : Obelisk.Substrate.CliffordSign.CMat d} (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
  Obelisk.Substrate.CliffordSign.pairing O M ≤ Obelisk.Substrate.CliffordSign.nuclearNorm M
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pairing_le_nuclearNorm

/--
info: 'Obelisk.Substrate.CliffordSign.lt_nuclearNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.lt_nuclearNorm

/--
info: Obelisk.Substrate.CliffordSign.lt_nuclearNorm {d : ℕ} (M : Obelisk.Substrate.CliffordSign.CMat d)
  {O : Obelisk.Substrate.CliffordSign.CMat d} (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) {r : ℝ}
  (h : r < Obelisk.Substrate.CliffordSign.pairing O M) : r < Obelisk.Substrate.CliffordSign.nuclearNorm M
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.lt_nuclearNorm

/--
info: 'Obelisk.Substrate.CliffordSign.dot_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.dot_eq_dotProduct

/--
info: Obelisk.Substrate.CliffordSign.dot_eq_dotProduct {d : ℕ} (x y : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot x y = x ⬝ᵥ y
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.dot_eq_dotProduct

/--
info: 'Obelisk.Substrate.CliffordSign.dot_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.dot_mulVec_self

/--
info: Obelisk.Substrate.CliffordSign.dot_mulVec_self {d : ℕ} {O : Obelisk.Substrate.CliffordSign.CMat d}
  (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Obelisk.Substrate.CliffordCarrier.dot (Matrix.mulVec O x) (Matrix.mulVec O x) =
    Obelisk.Substrate.CliffordCarrier.dot x x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.dot_mulVec_self

/--
info: 'Obelisk.Substrate.CliffordSign.dot_le_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.dot_le_of_cone

/--
info: Obelisk.Substrate.CliffordSign.dot_le_of_cone {d : ℕ} {x y : Obelisk.Substrate.CliffordCarrier.Contrast d} {s t : ℝ}
  (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : Obelisk.Substrate.CliffordCarrier.dot x x ≤ s ^ 2)
  (hy : Obelisk.Substrate.CliffordCarrier.dot y y ≤ t ^ 2) : Obelisk.Substrate.CliffordCarrier.dot x y ≤ s * t
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.dot_le_of_cone

/--
info: def Obelisk.Substrate.CliffordSign.rotate.{u} : {d : ℕ} →
  {ι : Type u} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          (O : Obelisk.Substrate.CliffordSign.CMat d) →
            O ∈ Matrix.orthogonalGroup (Fin d) ℝ → Obelisk.Substrate.CliffordCarrier.BalancedData d ι :=
fun {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (O : Obelisk.Substrate.CliffordSign.CMat d) (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) =>
  { gamma := F.gamma ∘ₗ Matrix.mulVecLin O, hermitian := ⋯, square := ⋯, trace_zero := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.rotate

/--
info: 'Obelisk.Substrate.CliffordSign.gamma_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gamma_eq_sum

/--
info: Obelisk.Substrate.CliffordSign.gamma_eq_sum.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (x : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  (F.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x =
    ∑ j : Fin d, x j • Obelisk.Substrate.CliffordSign.gen F j
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gamma_eq_sum

/--
info: 'Obelisk.Substrate.CliffordSign.gen_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gen_rotate

/--
info: Obelisk.Substrate.CliffordSign.gen_rotate.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (O : Obelisk.Substrate.CliffordSign.CMat d)
  (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.gen (Obelisk.Substrate.CliffordSign.rotate F O hO) i =
    ∑ j : Fin d, O j i • Obelisk.Substrate.CliffordSign.gen F j
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gen_rotate

/--
info: def Obelisk.Substrate.CliffordSign.contrast.{u} : {d : ℕ} →
  {ι : Type u} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
            Obelisk.Substrate.CliffordSign.ChannelMap ι → Obelisk.Substrate.CliffordSign.CMat d :=
fun {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) fun (j i : Fin d) =>
    (↑(Fintype.card ι) : ℝ)⁻¹ *
      Obelisk.Substrate.CliffordCarrier.tr
        (Obelisk.Substrate.CliffordSign.gen F j *
          (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
            (Obelisk.Substrate.CliffordSign.gen D i))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.contrast

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_single_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_single_contrast

/--
info: Obelisk.Substrate.CliffordSign.transfer_single_contrast.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask i) =
    Obelisk.Substrate.CliffordSign.contrast D F L i i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_single_contrast

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_rotate_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_rotate_single

/--
info: Obelisk.Substrate.CliffordSign.transfer_rotate_single.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (O : Obelisk.Substrate.CliffordSign.CMat d)
  (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.transfer D (Obelisk.Substrate.CliffordSign.rotate F O hO) L
      (Obelisk.Substrate.CliffordSign.singletonMask i) =
    ∑ j : Fin d, O j i * Obelisk.Substrate.CliffordSign.contrast D F L j i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_rotate_single

/--
info: 'Obelisk.Substrate.CliffordSign.pairing_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pairing_contrast

/--
info: Obelisk.Substrate.CliffordSign.pairing_contrast.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (O : Obelisk.Substrate.CliffordSign.CMat d)
  (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) :
  Obelisk.Substrate.CliffordSign.pairing O (Obelisk.Substrate.CliffordSign.contrast D F L) =
    ∑ i : Fin d,
      Obelisk.Substrate.CliffordSign.transfer D (Obelisk.Substrate.CliffordSign.rotate F O hO) L
        (Obelisk.Substrate.CliffordSign.singletonMask i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pairing_contrast

/--
info: def Obelisk.Substrate.CliffordSign.QFactoring.{u} : {d : ℕ} →
  {ι : Type u} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι → Obelisk.Substrate.CliffordSign.ChannelMap ι → Prop :=
fun {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) =>
  ∀ (A B : Obelisk.Substrate.CliffordCarrier.Mat ι),
    Matrix.conjTranspose A = A →
      Matrix.conjTranspose B = B →
        D.q A = D.q B →
          (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι) A =
            (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι) B
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.QFactoring

/--
info: 'Obelisk.Substrate.CliffordSign.q_zero_of_traces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.q_zero_of_traces

/--
info: Obelisk.Substrate.CliffordSign.q_zero_of_traces.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (H : Obelisk.Substrate.CliffordCarrier.Mat ι)
  (h0 : Matrix.trace H = 0) (h1 : ∀ (i : Fin d), (H * Obelisk.Substrate.CliffordSign.gen D i).trace = 0) : D.q H = D.q 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.q_zero_of_traces

/--
info: 'Obelisk.Substrate.CliffordSign.QFactoring.apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.QFactoring.apply_eq_zero

/--
info: Obelisk.Substrate.CliffordSign.QFactoring.apply_eq_zero.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  {D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι} {L : Obelisk.Substrate.CliffordSign.ChannelMap ι}
  (hL : Obelisk.Substrate.CliffordSign.QFactoring D L) (A : Obelisk.Substrate.CliffordCarrier.Mat ι)
  (h0 : Matrix.trace A = 0) (h1 : ∀ (i : Fin d), (A * Obelisk.Substrate.CliffordSign.gen D i).trace = 0) :
  (L : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι) A = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.QFactoring.apply_eq_zero

/--
info: 'Obelisk.Substrate.CliffordSign.QFactoring.transfer_higher' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.QFactoring.transfer_higher

/--
info: Obelisk.Substrate.CliffordSign.QFactoring.transfer_higher.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  {D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι} {L : Obelisk.Substrate.CliffordSign.ChannelMap ι}
  [Nonempty ι] (hD : Obelisk.Substrate.CliffordSign.WordTraceless D)
  (hL : Obelisk.Substrate.CliffordSign.QFactoring D L) (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (a : Obelisk.Substrate.CliffordSign.Mask d) (ha : Obelisk.Substrate.CliffordSign.Higher a) :
  Obelisk.Substrate.CliffordSign.transfer D F L a = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.QFactoring.transfer_higher

/--
info: 'Obelisk.Substrate.CliffordSign.QFactoring.pairing_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.QFactoring.pairing_le_one

/--
info: Obelisk.Substrate.CliffordSign.QFactoring.pairing_le_one.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  {D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι} {L : Obelisk.Substrate.CliffordSign.ChannelMap ι}
  [Nonempty ι] (hD : Obelisk.Substrate.CliffordSign.WordTraceless D)
  (hL : Obelisk.Substrate.CliffordSign.QFactoring D L) (hc : Obelisk.Substrate.CliffordSign.CPTP L)
  (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {O : Obelisk.Substrate.CliffordSign.CMat d}
  (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
  Obelisk.Substrate.CliffordSign.pairing O (Obelisk.Substrate.CliffordSign.contrast D F L) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.QFactoring.pairing_le_one

/--
info: 'Obelisk.Substrate.CliffordSign.QFactoring.nuclearNorm_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.QFactoring.nuclearNorm_le_one

/--
info: Obelisk.Substrate.CliffordSign.QFactoring.nuclearNorm_le_one.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  {D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι} {L : Obelisk.Substrate.CliffordSign.ChannelMap ι}
  [Nonempty ι] (hD : Obelisk.Substrate.CliffordSign.WordTraceless D)
  (hL : Obelisk.Substrate.CliffordSign.QFactoring D L) (hc : Obelisk.Substrate.CliffordSign.CPTP L)
  (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) :
  Obelisk.Substrate.CliffordSign.nuclearNorm (Obelisk.Substrate.CliffordSign.contrast D F L) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.QFactoring.nuclearNorm_le_one

/--
info: structure Obelisk.Substrate.CliffordSign.MeasurePrepare.{u} (ι : Type u) [Fintype ι] [DecidableEq ι] (K : Type)
  [Fintype K] : Type u
number of parameters: 5
fields:
  Obelisk.Substrate.CliffordSign.MeasurePrepare.E : K → Obelisk.Substrate.CliffordCarrier.Mat ι
  Obelisk.Substrate.CliffordSign.MeasurePrepare.ρ : K → Obelisk.Substrate.CliffordCarrier.Mat ι
  Obelisk.Substrate.CliffordSign.MeasurePrepare.E_psd : ∀ (k : K), Matrix.PosSemidef (self.E k)
  Obelisk.Substrate.CliffordSign.MeasurePrepare.ρ_psd : ∀ (k : K), Matrix.PosSemidef (self.ρ k)
  Obelisk.Substrate.CliffordSign.MeasurePrepare.E_total : ∑ k : K, self.E k = 1
  Obelisk.Substrate.CliffordSign.MeasurePrepare.ρ_trace : ∀ (k : K), Matrix.trace (self.ρ k) = 1
constructor:
  Obelisk.Substrate.CliffordSign.MeasurePrepare.mk.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type} [Fintype K]
    (E ρ : K → Obelisk.Substrate.CliffordCarrier.Mat ι) (E_psd : ∀ (k : K), Matrix.PosSemidef (E k))
    (ρ_psd : ∀ (k : K), Matrix.PosSemidef (ρ k)) (E_total : ∑ k : K, E k = 1)
    (ρ_trace : ∀ (k : K), Matrix.trace (ρ k) = 1) : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.MeasurePrepare

/--
info: def Obelisk.Substrate.CliffordSign.MeasurePrepare.choi.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {K : Type} →
        [inst_2 : Fintype K] →
          Obelisk.Substrate.CliffordSign.MeasurePrepare ι K → Obelisk.Substrate.CliffordCarrier.Mat (ι × ι) :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type} [Fintype K]
    (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K) =>
  ∑ k : K, Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) (Matrix.transpose (m.E k)) (m.ρ k)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.MeasurePrepare.choi

/--
info: def Obelisk.Substrate.CliffordSign.MeasurePrepare.map.{u} : {ι : Type u} →
  [inst : Fintype ι] →
    [inst_1 : DecidableEq ι] →
      {K : Type} →
        [inst_2 : Fintype K] →
          Obelisk.Substrate.CliffordSign.MeasurePrepare ι K → Obelisk.Substrate.CliffordSign.ChannelMap ι :=
fun {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type} [Fintype K]
    (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K) =>
  Obelisk.Substrate.CliffordSign.fromChoi m.choi
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.MeasurePrepare.map

/--
info: 'Obelisk.Substrate.CliffordSign.MeasurePrepare.map_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.MeasurePrepare.map_apply

/--
info: Obelisk.Substrate.CliffordSign.MeasurePrepare.map_apply.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type}
  [Fintype K] (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (m.map : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι) A =
    ∑ k : K, (A * m.E k).trace • m.ρ k
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.MeasurePrepare.map_apply

/--
info: 'Obelisk.Substrate.CliffordSign.MeasurePrepare.cptp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.MeasurePrepare.cptp

/--
info: Obelisk.Substrate.CliffordSign.MeasurePrepare.cptp.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type} [Fintype K]
  (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K) : Obelisk.Substrate.CliffordSign.CPTP m.map
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.MeasurePrepare.cptp

/--
info: 'Obelisk.Substrate.CliffordSign.trace_mul_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_mul_im_eq_zero

/--
info: Obelisk.Substrate.CliffordSign.trace_mul_im_eq_zero.{u} {ι : Type u} [Fintype ι]
  {A B : Obelisk.Substrate.CliffordCarrier.Mat ι} (hA : Matrix.conjTranspose A = A) (hB : Matrix.conjTranspose B = B) :
  (A * B).trace.im = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_mul_im_eq_zero

/--
info: 'Obelisk.Substrate.CliffordSign.trace_mul_eq_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.trace_mul_eq_tr

/--
info: Obelisk.Substrate.CliffordSign.trace_mul_eq_tr.{u} {ι : Type u} [Fintype ι]
  {A B : Obelisk.Substrate.CliffordCarrier.Mat ι} (hA : Matrix.conjTranspose A = A) (hB : Matrix.conjTranspose B = B) :
  (A * B).trace = (↑(Obelisk.Substrate.CliffordCarrier.tr (A * B)) : ℂ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.trace_mul_eq_tr

/--
info: 'Obelisk.Substrate.CliffordSign.MeasurePrepare.contrast_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.MeasurePrepare.contrast_eq

/--
info: Obelisk.Substrate.CliffordSign.MeasurePrepare.contrast_eq.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  {K : Type} [Fintype K] (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K)
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (j i : Fin d) :
  Obelisk.Substrate.CliffordSign.contrast D F m.map j i =
    (↑(Fintype.card ι) : ℝ)⁻¹ * ∑ k : K, (D.q (m.E k)).2 i * (F.q (m.ρ k)).2 j
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.MeasurePrepare.contrast_eq

/--
info: 'Obelisk.Substrate.CliffordSign.MeasurePrepare.pairing_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.MeasurePrepare.pairing_le_one

/--
info: Obelisk.Substrate.CliffordSign.MeasurePrepare.pairing_le_one.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {K : Type} [Fintype K] (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K)
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) {O : Obelisk.Substrate.CliffordSign.CMat d}
  (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
  Obelisk.Substrate.CliffordSign.pairing O (Obelisk.Substrate.CliffordSign.contrast D F m.map) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.MeasurePrepare.pairing_le_one

/--
info: 'Obelisk.Substrate.CliffordSign.MeasurePrepare.nuclearNorm_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.MeasurePrepare.nuclearNorm_le_one

/--
info: Obelisk.Substrate.CliffordSign.MeasurePrepare.nuclearNorm_le_one.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {K : Type} [Fintype K] (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K)
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) :
  Obelisk.Substrate.CliffordSign.nuclearNorm (Obelisk.Substrate.CliffordSign.contrast D F m.map) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.MeasurePrepare.nuclearNorm_le_one

/--
info: structure Obelisk.Substrate.CliffordSign.SharpMixture (d : ℕ) (K : Type) [Fintype K] : Type
number of parameters: 3
fields:
  Obelisk.Substrate.CliffordSign.SharpMixture.w : K → ℝ
  Obelisk.Substrate.CliffordSign.SharpMixture.v : K → Obelisk.Substrate.CliffordCarrier.UnitAxis d
  Obelisk.Substrate.CliffordSign.SharpMixture.w_nonneg : ∀ (k : K), 0 ≤ self.w k
  Obelisk.Substrate.CliffordSign.SharpMixture.w_total : ∑ k : K, self.w k = 1
constructor:
  Obelisk.Substrate.CliffordSign.SharpMixture.mk {d : ℕ} {K : Type} [Fintype K] (w : K → ℝ)
    (v : K → Obelisk.Substrate.CliffordCarrier.UnitAxis d) (w_nonneg : ∀ (k : K), 0 ≤ w k)
    (w_total : ∑ k : K, w k = 1) : Obelisk.Substrate.CliffordSign.SharpMixture d K
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SharpMixture

/--
info: def Obelisk.Substrate.CliffordSign.SharpMixture.contrastMatrix : {d : ℕ} →
  {K : Type} →
    [inst : Fintype K] → Obelisk.Substrate.CliffordSign.SharpMixture d K → Obelisk.Substrate.CliffordSign.CMat d :=
fun {d : ℕ} {K : Type} [Fintype K] (S : Obelisk.Substrate.CliffordSign.SharpMixture d K) =>
  (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) fun (j i : Fin d) =>
    ∑ k : K,
      S.w k *
        ((↑(S.v k) : Obelisk.Substrate.CliffordCarrier.Contrast d) j *
          (↑(S.v k) : Obelisk.Substrate.CliffordCarrier.Contrast d) i)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SharpMixture.contrastMatrix

/--
info: 'Obelisk.Substrate.CliffordSign.signedAxis_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signedAxis_unit

/--
info: Obelisk.Substrate.CliffordSign.signedAxis_unit {d : ℕ} (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (b : Bool) :
  Obelisk.Substrate.CliffordCarrier.dot
      (↑(Obelisk.Substrate.CliffordCarrier.signedAxis v b) : Obelisk.Substrate.CliffordCarrier.Contrast d)
      (↑(Obelisk.Substrate.CliffordCarrier.signedAxis v b) : Obelisk.Substrate.CliffordCarrier.Contrast d) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signedAxis_unit

/--
info: 'Obelisk.Substrate.CliffordSign.signedAxis_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signedAxis_mul

/--
info: Obelisk.Substrate.CliffordSign.signedAxis_mul {d : ℕ} (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (b : Bool)
  (i j : Fin d) :
  (↑(Obelisk.Substrate.CliffordCarrier.signedAxis v b) : Obelisk.Substrate.CliffordCarrier.Contrast d) j *
      (↑(Obelisk.Substrate.CliffordCarrier.signedAxis v b) : Obelisk.Substrate.CliffordCarrier.Contrast d) i =
    (↑v : Obelisk.Substrate.CliffordCarrier.Contrast d) j * (↑v : Obelisk.Substrate.CliffordCarrier.Contrast d) i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signedAxis_mul

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.proj_add_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.proj_add_neg

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.proj_add_neg.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (u : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  D.proj u + D.proj (-u) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.proj_add_neg

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.proj_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.proj_psd

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.proj_psd.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (u : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (hu : Obelisk.Substrate.CliffordCarrier.dot u u = 1) : Matrix.PosSemidef (D.proj u)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.proj_psd

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.tr_proj_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.tr_proj_gen

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.tr_proj_gen.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (u : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (i : Fin d) :
  Obelisk.Substrate.CliffordCarrier.tr (D.proj u * Obelisk.Substrate.CliffordSign.gen D i) =
    (↑(Fintype.card ι) : ℝ) * u i / 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.tr_proj_gen

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.trace_Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.trace_Phi

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.trace_Phi.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (z : Obelisk.Substrate.CliffordCarrier.Boundary d) : Matrix.trace (D.Phi z) = (↑z.1 : ℂ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.trace_Phi

/--
info: def Obelisk.Substrate.CliffordSign.SharpMixture.realize.{u} : {d : ℕ} →
  {ι : Type u} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        [Nonempty ι] →
          {K : Type} →
            [inst_3 : Fintype K] →
              Obelisk.Substrate.CliffordSign.SharpMixture d K →
                Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
                  Obelisk.Substrate.CliffordSign.MeasurePrepare ι (K × Bool) :=
fun {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Type} [Fintype K]
    (S : Obelisk.Substrate.CliffordSign.SharpMixture d K) (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) =>
  {
    E := fun (p : K × Bool) =>
      S.w p.1 •
        D.proj
          (↑(Obelisk.Substrate.CliffordCarrier.signedAxis (S.v p.1) p.2) :
            Obelisk.Substrate.CliffordCarrier.Contrast d),
    ρ := fun (p : K × Bool) =>
      D.Phi
        (1,
          (↑(Obelisk.Substrate.CliffordCarrier.signedAxis (S.v p.1) p.2) :
            Obelisk.Substrate.CliffordCarrier.Contrast d)),
    E_psd := ⋯, ρ_psd := ⋯, E_total := ⋯, ρ_trace := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SharpMixture.realize

/--
info: 'Obelisk.Substrate.CliffordSign.SharpMixture.realize_cptp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SharpMixture.realize_cptp

/--
info: Obelisk.Substrate.CliffordSign.SharpMixture.realize_cptp.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {K : Type} [Fintype K] (S : Obelisk.Substrate.CliffordSign.SharpMixture d K)
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) : Obelisk.Substrate.CliffordSign.CPTP (S.realize D).map
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SharpMixture.realize_cptp

/--
info: 'Obelisk.Substrate.CliffordSign.SharpMixture.realize_qfactoring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SharpMixture.realize_qfactoring

/--
info: Obelisk.Substrate.CliffordSign.SharpMixture.realize_qfactoring.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {K : Type} [Fintype K] (S : Obelisk.Substrate.CliffordSign.SharpMixture d K)
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) :
  Obelisk.Substrate.CliffordSign.QFactoring D (S.realize D).map
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SharpMixture.realize_qfactoring

/--
info: 'Obelisk.Substrate.CliffordSign.SharpMixture.contrast_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SharpMixture.contrast_realize

/--
info: Obelisk.Substrate.CliffordSign.SharpMixture.contrast_realize.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {K : Type} [Fintype K] (S : Obelisk.Substrate.CliffordSign.SharpMixture d K)
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) :
  Obelisk.Substrate.CliffordSign.contrast D D (S.realize D).map = S.contrastMatrix
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SharpMixture.contrast_realize

/--
info: 'Obelisk.Substrate.CliffordSign.SharpMixture.first_order_sufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SharpMixture.first_order_sufficient

/--
info: Obelisk.Substrate.CliffordSign.SharpMixture.first_order_sufficient.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {K : Type} [Fintype K] (S : Obelisk.Substrate.CliffordSign.SharpMixture d K)
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) :
  Obelisk.Substrate.CliffordSign.CPTP (S.realize D).map ∧
    Obelisk.Substrate.CliffordSign.QFactoring D (S.realize D).map ∧
      Obelisk.Substrate.CliffordSign.contrast D D (S.realize D).map = S.contrastMatrix ∧
        Obelisk.Substrate.CliffordSign.nuclearNorm S.contrastMatrix ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SharpMixture.first_order_sufficient

/--
info: def Obelisk.Substrate.CliffordSign.ludersMap.{u} : {d : ℕ} →
  {ι : Type u} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordSign.ChannelMap ι :=
fun {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (u : Obelisk.Substrate.CliffordCarrier.Contrast d) =>
  LinearMap.mulLeft ℂ (D.proj u) ∘ₗ LinearMap.mulRight ℂ (D.proj u)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.ludersMap

/--
info: 'Obelisk.Substrate.CliffordSign.ludersMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.ludersMap_apply

/--
info: Obelisk.Substrate.CliffordSign.ludersMap_apply.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (u : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (Obelisk.Substrate.CliffordSign.ludersMap D u :
        Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι)
      A =
    D.luders u A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.ludersMap_apply

/--
info: 'Obelisk.Substrate.CliffordSign.contrast_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.contrast_add

/--
info: Obelisk.Substrate.CliffordSign.contrast_add.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (L₁ L₂ : Obelisk.Substrate.CliffordSign.ChannelMap ι) :
  Obelisk.Substrate.CliffordSign.contrast D F (L₁ + L₂) =
    Obelisk.Substrate.CliffordSign.contrast D F L₁ + Obelisk.Substrate.CliffordSign.contrast D F L₂
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.contrast_add

/--
info: 'Obelisk.Substrate.CliffordSign.contrast_ludersMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.contrast_ludersMap

/--
info: Obelisk.Substrate.CliffordSign.contrast_ludersMap.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (u : Obelisk.Substrate.CliffordCarrier.UnitAxis d) :
  Obelisk.Substrate.CliffordSign.contrast D D
      (Obelisk.Substrate.CliffordSign.ludersMap D (↑u : Obelisk.Substrate.CliffordCarrier.Contrast d)) =
    (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) fun (j i : Fin d) =>
      1 / 2 *
        ((↑u : Obelisk.Substrate.CliffordCarrier.Contrast d) j * (↑u : Obelisk.Substrate.CliffordCarrier.Contrast d) i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.contrast_ludersMap

/--
info: def Obelisk.Substrate.CliffordSign.SharpMixture.single : {d : ℕ} →
  Obelisk.Substrate.CliffordCarrier.UnitAxis d → Obelisk.Substrate.CliffordSign.SharpMixture d Unit :=
fun {d : ℕ} (u : Obelisk.Substrate.CliffordCarrier.UnitAxis d) =>
  { w := fun (x : Unit) => 1, v := fun (x : Unit) => u, w_nonneg := ⋯,
    w_total := Obelisk.Substrate.CliffordSign.SharpMixture.single._proof_1 }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.SharpMixture.single

/--
info: 'Obelisk.Substrate.CliffordSign.SharpMixture.single_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.SharpMixture.single_contrast

/--
info: Obelisk.Substrate.CliffordSign.SharpMixture.single_contrast {d : ℕ} (u : Obelisk.Substrate.CliffordCarrier.UnitAxis d) :
  (Obelisk.Substrate.CliffordSign.SharpMixture.single u).contrastMatrix =
    (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) fun (j i : Fin d) =>
      (↑u : Obelisk.Substrate.CliffordCarrier.Contrast d) j * (↑u : Obelisk.Substrate.CliffordCarrier.Contrast d) i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.SharpMixture.single_contrast

/--
info: 'Obelisk.Substrate.CliffordSign.pairing_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pairing_smul

/--
info: Obelisk.Substrate.CliffordSign.pairing_smul {d : ℕ} (O M : Obelisk.Substrate.CliffordSign.CMat d) (c : ℝ) :
  Obelisk.Substrate.CliffordSign.pairing O (c • M) = c * Obelisk.Substrate.CliffordSign.pairing O M
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pairing_smul

/--
info: 'Obelisk.Substrate.CliffordSign.sharp_projection_first_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sharp_projection_first_order

/--
info: Obelisk.Substrate.CliffordSign.sharp_projection_first_order.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (u : Obelisk.Substrate.CliffordCarrier.UnitAxis d) :
  Obelisk.Substrate.CliffordSign.nuclearNorm
        (Obelisk.Substrate.CliffordSign.contrast D D
          (Obelisk.Substrate.CliffordSign.ludersMap D (↑u : Obelisk.Substrate.CliffordCarrier.Contrast d))) ≤
      1 / 2 ∧
    Obelisk.Substrate.CliffordSign.contrast D D
          (Obelisk.Substrate.CliffordSign.ludersMap D (↑u : Obelisk.Substrate.CliffordCarrier.Contrast d) +
            Obelisk.Substrate.CliffordSign.ludersMap D
              (↑(Obelisk.Substrate.CliffordCarrier.signedAxis u false) :
                Obelisk.Substrate.CliffordCarrier.Contrast d)) =
        Obelisk.Substrate.CliffordSign.contrast D D
          ((Obelisk.Substrate.CliffordSign.SharpMixture.single u).realize D).map ∧
      Obelisk.Substrate.CliffordSign.nuclearNorm
          (Obelisk.Substrate.CliffordSign.contrast D D
            (Obelisk.Substrate.CliffordSign.ludersMap D (↑u : Obelisk.Substrate.CliffordCarrier.Contrast d) +
              Obelisk.Substrate.CliffordSign.ludersMap D
                (↑(Obelisk.Substrate.CliffordCarrier.signedAxis u false) :
                  Obelisk.Substrate.CliffordCarrier.Contrast d))) ≤
        1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sharp_projection_first_order

/--
info: 'Obelisk.Substrate.CliffordSign.threshold_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.threshold_crossing

/--
info: Obelisk.Substrate.CliffordSign.threshold_crossing.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι} (hD : Obelisk.Substrate.CliffordSign.WordTraceless D)
  (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (M : Obelisk.Substrate.CliffordSign.CMat d)
  {O : Obelisk.Substrate.CliffordSign.CMat d} (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ)
  (h : 1 < Obelisk.Substrate.CliffordSign.pairing O M) :
  1 < Obelisk.Substrate.CliffordSign.nuclearNorm M ∧
    (∀ (L : Obelisk.Substrate.CliffordSign.ChannelMap ι),
        Obelisk.Substrate.CliffordSign.CPTP L →
          Obelisk.Substrate.CliffordSign.QFactoring D L → Obelisk.Substrate.CliffordSign.contrast D F L ≠ M) ∧
      ∀ (K : Type) [inst : Fintype K] (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K),
        Obelisk.Substrate.CliffordSign.contrast D F m.map ≠ M
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.threshold_crossing

/--
info: 'Obelisk.Substrate.CliffordSign.orthogonal_crosses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.orthogonal_crosses

/--
info: Obelisk.Substrate.CliffordSign.orthogonal_crosses {d : ℕ} {M : Obelisk.Substrate.CliffordSign.CMat d}
  (hM : M ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hd : 2 ≤ d) : 1 < Obelisk.Substrate.CliffordSign.pairing M M
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.orthogonal_crosses

/--
info: def Obelisk.Substrate.CliffordSign.planeRotation : {d : ℕ} →
  Fin d → Fin d → ℝ → ℝ → Obelisk.Substrate.CliffordSign.CMat d :=
fun {d : ℕ} (i j : Fin d) (c s : ℝ) =>
  1 + (c - 1) • (Matrix.single i i 1 + Matrix.single j j 1) + s • (Matrix.single j i 1 - Matrix.single i j 1)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.planeRotation

/--
info: def Obelisk.Substrate.CliffordSign.braidStep : {d : ℕ} → Fin d → Fin d → Obelisk.Substrate.CliffordSign.CMat d :=
fun {d : ℕ} (i j : Fin d) => Obelisk.Substrate.CliffordSign.planeRotation i j 0 1
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.braidStep

/--
info: 'Obelisk.Substrate.CliffordSign.planeRotation_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.planeRotation_orthogonal

/--
info: Obelisk.Substrate.CliffordSign.planeRotation_orthogonal {d : ℕ} {i j : Fin d} (hij : i ≠ j) {c s : ℝ}
  (hcs : c ^ 2 + s ^ 2 = 1) : Obelisk.Substrate.CliffordSign.planeRotation i j c s ∈ Matrix.orthogonalGroup (Fin d) ℝ
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.planeRotation_orthogonal

/--
info: 'Obelisk.Substrate.CliffordSign.braidStep_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.braidStep_orthogonal

/--
info: Obelisk.Substrate.CliffordSign.braidStep_orthogonal {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
  Obelisk.Substrate.CliffordSign.braidStep i j ∈ Matrix.orthogonalGroup (Fin d) ℝ
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.braidStep_orthogonal

/--
info: 'Obelisk.Substrate.CliffordSign.planeRotation_not_first_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.planeRotation_not_first_order

/--
info: Obelisk.Substrate.CliffordSign.planeRotation_not_first_order.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι}
  (hD : Obelisk.Substrate.CliffordSign.WordTraceless D) (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (hd : 2 ≤ d) {i j : Fin d} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
  1 < Obelisk.Substrate.CliffordSign.nuclearNorm (Obelisk.Substrate.CliffordSign.planeRotation i j c s) ∧
    (∀ (L : Obelisk.Substrate.CliffordSign.ChannelMap ι),
        Obelisk.Substrate.CliffordSign.CPTP L →
          Obelisk.Substrate.CliffordSign.QFactoring D L →
            Obelisk.Substrate.CliffordSign.contrast D F L ≠ Obelisk.Substrate.CliffordSign.planeRotation i j c s) ∧
      ∀ (K : Type) [inst : Fintype K] (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K),
        Obelisk.Substrate.CliffordSign.contrast D F m.map ≠ Obelisk.Substrate.CliffordSign.planeRotation i j c s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.planeRotation_not_first_order

/--
info: 'Obelisk.Substrate.CliffordSign.braidStep_not_first_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.braidStep_not_first_order

/--
info: Obelisk.Substrate.CliffordSign.braidStep_not_first_order.{u} {d : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] {D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι}
  (hD : Obelisk.Substrate.CliffordSign.WordTraceless D) (F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (hd : 2 ≤ d) {i j : Fin d} (hij : i ≠ j) :
  1 < Obelisk.Substrate.CliffordSign.nuclearNorm (Obelisk.Substrate.CliffordSign.braidStep i j) ∧
    (∀ (L : Obelisk.Substrate.CliffordSign.ChannelMap ι),
        Obelisk.Substrate.CliffordSign.CPTP L →
          Obelisk.Substrate.CliffordSign.QFactoring D L →
            Obelisk.Substrate.CliffordSign.contrast D F L ≠ Obelisk.Substrate.CliffordSign.braidStep i j) ∧
      ∀ (K : Type) [inst : Fintype K] (m : Obelisk.Substrate.CliffordSign.MeasurePrepare ι K),
        Obelisk.Substrate.CliffordSign.contrast D F m.map ≠ Obelisk.Substrate.CliffordSign.braidStep i j
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.braidStep_not_first_order

/--
info: 'Obelisk.Substrate.CliffordSign.xor_single_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.xor_single_zero_one

/--
info: Obelisk.Substrate.CliffordSign.xor_single_zero_one :
  Obelisk.Substrate.CliffordSign.xorMask (Obelisk.Substrate.CliffordSign.singletonMask 0)
      (Obelisk.Substrate.CliffordSign.singletonMask 1) =
    Obelisk.Substrate.CliffordSign.fullMask 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.xor_single_zero_one

/--
info: 'Obelisk.Substrate.CliffordSign.two_axis_fermion_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.two_axis_fermion_transfer

/--
info: Obelisk.Substrate.CliffordSign.two_axis_fermion_transfer.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData 2 ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) {p : ℝ}
  (h0 : p ≤ Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask 0))
  (h1 : p ≤ Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask 1)) :
  2 * p - 1 ≤ Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.fullMask 2) ∧
    4 * (Obelisk.Substrate.CliffordSign.channelSignLaw D F L hL).mass (Obelisk.Substrate.CliffordSign.fullMask 2) =
        1 - Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask 0) -
            Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask 1) +
          Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.fullMask 2) ∧
      0 ≤ (Obelisk.Substrate.CliffordSign.channelSignLaw D F L hL).mass (Obelisk.Substrate.CliffordSign.fullMask 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.two_axis_fermion_transfer

/--
info: 'Obelisk.Substrate.CliffordSign.two_axis_fermion_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.two_axis_fermion_positive

/--
info: Obelisk.Substrate.CliffordSign.two_axis_fermion_positive.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData 2 ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) {p : ℝ} (hp : 1 / 2 < p)
  (h0 : p ≤ Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask 0))
  (h1 : p ≤ Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask 1)) :
  0 < 2 * p - 1 ∧ 0 < Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.fullMask 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.two_axis_fermion_positive

/--
info: 'Obelisk.Substrate.CliffordSign.two_axis_fermion_lossless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.two_axis_fermion_lossless

/--
info: Obelisk.Substrate.CliffordSign.two_axis_fermion_lossless.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D F : Obelisk.Substrate.CliffordCarrier.BalancedData 2 ι) (L : Obelisk.Substrate.CliffordSign.ChannelMap ι)
  (hL : Obelisk.Substrate.CliffordSign.CPTP L)
  (h0 : Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask 0) = 1)
  (h1 : Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask 1) = 1) :
  Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.fullMask 2) = 1 ∧
    (Obelisk.Substrate.CliffordSign.channelSignLaw D F L hL).mass (Obelisk.Substrate.CliffordSign.fullMask 2) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.two_axis_fermion_lossless

/--
info: def Obelisk.Substrate.CliffordSign.edgeLaw : (p : ℝ) → 0 ≤ p → p ≤ 1 → Obelisk.Substrate.CliffordSign.Law 2 :=
fun (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) =>
  {
    mass := fun (s : Obelisk.Substrate.CliffordSign.Mask 2) =>
      if s = Obelisk.Substrate.CliffordSign.zeroMask 2 then p
      else if s = Obelisk.Substrate.CliffordSign.fullMask 2 then 0 else (1 - p) / 2,
    nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.edgeLaw

/--
info: 'Obelisk.Substrate.CliffordSign.edgeLaw_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.edgeLaw_moments

/--
info: Obelisk.Substrate.CliffordSign.edgeLaw_moments (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.edgeLaw p hp0 hp1).mass
        (Obelisk.Substrate.CliffordSign.singletonMask 0) =
      p ∧
    Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.edgeLaw p hp0 hp1).mass
          (Obelisk.Substrate.CliffordSign.singletonMask 1) =
        p ∧
      Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.edgeLaw p hp0 hp1).mass
          (Obelisk.Substrate.CliffordSign.fullMask 2) =
        2 * p - 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.edgeLaw_moments

/--
info: 'Obelisk.Substrate.CliffordSign.two_axis_fermion_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.two_axis_fermion_sharp

/--
info: Obelisk.Substrate.CliffordSign.two_axis_fermion_sharp (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
  have D := Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2;
  Obelisk.Substrate.CliffordSign.CPTP
      (Obelisk.Substrate.CliffordSign.multiplier D D (Obelisk.Substrate.CliffordSign.edgeLaw p hp0 hp1)) ∧
    Obelisk.Substrate.CliffordSign.transfer D D
          (Obelisk.Substrate.CliffordSign.multiplier D D (Obelisk.Substrate.CliffordSign.edgeLaw p hp0 hp1))
          (Obelisk.Substrate.CliffordSign.singletonMask 0) =
        p ∧
      Obelisk.Substrate.CliffordSign.transfer D D
            (Obelisk.Substrate.CliffordSign.multiplier D D (Obelisk.Substrate.CliffordSign.edgeLaw p hp0 hp1))
            (Obelisk.Substrate.CliffordSign.singletonMask 1) =
          p ∧
        Obelisk.Substrate.CliffordSign.transfer D D
            (Obelisk.Substrate.CliffordSign.multiplier D D (Obelisk.Substrate.CliffordSign.edgeLaw p hp0 hp1))
            (Obelisk.Substrate.CliffordSign.fullMask 2) =
          2 * p - 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.two_axis_fermion_sharp

/--
info: 'Obelisk.Substrate.CliffordSign.transfer_full_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.transfer_full_cube

/--
info: Obelisk.Substrate.CliffordSign.transfer_full_cube
  (L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index 2)) :
  Obelisk.Substrate.CliffordSign.transfer (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2)
      (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube 2) L (Obelisk.Substrate.CliffordSign.fullMask 2) =
    1 / 4 *
      Obelisk.Substrate.CliffordCarrier.tr
        (Obelisk.Substrate.CliffordSign.W₁₂ *
          (L :
              Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2) →
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2))
            Obelisk.Substrate.CliffordSign.W₁₂)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.transfer_full_cube

/--
info: 'Obelisk.Substrate.CliffordSign.q8_fermion_necessity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.q8_fermion_necessity

/--
info: Obelisk.Substrate.CliffordSign.q8_fermion_necessity
  (L : Obelisk.Substrate.CliffordSign.ChannelMap (Obelisk.Substrate.CliffordCarrier.Cube.Index 2))
  (hL : Obelisk.Substrate.CliffordSign.CPTP L) {p : ℝ} (hp : 1 / 2 < p)
  (h0 :
    p ≤
      1 / 4 *
        Obelisk.Substrate.CliffordCarrier.tr
          (Obelisk.Substrate.CliffordSign.Γ 0 *
            (L :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2) →
                  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2))
              (Obelisk.Substrate.CliffordSign.Γ 0)))
  (h1 :
    p ≤
      1 / 4 *
        Obelisk.Substrate.CliffordCarrier.tr
          (Obelisk.Substrate.CliffordSign.Γ 1 *
            (L :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2) →
                  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2))
              (Obelisk.Substrate.CliffordSign.Γ 1))) :
  2 * p - 1 ≤
      1 / 4 *
        Obelisk.Substrate.CliffordCarrier.tr
          (Obelisk.Substrate.CliffordSign.W₁₂ *
            (L :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2) →
                  Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2))
              Obelisk.Substrate.CliffordSign.W₁₂) ∧
    0 < 2 * p - 1 ∧
      (p = 1 →
        1 / 4 *
            Obelisk.Substrate.CliffordCarrier.tr
              (Obelisk.Substrate.CliffordSign.W₁₂ *
                (L :
                    Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2) →
                      Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index 2))
                  Obelisk.Substrate.CliffordSign.W₁₂) =
          1)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.q8_fermion_necessity
