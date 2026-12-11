import ObeliskV6.Analysis.Memory.FourStateOperationalBridge

/-!
# Two observable probabilities per word and preparation

The hidden model has a fixed two-row readout, a distribution for each of four preparations,
and two fixed column-stochastic transition tables. Only the two binary response probabilities
are compared to the target. No normalization row is observed.

A deterministic state embedding and retraction pad any smaller device to four states without
changing any record. The normalization row in the homogeneous formulation follows from
stochasticity. For nonzero diamond contrast the seven short words suffice for every word.
-/

namespace ObeliskV6.Analysis.Memory.FourStateRecords

open Matrix
open ObeliskV6.Analysis.Memory.FourStatePolygon
open ObeliskV6.Analysis.Memory.FourStateOperationalBound
open ObeliskV6.Analysis.Memory.FourStateOperationalBridge

noncomputable section

/-- One fixed readout, one pair of transition tables, and four preparations. -/
structure Device (n : ℕ) where
  E : Matrix (Fin 2) (Fin n) ℝ
  T : Fin 2 → Matrix (Fin n) (Fin n) ℝ
  P : Matrix (Fin n) (Fin 4) ℝ

variable {n : ℕ}

/-- Every hidden response is a binary mean, and each preparation and transition column
is a probability distribution. -/
def Device.Valid (D : Device n) : Prop :=
  (∀ i j, |D.E i j| ≤ 1) ∧ (∀ a, ColStoch (D.T a)) ∧ ColStoch D.P

/-- Probability of the positive binary outcome for setting `i` and preparation `s`. -/
def Device.prob (D : Device n) (w : List (Fin 2)) (i : Fin 2) (s : Fin 4) : ℝ :=
  (1 / 2) * (1 + (D.E * matWord D.T w * D.P) i s)

/-- Target probability, using only the two response rows of the homogeneous coordinates. -/
def targetProb (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (w : List (Fin 2)) (i : Fin 2) (s : Fin 4) : ℝ :=
  (1 / 2) * (1 + (gword G w * diamondMat l) i.succ s)

/-- One device with at most four states reproduces the 56 short-word probabilities. -/
def ShortRecords (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) : Prop :=
  ∃ n : ℕ, n ≤ 4 ∧ ∃ D : Device n, D.Valid ∧
    ∀ w ∈ shortWords, ∀ i s, D.prob w i s = targetProb G l w i s

/-- One device with at most four states reproduces the probabilities for all finite words. -/
def AllRecords (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) : Prop :=
  ∃ n : ℕ, n ≤ 4 ∧ ∃ D : Device n, D.Valid ∧
    ∀ w i s, D.prob w i s = targetProb G l w i s

private theorem stochastic_mul {p q r : ℕ}
    {A : Matrix (Fin p) (Fin q) ℝ} {B : Matrix (Fin q) (Fin r) ℝ}
    (hA : ColStoch A) (hB : ColStoch B) : ColStoch (A * B) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j)
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hA.2, one_mul, hB.2]

private def deterministic {m : ℕ} (f : Fin n → Fin m) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if i = f j then 1 else 0

private theorem deterministic_stochastic {m : ℕ} (f : Fin n → Fin m) :
    ColStoch (deterministic f) := by
  constructor
  · intro i j
    simp only [deterministic, Matrix.of_apply]
    split <;> norm_num
  · intro j
    simp [deterministic]

private theorem mul_deterministic {m k : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (f : Fin n → Fin m) (i : Fin k) (j : Fin n) :
    (A * deterministic f) i j = A i (f j) := by
  simp [Matrix.mul_apply, deterministic]

/-- Embed a device in a larger state space. The preparations are supported on the original
states. A retraction assigns legal transition and readout columns even on the unused states. -/
theorem pad {m : ℕ} (hn : n ≤ m) (D : Device n) (hD : D.Valid) :
    ∃ D' : Device m, D'.Valid ∧ ∀ w i s, D'.prob w i s = D.prob w i s := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h := hD.2.2.2 0
    simp at h
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  let e : Fin n → Fin m := Fin.castLE hn
  let f : Fin m → Fin n := Function.invFun e
  have hfe : Function.LeftInverse f e :=
    Function.leftInverse_invFun (Fin.castLE_injective hn)
  let J := deterministic e
  let R := deterministic f
  have hJ : ColStoch J := deterministic_stochastic e
  have hR : ColStoch R := deterministic_stochastic f
  have hRJ : R * J = 1 := by
    ext i j
    rw [mul_deterministic]
    simp [R, deterministic, hfe j, Matrix.one_apply]
  let D' : Device m := ⟨D.E * R, fun a => J * D.T a * R, J * D.P⟩
  refine ⟨D', ⟨?_, fun a => stochastic_mul (stochastic_mul hJ (hD.2.1 a)) hR,
    stochastic_mul hJ hD.2.2⟩, ?_⟩
  · intro i j
    change |(D.E * deterministic f) i j| ≤ 1
    rw [mul_deterministic]
    exact hD.1 i (f j)
  have hw (w : List (Fin 2)) : matWord D'.T w * J = J * matWord D.T w := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [matWord_cons, matWord_cons, Matrix.mul_assoc, ih]
      change J * D.T a * R * (J * matWord D.T w) = _
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (J * D.T a) R J, hRJ, Matrix.mul_one,
        Matrix.mul_assoc]
  intro w i s
  unfold Device.prob
  change (1 / 2 : ℝ) * (1 + (D.E * R * matWord D'.T w * (J * D.P)) i s) = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (D.E * R) _ J, hw, ← Matrix.mul_assoc,
    Matrix.mul_assoc D.E R J, hRJ, Matrix.mul_one]

private theorem word_stochastic (T : Fin 2 → Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin 4) ℝ} (hT : ∀ a, ColStoch (T a)) (hP : ColStoch P)
    (w : List (Fin 2)) : ColStoch (matWord T w * P) := by
  induction w with
  | nil => simpa using hP
  | cons a w ih =>
    rw [matWord_cons, Matrix.mul_assoc]
    exact stochastic_mul (hT a) ih

/-- Validity of the device suffices for all its binary probabilities to be in range. -/
theorem Device.prob_mem_Icc (D : Device n) (hD : D.Valid) (w : List (Fin 2))
    (i : Fin 2) (s : Fin 4) : D.prob w i s ∈ Set.Icc (0 : ℝ) 1 := by
  let Q := matWord D.T w * D.P
  have hQ : ColStoch Q := word_stochastic _ hD.2.1 hD.2.2 w
  have h : |(D.E * Q) i s| ≤ 1 := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ j, |D.E i j * Q j s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, Q j s := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hQ.1 j s)]
        exact mul_le_of_le_one_left (hQ.1 j s) (hD.1 i j)
      _ = 1 := hQ.2 s
  rw [Device.prob, Matrix.mul_assoc]
  change (1 / 2 : ℝ) * (1 + (D.E * Q) i s) ∈ Set.Icc 0 1
  constructor <;> linarith [abs_le.mp h]

private def homogeneous (D : Device 4) : Model :=
  ⟨Matrix.of (Matrix.vecCons (fun _ => (1 : ℝ)) D.E), D.T, D.P⟩

private def observable (M : Model) : Device 4 :=
  ⟨Matrix.of (fun i j => M.W i.succ j), M.T, M.P⟩

private theorem homogeneous_readout (D : Device 4) (hD : D.Valid) :
    BoundedReadout (homogeneous D).W :=
  fun j => ⟨rfl, hD.1 0 j, hD.1 1 j⟩

private theorem observable_valid (M : Model) (hW : BoundedReadout M.W)
    (hT : ∀ a, ColStoch (M.T a)) (hP : ColStoch M.P) : (observable M).Valid := by
  refine ⟨?_, hT, hP⟩
  intro i j
  fin_cases i
  · exact (hW j).2.1
  · exact (hW j).2.2

private theorem hidden_zero (M : Model) (hW : BoundedReadout M.W)
    (hT : ∀ a, ColStoch (M.T a)) (hP : ColStoch M.P)
    (w : List (Fin 2)) (s : Fin 4) : M.record w 0 s = 1 := by
  rw [Model.record, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [fun j => (hW j).1, one_mul]
  exact (word_stochastic _ hT hP w).2 s

private theorem target_zero (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (hG : ∀ a j, G a 0 j = if j = 0 then 1 else 0)
    (w : List (Fin 2)) (s : Fin 4) : (gword G w * diamondMat l) 0 s = 1 := by
  rw [← matWord_eq_gword]
  induction w with
  | nil =>
    rw [matWord_nil, Matrix.one_mul]
    fin_cases s <;> rfl
  | cons a w ih =>
    rw [matWord_cons, Matrix.mul_assoc, Matrix.mul_apply]
    simp [hG, ih]

private theorem observable_prob (M : Model) (w : List (Fin 2)) (i : Fin 2) (s : Fin 4) :
    (observable M).prob w i s = (1 / 2) * (1 + M.record w i.succ s) := by
  simp only [Device.prob, observable, Model.record, Matrix.mul_apply, Matrix.of_apply,
    matWord_eq_word]

/-- The homogeneous record equation for one word is equivalent to its eight observable
probabilities. The row with index zero is forced on each side. -/
private theorem equation_iff (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (hG : ∀ a j, G a 0 j = if j = 0 then 1 else 0)
    (M : Model) (hW : BoundedReadout M.W) (hT : ∀ a, ColStoch (M.T a)) (hP : ColStoch M.P)
    (w : List (Fin 2)) :
    M.record w = gword G w * diamondMat l ↔
      ∀ i s, (observable M).prob w i s = targetProb G l w i s := by
  constructor
  · intro h i s
    rw [observable_prob, h, targetProb]
  · intro h
    ext i s
    cases i using Fin.cases with
    | zero => rw [hidden_zero M hW hT hP, target_zero G l hG]
    | succ i =>
      have hi := h i s
      rw [observable_prob, targetProb] at hi
      linarith only [hi]

private theorem homogeneous_of_short (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (hG : ∀ a j, G a 0 j = if j = 0 then 1 else 0)
    (D : Device 4) (hD : D.Valid)
    (he : ∀ w ∈ shortWords, ∀ i s, D.prob w i s = targetProb G l w i s) :
    BoundedOperational4 G (diamondMat l) (homogeneous D) := by
  have hW := homogeneous_readout D hD
  refine ⟨hW, hD.2.1, hD.2.2, fun w hw => ?_⟩
  exact (equation_iff G l hG _ hW hD.2.1 hD.2.2 w).mpr (he w (mem_shortWords.mpr hw))

/-- A given device with at most four states that passes the short test already agrees
on all words. This holds for the original readout, transitions, and preparations. -/
theorem Device.all_of_short (D : Device n) (hn : n ≤ 4) (hD : D.Valid)
    (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (hG : ∀ a j, G a 0 j = if j = 0 then 1 else 0) (hl : l ≠ 0)
    (he : ∀ w ∈ shortWords, ∀ i s, D.prob w i s = targetProb G l w i s) :
    ∀ w i s, D.prob w i s = targetProb G l w i s := by
  obtain ⟨D', hD', hh⟩ := pad hn D hD
  obtain ⟨hW, hT, hP, hshort⟩ := homogeneous_of_short G l hG D' hD'
    (fun w hw i s => (hh w i s).trans (he w hw i s))
  intro w i s
  have heq := bounded_operational_all_words G _ (diamondMat_rank l hl) _ hshort w
  exact (hh w i s).symm.trans ((equation_iff G l hG _ hW hT hP w).mp heq i s)

/-- Matching the 56 probabilities by at most four states is equivalent to the four-state
homogeneous record condition, with no rank or invertibility assumption on the device. -/
theorem shortRecords_iff (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (hG : ∀ a j, G a 0 j = if j = 0 then 1 else 0) :
    ShortRecords G l ↔ ∃ M : Model, BoundedOperational4 G (diamondMat l) M := by
  constructor
  · rintro ⟨n, hn, D, hD, he⟩
    obtain ⟨D', hD', hh⟩ := pad hn D hD
    exact ⟨homogeneous D', homogeneous_of_short G l hG D' hD'
      (fun w hw i s => (hh w i s).trans (he w hw i s))⟩
  · rintro ⟨M, hW, hT, hP, he⟩
    refine ⟨4, le_rfl, observable M, observable_valid M hW hT hP, fun w hw => ?_⟩
    exact (equation_iff G l hG M hW hT hP w).mp (he w (mem_shortWords.mp hw))

/-- The observable short test is equivalent to the existence of a bounded invariant polygon
with at most four generators containing the preparation diamond. -/
theorem shortRecords_iff_polygon (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (hG : ∀ a j, G a 0 j = if j = 0 then 1 else 0) (hl : l ≠ 0) :
    ShortRecords G l ↔ BoundedPolygonN 4 G (diamond l) := by
  obtain ⟨hreal, hpoly⟩ := diamond_operational_iff_polygon G l hl
  exact (shortRecords_iff G l hG).trans (hreal.trans hpoly)

/-- With nonzero preparation contrast, the same test decides all-word records. -/
theorem allRecords_iff (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (hG : ∀ a j, G a 0 j = if j = 0 then 1 else 0) (hl : l ≠ 0) :
    AllRecords G l ↔ ∃ M : Model, BoundedOperational4 G (diamondMat l) M := by
  constructor
  · rintro ⟨n, hn, D, hD, he⟩
    exact (shortRecords_iff G l hG).mp ⟨n, hn, D, hD, fun w _ => he w⟩
  · rintro ⟨M, hW, hT, hP, he⟩
    refine ⟨4, le_rfl, observable M, observable_valid M hW hT hP, fun w => ?_⟩
    exact (equation_iff G l hG M hW hT hP w).mp
      (bounded_operational_all_words G _ (diamondMat_rank l hl) M he w)

end

end ObeliskV6.Analysis.Memory.FourStateRecords
