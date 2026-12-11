import Mathlib
import ObeliskV6.Analysis.Memory.ExteriorCover

/-!
# A kernel check for one bank of exact rational models

Mathlib, over `ℝ` and `ℚ`. Supports `ExteriorBank` (the BM-006 bank) and later banks of the same
kind. A model with rational entries and its rectangle of designs is an `QEntry`. The Boolean
`checkEntry` tests, in exact rational arithmetic, that the model is admissible (rows of `P, U, V`
nonnegative and summing to one, responses in `[−1, 1]`), that `b_L > 0`, and that at the three
corners `(a_L, b_L)`, `(a_U, b_L)`, `(a_L, b_U)` all 24 plus-probabilities at `λ = 1/2` are within
`B` of the target. The kernel evaluates it by `decide +kernel`; nothing is compiled.

**Proved.**
* `pred_cast`, `target_cast`: the real prediction and target of the cast model are the casts of the
  rational ones.
* `checkEntry_sound`: `checkEntry e B = true` gives `Entry.Valid (e.toEntry) B`, the hypothesis of
  `ExteriorCover.exteriorBank_of_bank`.
* `chain_covers`: a list of intervals `[l, h]` with `l₀ ≤ lo`, each next `l` at most the previous
  `h`, and the last `h ≥ hi`, covers `[lo, hi]`; `serves_of_interval`: an interval with
  `b_L h ≤ c_lo`, `c_hi ≤ b_U l` and `c_lo ≤ 1/√3 ≤ c_hi` lies in the boundary interval its entry
  serves.
-/

namespace ObeliskV6.Analysis.Memory.ExteriorCheck

open ObeliskV6.Analysis.Memory.BoundaryMemory ObeliskV6.Analysis.Memory.ExteriorCover

/-- A three-state model with rational entries. -/
structure QModel where
  P : Fin 4 → Fin 3 → ℚ
  U : Fin 3 → Fin 3 → ℚ
  V : Fin 3 → Fin 3 → ℚ
  Q : Fin 3 → Fin 2 → ℚ

/-- A rational model, its rectangle of designs, and the boundary interval it is used for. -/
structure QEntry where
  M : QModel
  aL : ℚ
  aU : ℚ
  bL : ℚ
  bU : ℚ
  il : ℚ
  ih : ℚ

def sum3 (f : Fin 3 → ℚ) : ℚ := f 0 + f 1 + f 2

def gateQ (M : QModel) : Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![fun j k => if j = k then 1 else 0, M.U, M.V]

def predQ (M : QModel) (i : Fin 4) (g : Fin 3) (c : Fin 2) : ℚ :=
  (1 + sum3 fun j => sum3 fun k => M.P i j * gateQ M g j k * M.Q k c) / 2

def uQ : Fin 4 → Fin 2 → ℚ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

def LQ (a b : ℚ) : Fin 3 → Fin 2 → Fin 2 → ℚ :=
  ![![![1, 0], ![0, 1]], ![![a, 0], ![0, -a]], ![![0, b], ![b, 0]]]

def targetQ (a b : ℚ) (i : Fin 4) (g : Fin 3) (c : Fin 2) : ℚ :=
  (1 + 1 / 2 * (uQ i 0 * LQ a b g 0 c + uQ i 1 * LQ a b g 1 c)) / 2

def fin4 : List (Fin 4) := [0, 1, 2, 3]
def fin3 : List (Fin 3) := [0, 1, 2]
def fin2 : List (Fin 2) := [0, 1]

theorem mem_fin4 (i : Fin 4) : i ∈ fin4 := by fin_cases i <;> simp [fin4]
theorem mem_fin3 (i : Fin 3) : i ∈ fin3 := by fin_cases i <;> simp [fin3]
theorem mem_fin2 (i : Fin 2) : i ∈ fin2 := by fin_cases i <;> simp [fin2]

/-- All 24 errors at the design `(a, b)` are at most `B`. -/
def cornerOK (M : QModel) (B a b : ℚ) : Bool :=
  fin4.all fun i => fin3.all fun g => fin2.all fun c =>
    decide (|predQ M i g c - targetQ a b i g c| ≤ B)

def rowOK {n : ℕ} (r : Fin n → ℚ) (l : List (Fin n)) : Bool :=
  (l.all fun j => decide (0 ≤ r j)) && decide ((l.map r).sum = 1)

def modelOK (M : QModel) : Bool :=
  (fin4.all fun i => rowOK (M.P i) fin3) && (fin3.all fun i => rowOK (M.U i) fin3) &&
    (fin3.all fun i => rowOK (M.V i) fin3) &&
    (fin3.all fun j => fin2.all fun c => decide (-1 ≤ M.Q j c ∧ M.Q j c ≤ 1))

def checkEntry (B : ℚ) (e : QEntry) : Bool :=
  modelOK e.M && decide (0 < e.bL) && decide (0 < e.bU) && cornerOK e.M B e.aL e.bL &&
    cornerOK e.M B e.aU e.bL && cornerOK e.M B e.aL e.bU

/-- BM-006's threshold `B`, the exact lower end of the balanced Gram-bound enclosure (`DesignGap.Bext`). -/
def B6 : ℚ := 1165775747724296819970738526948388924237 / 240000000000000000000000000000000000000000

/-- BM-006's rational enclosure `c_lo < 1/√3 < c_hi`. -/
def clo6 : ℚ := 10000000000000000000000000000000000000000 / 17320508075688772935274463415058723669429
def chi6 : ℚ := 2500000000000000000000000000000000000000 / 4330127018922193233818615853764680917357

/-- The endpoint patch: the rectangle contains `[c_lo, c_hi] × [c_lo/c_hi, 1]`. -/
def patchOK (clo chi : ℚ) (e : QEntry) : Bool :=
  decide (e.aL ≤ clo) && decide (chi ≤ e.aU) && decide (e.bL * chi ≤ clo) && decide (1 ≤ e.bU)

/-! ## Soundness -/

noncomputable section

def QModel.toModel (M : QModel) : Model :=
  ⟨fun i j => M.P i j, fun i j => M.U i j, fun i j => M.V i j, fun i j => M.Q i j⟩

def QEntry.toEntry (e : QEntry) : Entry :=
  ⟨e.M.toModel, e.aL, e.aU, e.bL, e.bU⟩

theorem pred_cast (M : QModel) (i : Fin 4) (g : Fin 3) (c : Fin 2) :
    pred M.toModel i g c = (predQ M i g c : ℝ) := by
  simp only [pred, predQ, sum3, Fin.sum_univ_three]
  fin_cases g <;>
    simp [gate, gateQ, QModel.toModel] <;> push_cast <;> ring

theorem target_cast (a b : ℚ) (i : Fin 4) (g : Fin 3) (c : Fin 2) :
    target a b (1 / 2) i g c = (targetQ a b i g c : ℝ) := by
  simp only [target, targetQ, Fin.sum_univ_two]
  fin_cases i <;> fin_cases g <;> fin_cases c <;> simp [u, uQ, Ltarget, LQ] <;> push_cast <;> ring

theorem cornerOK_sound (M : QModel) (B a b : ℚ) (h : cornerOK M B a b = true) :
    err a b (1 / 2) M.toModel ≤ B := by
  rw [ObeliskV6.Analysis.Memory.DesignGap.err_le_iff]
  intro i g c
  simp only [cornerOK, List.all_eq_true, decide_eq_true_eq] at h
  have := h i (mem_fin4 i) g (mem_fin3 g) c (mem_fin2 c)
  rw [pred_cast, target_cast]
  exact_mod_cast this

theorem rowOK_sound {n : ℕ} (r : Fin n → ℚ) (l : List (Fin n)) (hl : ∀ j, j ∈ l) (hnd : l.Nodup)
    (h : rowOK r l = true) : (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 := by
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun j => h.1 j (hl j), ?_⟩
  rw [← h.2]
  have : (Finset.univ : Finset (Fin n)) = l.toFinset := by ext j; simp [hl j]
  rw [this, List.sum_toFinset _ hnd]

theorem modelOK_sound (M : QModel) (h : modelOK M = true) : Admissible M.toModel := by
  simp only [modelOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hP, hU⟩, hV⟩, hQ⟩ := h
  have nd : fin3.Nodup := by decide
  have row : ∀ r : Fin 3 → ℚ, rowOK r fin3 = true →
      (∀ j, (0 : ℝ) ≤ r j) ∧ ∑ j, (r j : ℝ) = 1 := fun r hr => by
    obtain ⟨h0, h1⟩ := rowOK_sound r fin3 mem_fin3 nd hr
    exact ⟨fun j => by exact_mod_cast h0 j, by exact_mod_cast h1⟩
  refine ⟨⟨fun i j => (row _ (hP i (mem_fin4 i))).1 j, fun i => (row _ (hP i (mem_fin4 i))).2⟩,
    ⟨fun i j => (row _ (hU i (mem_fin3 i))).1 j, fun i => (row _ (hU i (mem_fin3 i))).2⟩,
    ⟨fun i j => (row _ (hV i (mem_fin3 i))).1 j, fun i => (row _ (hV i (mem_fin3 i))).2⟩,
    fun j c => ?_⟩
  obtain ⟨q0, q1⟩ := hQ j (mem_fin3 j) c (mem_fin2 c)
  show (-1 : ℝ) ≤ (M.Q j c : ℝ) ∧ (M.Q j c : ℝ) ≤ 1
  exact ⟨by exact_mod_cast q0, by exact_mod_cast q1⟩

/-- **Soundness of the kernel check.** -/
theorem checkEntry_sound (B : ℚ) (e : QEntry) (h : checkEntry B e = true) :
    e.toEntry.Valid B := by
  unfold checkEntry at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, hbL⟩, hbU⟩, c1⟩, c2⟩, c3⟩ := h
  rw [decide_eq_true_eq] at hbL hbU
  exact ⟨modelOK_sound _ hm, show (0 : ℝ) < (e.bL : ℝ) by exact_mod_cast hbL,
    show (0 : ℝ) < (e.bU : ℝ) by exact_mod_cast hbU,
    cornerOK_sound _ _ _ _ c1, cornerOK_sound _ _ _ _ c2, cornerOK_sound _ _ _ _ c3⟩

/-! ## Covering -/

/-- The intervals of a list form a chain from below `lo` to above `hi`. -/
def chainOK (lo hi : ℚ) : List QEntry → Bool
  | [] => decide (hi ≤ lo)
  | e :: es => decide (e.il ≤ lo) && decide (e.il ≤ e.ih) && chainOK e.ih hi es

theorem chain_covers' (es : List QEntry) (lo hi : ℚ) (h : chainOK lo hi es = true) (a : ℝ)
    (h1 : (lo : ℝ) ≤ a) (h2 : a ≤ hi) (hne : es = [] → (lo : ℝ) < a) :
    ∃ e ∈ es, (e.il : ℝ) ≤ a ∧ a ≤ e.ih := by
  induction es generalizing lo with
  | nil =>
    simp only [chainOK, decide_eq_true_eq] at h
    have : (hi : ℝ) ≤ lo := by exact_mod_cast h
    have := hne rfl
    linarith
  | cons e es ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, -⟩, hrest⟩ := h
    by_cases ha : a ≤ e.ih
    · exact ⟨e, List.mem_cons_self .., le_trans (by exact_mod_cast hl) h1, ha⟩
    · obtain ⟨e', he', h'⟩ := ih e.ih hrest (le_of_lt (not_le.1 ha)) (fun _ => not_le.1 ha)
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

theorem chain_covers (es : List QEntry) (lo hi : ℚ) (h : chainOK lo hi es = true)
    (hne : es ≠ []) (a : ℝ) (h1 : (lo : ℝ) ≤ a) (h2 : a ≤ hi) :
    ∃ e ∈ es, (e.il : ℝ) ≤ a ∧ a ≤ e.ih :=
  chain_covers' es lo hi h a h1 h2 (fun h' => absurd h' hne)

theorem chainOK_mono (es : List QEntry) (lo lo' hi : ℚ) (h : chainOK lo hi es = true)
    (hl : lo ≤ lo') : chainOK lo' hi es = true := by
  cases es with
  | nil => simp only [chainOK, decide_eq_true_eq] at h ⊢; linarith
  | cons e es =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨le_trans h.1.1 hl, h.1.2⟩, h.2⟩

theorem chainOK_append (l1 l2 : List QEntry) (lo x hi : ℚ) (h1 : chainOK lo x l1 = true)
    (h2 : chainOK x hi l2 = true) : chainOK lo hi (l1 ++ l2) = true := by
  induction l1 generalizing lo with
  | nil =>
    simp only [chainOK, decide_eq_true_eq] at h1
    exact chainOK_mono l2 x lo hi h2 h1
  | cons e es ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, List.cons_append] at h1 ⊢
    exact ⟨h1.1, ih e.ih h1.2⟩

theorem all_append (l1 l2 : List QEntry) (f : QEntry → Bool) (h1 : l1.all f = true)
    (h2 : l2.all f = true) : (l1 ++ l2).all f = true := by
  rw [List.all_append, h1, h2]; rfl

/-- The geometric condition that an entry's interval lies in what it serves. -/
def intervalOK (clo chi : ℚ) (e : QEntry) : Bool :=
  decide (e.aL ≤ e.il) && decide (e.ih ≤ e.aU) && decide (0 < e.il) && decide (e.bL * e.ih ≤ clo) &&
    decide (chi ≤ e.bU * e.il)

theorem serves_of_interval (clo chi : ℚ) (hlo : (clo : ℝ) ≤ 1 / Real.sqrt 3)
    (hhi : 1 / Real.sqrt 3 ≤ (chi : ℝ)) (e : QEntry) (h : intervalOK clo chi e = true) (a : ℝ)
    (h1 : (e.il : ℝ) ≤ a) (h2 : a ≤ e.ih) (hbL : (0 : ℝ) < e.bL) (hbU : (0 : ℝ) < e.bU) :
    e.toEntry.Serves a := by
  simp only [intervalOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := h
  have k1' : (e.aL : ℝ) ≤ e.il := by exact_mod_cast k1
  have k2' : (e.ih : ℝ) ≤ e.aU := by exact_mod_cast k2
  have k3' : (0 : ℝ) < e.il := by exact_mod_cast k3
  have k4' : (e.bL : ℝ) * e.ih ≤ clo := by exact_mod_cast k4
  have k5' : (chi : ℝ) ≤ e.bU * e.il := by exact_mod_cast k5
  have ha : 0 < a := lt_of_lt_of_le k3' h1
  refine ⟨by simp [QEntry.toEntry]; linarith, by simp [QEntry.toEntry]; linarith, ?_, ?_⟩
  · simp only [QEntry.toEntry]
    rw [div_le_iff₀ hbU]
    nlinarith
  · simp only [QEntry.toEntry]
    rw [le_div_iff₀ hbL]
    nlinarith

theorem serves_of_patch (clo chi : ℚ) (hlo : (clo : ℝ) ≤ 1 / Real.sqrt 3) (e : QEntry)
    (h : patchOK clo chi e = true) (hbL : (0 : ℝ) < e.bL) (a : ℝ) (h1 : 1 / Real.sqrt 3 ≤ a)
    (h2 : a ≤ chi) : e.toEntry.Serves a := by
  simp only [patchOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
  have k1' : (e.aL : ℝ) ≤ clo := by exact_mod_cast k1
  have k2' : (chi : ℝ) ≤ e.aU := by exact_mod_cast k2
  have k3' : (e.bL : ℝ) * chi ≤ clo := by exact_mod_cast k3
  have k4' : (1 : ℝ) ≤ e.bU := by exact_mod_cast k4
  have hc : 0 < 1 / Real.sqrt 3 := by positivity
  refine ⟨by simp [QEntry.toEntry]; linarith, by simp [QEntry.toEntry]; linarith, ?_, ?_⟩
  · simp only [QEntry.toEntry]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · simp only [QEntry.toEntry]
    rw [le_div_iff₀ hbL]
    nlinarith

theorem clo6_le : (clo6 : ℝ) ≤ 1 / Real.sqrt 3 := by
  rw [le_div_iff₀ (by positivity), show ((clo6 : ℚ) : ℝ) = 10000000000000000000000000000000000000000 /
    17320508075688772935274463415058723669429 by simp [clo6]]
  rw [div_mul_eq_mul_div, div_le_one (by norm_num)]
  have : Real.sqrt 3 ≤ 17320508075688772935274463415058723669429 / 10000000000000000000000000000000000000000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith

theorem chi6_ge : 1 / Real.sqrt 3 ≤ (chi6 : ℝ) := by
  rw [div_le_iff₀ (by positivity), show ((chi6 : ℚ) : ℝ) = 2500000000000000000000000000000000000000 /
    4330127018922193233818615853764680917357 by simp [chi6]]
  have : 4330127018922193233818615853764680917357 / 2500000000000000000000000000000000000000 ≤ Real.sqrt 3 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  linarith

theorem B6_eq : (B6 : ℝ) = ObeliskV6.Analysis.Memory.DesignGap.Bext := by
  simp [B6, ObeliskV6.Analysis.Memory.DesignGap.Bext]

end

end ObeliskV6.Analysis.Memory.ExteriorCheck
