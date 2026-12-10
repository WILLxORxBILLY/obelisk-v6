import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/StateLaw.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The State Law (RULES.md §C)

Sources: S28 items 2–3, S41, S42; Will's answers of 2026-10-11 recorded in GAPS.md:
G01 (a known positive L2 means the window's A is operative), G02 (an incompatible pairing is
contradictory data and gets no verdict), G03 (L2 ∈ [0,1]), G05 (W = (t′, t]), G06 (one
invocation per window), G11 (normalization properties), G12 (a shrinking gap is positive),
G13 (records taken as shown), G14 (L2 received), G16 (the two end records).

Status: approved encoding, not ratified. Will approved the formal encoding in five items (S52,
2026-10-11/12, [the owner's words; kept in the source repository]); the original header said
[the owner's words; kept in the source repository]; tracker #107) changed only
this status paragraph. The original is kept byte-for-byte at
`history/2026-10-29-canonicle-originals/Obelisk/StateLaw.lean`. No axioms are declared in this
file; every result is proved from definitions. L2 is received, never computed here, as Will
confirmed on 2026-10-29 (W-055: [the owner's words; kept in the source repository]); `WindowData.L2` already encodes
exactly that.
-/

namespace ObeliskV1

/-- Known L2 values lie in `[0,1]` (G03). -/
abbrev L2Val := Set.Icc (0 : ℝ) 1

/-- What any normalization must do (S20; G11). No formula is selected. -/
structure Normalization where
  toFun : ℝ → ℝ
  map_zero : toFun 0 = 0
  strictMono : StrictMono toFun
  bounded : ∀ x, -1 ≤ toFun x ∧ toFun x ≤ 1

namespace Normalization

variable (n : Normalization)

theorem eq_zero_iff (x : ℝ) : n.toFun x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have := n.strictMono hlt; rw [n.map_zero] at this; linarith
    · have := n.strictMono hgt; rw [n.map_zero] at this; linarith
  · rintro rfl; exact n.map_zero

theorem pos_iff (x : ℝ) : 0 < n.toFun x ↔ 0 < x := by
  have h := n.strictMono.lt_iff_lt (a := 0) (b := x); rwa [n.map_zero] at h

theorem neg_iff (x : ℝ) : n.toFun x < 0 ↔ x < 0 := by
  have h := n.strictMono.lt_iff_lt (a := x) (b := 0); rwa [n.map_zero] at h

end Normalization

/-- A window `(t′, t]` with `t′ < t` (S42; G05). Two distinct moments are part of its type. -/
structure Window (M : Type*) [LinearOrder M] where
  start : M
  stop : M
  lt : start < stop

/-- The moments of a window: after `t′`, up to and including `t` (G05). -/
def Window.Mem {M : Type*} [LinearOrder M] (W : Window M) (s : M) : Prop :=
  W.start < s ∧ s ≤ W.stop

/-- Everything the State Law reads for one window. -/
structure WindowData (M Ax : Type*) [LinearOrder M] where
  W : Window M
  /-- The A named by the window's invocation, or none (G06). A cannot change inside a window,
  because a window carries exactly one such value. -/
  axiomA : Option Ax
  /-- L1 of an axiom at a moment (§1). There is no L1 without an axiom. -/
  L1 : Ax → M → Bool
  /-- L2 over the window: received, a known value in `[0,1]` or missing (G03, G14). -/
  L2 : Option L2Val
  /-- The gap shown by the record at `t′` and by the record at `t`, if shown (G13, G16). -/
  gapStart : Option ℝ
  gapStop : Option ℝ
  /-- Windows are cut at every change of L1 (S42). -/
  cut : ∀ a, axiomA = some a → ∀ s u, W.Mem s → W.Mem u → L1 a s = L1 a u

/-- The State Law's verdicts. Only `reading` carries numbers (S42; S28 item 2). -/
inductive Outcome
  | reading (l2 l3 v : ℝ)
  | absent
  | inoperative
  | unsigned

/-- The number a verdict carries, if any. -/
def Outcome.number : Outcome → Option ℝ
  | .reading _ _ v => some v
  | _ => none

namespace WindowData

variable {M Ax : Type*} [LinearOrder M] (D : WindowData M Ax)

/-- A is operative at every moment of the window (S42 condition 2). -/
def OpThroughout : Prop := ∃ a, D.axiomA = some a ∧ ∀ s, D.W.Mem s → D.L1 a s = true

/-- A is fixed but not operative at some moment of the window (S42, Inoperative). -/
def OffSomewhere : Prop := ∃ a, D.axiomA = some a ∧ ∃ s, D.W.Mem s ∧ D.L1 a s = false

/-- L2 is known and positive (S42 condition 3). -/
def L2Pos : Prop := ∃ x : L2Val, D.L2 = some x ∧ 0 < (x : ℝ)

/-- L2 is known to be zero. -/
def L2Zero : Prop := ∃ x : L2Val, D.L2 = some x ∧ (x : ℝ) = 0

/-- Raw signed change: earlier gap minus later gap, so a shrinking gap is positive (G12, G16). -/
def rawChange : Option ℝ :=
  match D.gapStart, D.gapStop with
  | some g₀, some g₁ => some (g₀ - g₁)
  | _, _ => none

/-- L3 over the window (S20, S26, S27). -/
def L3 (n : Normalization) : Option ℝ := D.rawChange.map n.toFun

/-- L3 is readable from the records at `t′` and `t` (S42 condition 4; G16). -/
def L3Readable : Prop := D.rawChange ≠ none

/-- Reading(W) is defined (S42). -/
def ReadingDefined : Prop := D.axiomA ≠ none ∧ D.OpThroughout ∧ D.L2Pos ∧ D.L3Readable

/-- The incompatible pairings: L1 = 1 with known L2 = 0 (S28 item 3), and L1 = 0 with known
positive L2 (G01). -/
def Incompatible : Prop := (D.OpThroughout ∧ D.L2Zero) ∨ (D.OffSomewhere ∧ D.L2Pos)

/-- The window's observations do not contradict each other (G02). -/
def WellFormed : Prop := ¬ D.Incompatible

/-- S42's clause for Absent. -/
def IsAbsent : Prop := D.axiomA = none
/-- S42's clause for Inoperative. -/
def IsInoperative : Prop := D.axiomA ≠ none ∧ D.OffSomewhere ∧ ¬ D.L2Pos
/-- S42's clause for Unsigned: L2 or L3 evidence missing or unreadable. -/
def IsUnsigned : Prop := D.axiomA ≠ none ∧ D.OpThroughout ∧ (D.L2 = none ∨ ¬ D.L3Readable)

open Classical in
/-- **The State Law** as a definition (RULES §C). -/
noncomputable def outcome (n : Normalization) : Outcome :=
  match D.axiomA with
  | none => .absent
  | some _ =>
    if D.OpThroughout then
      match D.L2, D.L3 n with
      | some x, some y => .reading x y ((x : ℝ) * y)
      | _, _ => .unsigned
    else .inoperative

/-- The type rule: only well-formed windows receive a verdict (G02). -/
noncomputable def verdict (n : Normalization) (_ : D.WellFormed) : Outcome := D.outcome n

/-! ### Basic facts -/

theorem mem_stop : D.W.Mem D.W.stop := ⟨D.W.lt, le_rfl⟩

theorem opThroughout_iff_not_off (a : Ax) (ha : D.axiomA = some a) :
    D.OpThroughout ↔ ¬ D.OffSomewhere := by
  constructor
  · rintro ⟨a', ha', h⟩ ⟨b, hb, s, hs, hf⟩
    rw [ha'] at hb; cases hb
    simp [h s hs] at hf
  · intro hoff
    refine ⟨a, ha, fun s hs => ?_⟩
    by_contra hne
    exact hoff ⟨a, ha, s, hs, by simpa using hne⟩

/-- With the window cut at L1's changes, "L1 = 0 at some moment" is "L1 = 0 throughout" (S42). -/
theorem off_iff_all_off (a : Ax) (ha : D.axiomA = some a) :
    D.OffSomewhere ↔ ∀ s, D.W.Mem s → D.L1 a s = false := by
  constructor
  · rintro ⟨b, hb, s, hs, hf⟩ u hu
    rw [ha] at hb; cases hb
    rw [D.cut a ha u s hu hs]; exact hf
  · intro h; exact ⟨a, ha, D.W.stop, D.mem_stop, h _ D.mem_stop⟩

theorem l3Readable_iff : D.L3Readable ↔ ∃ g₀ g₁, D.gapStart = some g₀ ∧ D.gapStop = some g₁ := by
  unfold L3Readable rawChange
  rcases D.gapStart with _ | g₀ <;> rcases D.gapStop with _ | g₁ <;> simp

theorem L3_eq_some_iff (n : Normalization) (y : ℝ) :
    D.L3 n = some y ↔ ∃ r, D.rawChange = some r ∧ n.toFun r = y := by
  unfold L3; cases D.rawChange <;> simp

theorem L3_isSome_iff (n : Normalization) : D.L3 n ≠ none ↔ D.L3Readable := by
  unfold L3 L3Readable; cases D.rawChange <;> simp

/-! ### T1–T2: every well-formed window gets exactly one verdict, matching S42 clause by clause -/

theorem outcome_absent_iff (n : Normalization) : D.outcome n = .absent ↔ D.IsAbsent := by
  unfold outcome IsAbsent
  rcases h : D.axiomA with _ | a
  · simp
  · simp only [reduceCtorEq, iff_false]
    split_ifs
    · split <;> simp
    · simp

theorem outcome_inoperative_iff (n : Normalization) (wf : D.WellFormed) :
    D.outcome n = .inoperative ↔ D.IsInoperative := by
  unfold outcome IsInoperative
  rcases h : D.axiomA with _ | a
  · simp
  · have hiff := D.opThroughout_iff_not_off a h
    by_cases hop : D.OpThroughout
    · simp only [hop, ite_true]
      have : ¬ D.OffSomewhere := hiff.mp hop
      constructor
      · intro hc; split at hc <;> simp at hc
      · rintro ⟨-, hoff, -⟩; exact absurd hoff this
    · simp only [hop, ite_false, true_iff]
      have hoff : D.OffSomewhere := by
        by_contra hno; exact hop (hiff.mpr hno)
      refine ⟨by simp, hoff, fun hpos => wf (Or.inr ⟨hoff, hpos⟩)⟩

theorem outcome_unsigned_iff (n : Normalization) (_wf : D.WellFormed) :
    D.outcome n = .unsigned ↔ D.IsUnsigned := by
  unfold outcome IsUnsigned
  rcases h : D.axiomA with _ | a
  · simp
  · by_cases hop : D.OpThroughout
    · simp only [hop, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      have hL3 := D.L3_isSome_iff n
      rcases hL2 : D.L2 with _ | x <;> rcases hy : D.L3 n with _ | y
      · simp
      · simp
      · simp only [reduceCtorEq, false_or, true_iff]
        intro hr; exact (hL3.mpr hr) hy
      · simp only [reduceCtorEq, false_or, false_iff, not_not]
        exact hL3.mp (by simp [hy])
    · simp [hop]

theorem outcome_reading_iff (n : Normalization) (wf : D.WellFormed) :
    (∃ x y v, D.outcome n = .reading x y v) ↔ D.ReadingDefined := by
  unfold outcome ReadingDefined
  rcases h : D.axiomA with _ | a
  · simp
  · by_cases hop : D.OpThroughout
    · simp only [hop, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      have hL3 := D.L3_isSome_iff n
      rcases hL2 : D.L2 with _ | x <;> rcases hy : D.L3 n with _ | y
      · simp [L2Pos, hL2]
      · simp [L2Pos, hL2]
      · simp only [reduceCtorEq, exists_false, false_iff, not_and]
        intro _ hr; exact (hL3.mpr hr) hy
      · simp only [Outcome.reading.injEq, exists_and_left, exists_eq', and_true, true_iff]
        refine ⟨?_, hL3.mp (by simp [hy])⟩
        refine ⟨x, hL2, ?_⟩
        rcases lt_or_eq_of_le x.2.1 with hx | hx
        · exact hx
        · exact absurd (Or.inl ⟨hop, x, hL2, hx.symm⟩) wf
    · simp [hop]

/-- **T1.** For a well-formed window, exactly one of S42's four clauses holds. -/
theorem exactly_one (wf : D.WellFormed) :
    (D.ReadingDefined ∨ D.IsAbsent ∨ D.IsInoperative ∨ D.IsUnsigned) ∧
    ¬ (D.ReadingDefined ∧ D.IsAbsent) ∧ ¬ (D.ReadingDefined ∧ D.IsInoperative) ∧
    ¬ (D.ReadingDefined ∧ D.IsUnsigned) ∧ ¬ (D.IsAbsent ∧ D.IsInoperative) ∧
    ¬ (D.IsAbsent ∧ D.IsUnsigned) ∧ ¬ (D.IsInoperative ∧ D.IsUnsigned) := by
  -- Any normalization serves to read off the verdict; the clauses do not depend on it except
  -- through readability, which `L3_isSome_iff` shows is normalization-free.
  have n : Normalization := ⟨fun x => x / (1 + |x|), by simp, ?mono, ?bdd⟩
  case mono =>
    intro a b hab
    have ha : 0 < 1 + |a| := by positivity
    have hb : 0 < 1 + |b| := by positivity
    rw [div_lt_div_iff₀ ha hb]
    rcases le_total 0 a with h0a | ha0 <;> rcases le_total 0 b with h0b | hb0
    · rw [abs_of_nonneg h0a, abs_of_nonneg h0b]; nlinarith
    · linarith
    · rw [abs_of_nonpos ha0, abs_of_nonneg h0b]; nlinarith
    · rw [abs_of_nonpos ha0, abs_of_nonpos hb0]; nlinarith
  case bdd =>
    intro x
    have hx : 0 < 1 + |x| := by positivity
    constructor
    · rw [le_div_iff₀ hx]; cases abs_cases x <;> linarith
    · rw [div_le_iff₀ hx]; cases abs_cases x <;> linarith
  have hA := D.outcome_absent_iff n
  have hI := D.outcome_inoperative_iff n wf
  have hU := D.outcome_unsigned_iff n wf
  have hR := D.outcome_reading_iff n wf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hout : D.outcome n with
    | reading x y v => exact Or.inl (hR.mp ⟨x, y, v, hout⟩)
    | absent => exact Or.inr (Or.inl (hA.mp hout))
    | inoperative => exact Or.inr (Or.inr (Or.inl (hI.mp hout)))
    | unsigned => exact Or.inr (Or.inr (Or.inr (hU.mp hout)))
  · rintro ⟨h1, h2⟩; obtain ⟨x, y, v, e⟩ := hR.mpr h1; have := hA.mpr h2; rw [e] at this; cases this
  · rintro ⟨h1, h2⟩; obtain ⟨x, y, v, e⟩ := hR.mpr h1; have := hI.mpr h2; rw [e] at this; cases this
  · rintro ⟨h1, h2⟩; obtain ⟨x, y, v, e⟩ := hR.mpr h1; have := hU.mpr h2; rw [e] at this; cases this
  · rintro ⟨h1, h2⟩; have e := hA.mpr h1; have := hI.mpr h2; rw [e] at this; cases this
  · rintro ⟨h1, h2⟩; have e := hA.mpr h1; have := hU.mpr h2; rw [e] at this; cases this
  · rintro ⟨h1, h2⟩; have e := hI.mpr h1; have := hU.mpr h2; rw [e] at this; cases this

/-- **T2.** Only a reading has a number; absence has no number (S42; S28 item 2). -/
theorem number_isSome_iff (n : Normalization) (wf : D.WellFormed) :
    (D.outcome n).number ≠ none ↔ D.ReadingDefined := by
  rw [← D.outcome_reading_iff n wf]
  cases D.outcome n <;> simp [Outcome.number]

/-! ### T3–T6: the numbers -/

/-- **T3, T4.** In a reading, `V = L2 · L3 ∈ [−1,1]`, and `V` has the sign of `L3` (S42). -/
theorem reading_props (n : Normalization) (x y v : ℝ) (h : D.outcome n = .reading x y v) :
    v = x * y ∧ -1 ≤ v ∧ v ≤ 1 ∧ 0 < x ∧ (v = 0 ↔ y = 0) ∧ (0 < v ↔ 0 < y) ∧ (v < 0 ↔ y < 0)
    ∨ (D.OpThroughout ∧ D.L2Zero) := by
  unfold outcome at h
  rcases hA : D.axiomA with _ | a
  · simp [hA] at h
  · simp only [hA] at h
    split_ifs at h with hop
    rcases hL2 : D.L2 with _ | x' <;> rcases hy : D.L3 n with _ | y' <;> simp [hL2, hy] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨r, -, hr⟩ := (D.L3_eq_some_iff n y').mp hy
    have hyb := n.bounded r
    rw [hr] at hyb
    rcases lt_or_eq_of_le x'.2.1 with hx | hx
    · left
      have hx1 := x'.2.2
      refine ⟨rfl, by nlinarith [hyb.1, hyb.2], by nlinarith [hyb.1, hyb.2], hx, ?_, ?_, ?_⟩
      · constructor
        · intro h0; rcases mul_eq_zero.mp h0 with h0 | h0
          · linarith
          · exact h0
        · intro h0; simp [h0]
      · exact mul_pos_iff_of_pos_left hx
      · constructor
        · intro hv; by_contra hc; push Not at hc; nlinarith
        · intro hy0; nlinarith
    · right; exact ⟨hop, x', hL2, hx.symm⟩

/-- **T3, T4** for well-formed windows, where the second disjunct is excluded. -/
theorem reading_props_wf (n : Normalization) (wf : D.WellFormed) (x y v : ℝ)
    (h : D.outcome n = .reading x y v) :
    v = x * y ∧ -1 ≤ v ∧ v ≤ 1 ∧ 0 < x ∧ (v = 0 ↔ y = 0) ∧ (0 < v ↔ 0 < y) ∧ (v < 0 ↔ y < 0) := by
  rcases D.reading_props n x y v h with h' | h'
  · exact h'
  · exact absurd (Or.inl h') wf

/-- **T5.** L3 is zero exactly at zero net change (§4; G11). -/
theorem L3_eq_zero_iff (n : Normalization) :
    D.L3 n = some 0 ↔ D.rawChange = some 0 := by
  rw [D.L3_eq_some_iff]
  constructor
  · rintro ⟨r, hr, h0⟩; rw [(n.eq_zero_iff r).mp h0] at hr; exact hr
  · intro h; exact ⟨0, h, n.map_zero⟩

/-- **T6.** L3 is positive exactly when the gap shrank, i.e. earlier gap > later gap (G12). -/
theorem L3_pos_iff (n : Normalization) (g₀ g₁ : ℝ) (h₀ : D.gapStart = some g₀)
    (h₁ : D.gapStop = some g₁) :
    D.L3 n = some (n.toFun (g₀ - g₁)) ∧ (0 < n.toFun (g₀ - g₁) ↔ g₁ < g₀) := by
  refine ⟨by simp [L3, rawChange, h₀, h₁], ?_⟩
  rw [n.pos_iff]; constructor <;> intro h <;> linarith

/-! ### T7: L1 and L2 must agree (S28 item 3; G01) -/

/-- **T7.** With A fixed and L2 known, the window is well-formed iff L1 = 1 on it exactly when
L2 > 0. -/
theorem wellFormed_iff_agree (a : Ax) (ha : D.axiomA = some a) (x : L2Val) (hx : D.L2 = some x) :
    D.WellFormed ↔ (D.OpThroughout ↔ 0 < (x : ℝ)) := by
  have hiff := D.opThroughout_iff_not_off a ha
  unfold WellFormed Incompatible L2Zero L2Pos
  simp only [hx, Option.some.injEq, exists_eq_left']
  have hx0 := x.2.1
  by_cases hop : D.OpThroughout
  · have hoff : ¬ D.OffSomewhere := hiff.mp hop
    simp only [hop, true_and, hoff, false_and, or_false, true_iff]
    constructor
    · intro h; rcases lt_or_eq_of_le hx0 with h' | h'
      · exact h'
      · exact absurd h'.symm h
    · intro h h'; linarith
  · have hoff : D.OffSomewhere := by by_contra hno; exact hop (hiff.mpr hno)
    simp only [hop, false_and, hoff, true_and, false_or, false_iff, not_lt]

/-! ### T11: faithful records (G13) -/

/-- **T11.** If both end records show the true gaps, L3 is the normalized true change. -/
theorem L3_of_accurate (n : Normalization) (trueGap : M → ℝ)
    (h₀ : D.gapStart = some (trueGap D.W.start)) (h₁ : D.gapStop = some (trueGap D.W.stop)) :
    D.L3 n = some (n.toFun (trueGap D.W.start - trueGap D.W.stop)) := by
  simp [L3, rawChange, h₀, h₁]

end WindowData

end ObeliskV1
