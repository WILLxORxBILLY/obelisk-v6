import ObeliskV6.Analysis.V1.StateLaw
import ObeliskV6.Analysis.V1.Geometry

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Model.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A worked model: the theory is not vacuous (T14), and the 45° facts (T15)

Concrete windows over the moments ℕ with one axiom, one for each verdict, all well-formed.
Plus an incompatible window, which gets no verdict (G02).

Status: approved encoding, not ratified. Will approved the formal encoding in five items (S52,
2026-10-11/12, [the owner's words; kept in the source repository]); the original header said
[the owner's words; kept in the source repository]; tracker #107) changed only
this status paragraph. The original is kept byte-for-byte at
`history/2026-10-29-canonicle-originals/Obelisk/Model.lean`.
-/

namespace ObeliskV1

noncomputable section

/-- A standard normalization, used only to exhibit readings (not selected: S20, G11). -/
def stdNorm : Normalization where
  toFun x := x / (1 + |x|)
  map_zero := by simp
  strictMono := by
    intro a b hab
    have ha : 0 < 1 + |a| := by positivity
    have hb : 0 < 1 + |b| := by positivity
    rw [div_lt_div_iff₀ ha hb]
    rcases le_total 0 a with h0a | ha0 <;> rcases le_total 0 b with h0b | hb0
    · rw [abs_of_nonneg h0a, abs_of_nonneg h0b]; nlinarith
    · linarith
    · rw [abs_of_nonpos ha0, abs_of_nonneg h0b]; nlinarith
    · rw [abs_of_nonpos ha0, abs_of_nonpos hb0]; nlinarith
  bounded := by
    intro x
    have hx : 0 < 1 + |x| := by positivity
    constructor
    · rw [le_div_iff₀ hx]; cases abs_cases x <;> linarith
    · rw [div_le_iff₀ hx]; cases abs_cases x <;> linarith

def w01 : Window ℕ := ⟨0, 1, by norm_num⟩

def half : L2Val := ⟨1 / 2, by norm_num, by norm_num⟩
def zeroL2 : L2Val := ⟨0, le_refl _, by norm_num⟩

/-- A window built from: is A fixed, is it operative, L2, and the two end gaps. -/
def mk (fixed : Bool) (op : Bool) (l2 : Option L2Val) (g₀ g₁ : Option ℝ) : WindowData ℕ Unit where
  W := w01
  axiomA := if fixed then some () else none
  L1 := fun _ _ => op
  L2 := l2
  gapStart := g₀
  gapStop := g₁
  cut := by intros; rfl

/-- A reading: A fixed and operative, L2 = 1/2, the gap shrinks from 2 to 1. -/
theorem model_reading :
    (mk true true (some half) (some 2) (some 1)).WellFormed ∧
    (mk true true (some half) (some 2) (some 1)).ReadingDefined := by
  have hop : (mk true true (some half) (some 2) (some 1)).OpThroughout :=
    ⟨(), by simp [mk], fun _ _ => rfl⟩
  constructor
  · rintro (⟨-, x, hx, h0⟩ | ⟨⟨a, ha, s, hs, hf⟩, -⟩)
    · simp [mk] at hx; subst hx; simp [half] at h0
    · simp [mk] at hf
  · refine ⟨by simp [mk], hop, ⟨half, rfl, by simp [half]⟩, by simp [WindowData.L3Readable,
      WindowData.rawChange, mk]⟩

/-- Absent: no A fixed. -/
theorem model_absent : (mk false true none none none).IsAbsent := by
  simp [WindowData.IsAbsent, mk]

/-- Inoperative: A fixed, L1 = 0, L2 known zero. -/
theorem model_inoperative :
    (mk true false (some zeroL2) none none).WellFormed ∧
    (mk true false (some zeroL2) none none).IsInoperative := by
  have hoff : (mk true false (some zeroL2) none none).OffSomewhere :=
    ⟨(), by simp [mk], 1, ⟨by norm_num [mk, w01], by norm_num [mk, w01]⟩, rfl⟩
  have hnpos : ¬ (mk true false (some zeroL2) none none).L2Pos := by
    rintro ⟨x, hx, hpos⟩; simp [mk] at hx; subst hx; simp [zeroL2] at hpos
  constructor
  · rintro (⟨⟨a, ha, h⟩, -⟩ | ⟨-, hp⟩)
    · have := h 1 ⟨by norm_num [mk, w01], by norm_num [mk, w01]⟩; simp [mk] at this
    · exact hnpos hp
  · exact ⟨by simp [mk], hoff, hnpos⟩

/-- Unsigned: A fixed and operative, L2 missing. -/
theorem model_unsigned :
    (mk true true none (some 2) (some 1)).WellFormed ∧
    (mk true true none (some 2) (some 1)).IsUnsigned := by
  constructor
  · rintro (⟨-, x, hx, -⟩ | ⟨-, x, hx, -⟩) <;> simp [mk] at hx
  · exact ⟨by simp [mk], ⟨(), by simp [mk], fun _ _ => rfl⟩, Or.inl rfl⟩

/-- An incompatible window (L1 = 1 with known L2 = 0) is not well-formed, so it gets no
verdict (G02). -/
theorem model_incompatible : ¬ (mk true true (some zeroL2) (some 2) (some 1)).WellFormed := by
  intro wf; apply wf; left
  exact ⟨⟨(), by simp [mk], fun _ _ => rfl⟩, zeroL2, rfl, rfl⟩

/-- **T15.** The 45° cone: the half-angle at the apex is π/4, so the apex angle is a right
angle, and the slant from base edge to apex is √2 (facts for Will's open remark, G10). -/
theorem apex_right_angle : 2 * Real.arctan (1 / 1) = Real.pi / 2 := by
  rw [div_one, Real.arctan_one]; ring

theorem slant_sqrt_two : Real.sqrt (1 ^ 2 + 1 ^ 2) = Real.sqrt 2 := by norm_num

end

end ObeliskV1
