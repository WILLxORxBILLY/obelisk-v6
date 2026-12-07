import Obelisk.Deep.Breakthrough

/-!
# Wave 4 attack on D09 (scratch). PROPOSED, NOT Obelisk theory.

Attack point: the dossier's "full capacity needs expressions at or near A's level" is an
artefact of confining expressions to the cylinder candidate (S45: a chosen cutoff, not theory).
Without that cutoff, the same eleven-content code is realised at the MATERIAL END (height 0),
every place outside the cone. So N(2) >= 11 holds at height 0.
Definitions copied verbatim from G7.lean (no olean for G7 exists), renamed into this namespace.
-/

namespace Obelisk.Deep2.D09Attack

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

lemma inner_plane (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

theorem opp_iff (p q : Point) :
    Opp p q ↔ inner ℝ p.1 q.1 + (1 - p.2) * (1 - q.2) < 0 := by
  change inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) < 0 ↔ _
  rw [real_inner_comm, mul_comm]

def JointOpp {ι C : Type*} (pl : ι → C → Point) (c d : C) : Prop := ∃ k, Opp (pl k c) (pl k d)
def JointlyOpposed {ι C : Type*} (pl : ι → C → Point) : Prop :=
  ∀ c d, c ≠ d → JointOpp pl c d

noncomputable def mk (x y h : ℝ) : Point := (!₂[x, y], h)
@[simp] lemma mk_fst0 (x y h : ℝ) : (mk x y h).1 0 = x := by simp [mk]
@[simp] lemma mk_fst1 (x y h : ℝ) : (mk x y h).1 1 = y := by simp [mk]
@[simp] lemma mk_snd (x y h : ℝ) : (mk x y h).2 = h := rfl

lemma opp_mk (x y h x' y' h' : ℝ) :
    Opp (mk x y h) (mk x' y' h') ↔ x * x' + y * y' + (1 - h) * (1 - h') < 0 := by
  rw [opp_iff, inner_plane]; simp

lemma norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma not_mem_cone_of {p : Point} (h : (1 - p.2) ^ 2 < p.1 0 ^ 2 + p.1 1 ^ 2) : p ∉ cone := by
  rintro ⟨_, h1, hn⟩
  have := norm_sq_plane p.1
  have h0 := norm_nonneg p.1
  nlinarith [mul_nonneg (sub_nonneg.2 hn) (add_nonneg h0 (sub_nonneg.2 hn))]

def X11 : Fin 11 → ℤ := ![100, 84, 42, -14, -65, -96, -96, -65, -14, 42, 84]
def Y11 : Fin 11 → ℤ := ![0, 54, 91, 99, 76, 28, -28, -76, -99, -91, -54]

/-- Margin check on the integer tables: opposed pairs have dot product below −1. -/
theorem check11_margin : ∀ a b : Fin 11, a ≠ b →
    X11 a * X11 b + Y11 a * Y11 b < -1 ∨
    X11 (4 * a) * X11 (4 * b) + Y11 (4 * a) * Y11 (4 * b) < -1 := by
  decide +kernel

/-- Places at height 0 with raw integer horizontal coordinates. -/
noncomputable def Q11 (k : Fin 2) (a : Fin 11) : Point :=
  mk (X11 (4 ^ (k : ℕ) * a) : ℝ) (Y11 (4 ^ (k : ℕ) * a) : ℝ) 0

lemma sq_gt_one (a : Fin 11) : 1 < X11 a ^ 2 + Y11 a ^ 2 := by
  fin_cases a <;> decide

/-- **N(2) ≥ 11 at the material end.** Eleven jointly opposed contents in two spaces, every
place at height 0 and outside the cone (but outside the cylinder candidate). -/
theorem joint_capacity_two_base :
    (∀ k a, Q11 k a ∈ slab ∧ Q11 k a ∉ cone ∧ (Q11 k a).2 = 0) ∧ JointlyOpposed Q11 := by
  constructor
  · intro k a
    refine ⟨⟨by simp [Q11], by simp [Q11]⟩, ?_, by simp [Q11]⟩
    apply not_mem_cone_of
    have h := sq_gt_one (4 ^ (k : ℕ) * a)
    have h' : (1 : ℝ) < (X11 (4 ^ (k : ℕ) * a) : ℝ) ^ 2 + (Y11 (4 ^ (k : ℕ) * a) : ℝ) ^ 2 := by
      exact_mod_cast h
    simpa [Q11] using h'
  · intro a b hab
    have key : ∀ k : Fin 2, (X11 (4 ^ (k : ℕ) * a) * X11 (4 ^ (k : ℕ) * b) +
        Y11 (4 ^ (k : ℕ) * a) * Y11 (4 ^ (k : ℕ) * b) < -1) → Opp (Q11 k a) (Q11 k b) := by
      intro k hk
      rw [Q11, Q11, opp_mk]
      have hk' : ((X11 (4 ^ (k : ℕ) * a) : ℝ) * X11 (4 ^ (k : ℕ) * b) +
          (Y11 (4 ^ (k : ℕ) * a) : ℝ) * Y11 (4 ^ (k : ℕ) * b)) < -1 := by exact_mod_cast hk
      linarith
    rcases check11_margin a b hab with h0 | h1
    · exact ⟨0, key 0 (by simpa using h0)⟩
    · exact ⟨1, key 1 (by simpa using h1)⟩

end Obelisk.Deep2.D09Attack

#print axioms Obelisk.Deep2.D09Attack.joint_capacity_two_base
