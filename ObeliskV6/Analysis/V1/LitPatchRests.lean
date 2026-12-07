import Mathlib
import ObeliskV6.Analysis.V1.ConeFolds

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/LitPatchRests.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A lit patch rests: a resting state of the cone that is not level, on every lattice of 88 cells
# or more, the scale tied to the cell count (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the head session `b7231f99`, 2026-11-13),
**tracker #208**. Brief and results: `records/runs/20261113-lit-patch-rests/brief.md`,
`records/runs/20261113-lit-patch-rests/RESULTS.md`. The statement is item N2 of the second
exploration's hand-off (`records/runs/20261112-noninvertible-explorations/HANDOFF.md` on branch
`claude/thought-experiments-2-93752d` at `da7178eb`, not on `main`, tracker #195), as assessed for tracker #206. Outside the
build root (not brought in by `Obelisk.lean`): build it with `lake build ObeliskV1.LitPatchRests`;
axioms in `check/LitPatchRestsAxioms.lean`. It uses `Obelisk.ConeFolds` (C-068: `surf`, `liftB`,
`patchNum`, `fam_surf`, `famBack`, `famBack_eq`, `famBack_mono`, `famBack_nonneg`,
`fixed_of_surface`, `surface_unique`, `level_iff_patch_level`, `exK_pos`, `exLam_pos`), and through
it `Obelisk.ConeWithStores` (C-058: `coneSys`, `kEff`, `kEff_pos`), `Obelisk.WholeSystemRuns`
(`famPatch`, `answer_mono`), `Obelisk.WholeSystem` (`gfpBox`, `gfpBox_spec`) and
`Obelisk.CoupledMemory` (`answer`, `answer_of_pos`, `answer_nonneg`), and changes none.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding, and
every theorem is a research consequence with proof status only. The standing assumptions are those
of C-058 and C-068: one flat slice, sharp casting, an even split `p = 1/2`, every patch the same
family patch, every place the same answer, no drive. The store law (C-045), the answer law (C-049),
the scale `sc` and the constants (uptake `κ` with `sc n κ = 1`, loss `120/7`, gain `480/11`) are
unapproved encoding choices used as hypotheses; nothing here chooses one for the theory. Nothing
here is read as, or measures, activation. No meaning is proposed for any held item (the density
line, the room left around the cone, [the owner's words; kept in the source repository], whether arrivals add, the 45°
angle, A). Nothing here says that the resting state lasts, that it is exactly two-level, or
anything about runs. No definition is motivated by Canonicle or any other application.

*Note 2026-11-13 (agent-written; head session `b7231f99`, tracker #211; docstring only, no statement
or proof changed):* of the items listed above as held, whether arrivals add has since been answered
by Will: the surface adds up what arrives by the two arms (W-097, TC-040). C-058's summed arrivals,
used here, are that case.

## What is proved (plain words)

Fix the loss `120/7` and the gain `480/11`, and a scale and uptake with `sc n κ = 1` (for instance
`sc = 1/n`, `κ = 1`). Take `n` cells and a set `S` of `m` of them, the lit patch, with `1 ≤ m` and
`88 m ≤ n`. The low corner `L` is `9` on `S` and `0` off it; the high corner `U` is `93/10` on `S`
and `1/100` off it.

* **The surface map is order-preserving** (`surf_mono`): a profile that is larger at every cell is
  sent to one that is larger at every cell (family patch and answer, any `n ≥ 1`, any `sc, κ > 0`).
* **The low corner is pushed up** (`low_corner_up`), for any set `S` and any `n ≥ 1`: a lit cell
  receives at least what it would if every other cell were dark, and that alone sends back more
  than `9` (about `9.106`).
* **The high corner is pushed down** (`high_corner_down`) when `88 m ≤ n`: a lit cell sends back at
  most about `9.204`, a dark cell at most about `0.00993`.
* **The box is sent into itself** (`box_into_box`): every profile between `L` and `U` is sent to a
  profile between `L` and `U`.
* **A lit patch rests** (`lit_patch_rests_of_kEff`, and `lit_patch_rests` at `sc = 1/n`, `κ = 1`):
  there is a sending `e` of the whole cone that is a fixed point of its send map, lies between the
  sendings built from `L` and from `U`, is built from its own patch numbers, whose patch numbers
  solve the surface equation and lie between `L` and `U`, and that is not level.
-/

namespace ObeliskV1.LitPatchRests

open Finset
open ObeliskV1.ConeSwitch ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.InteriorStore
  ObeliskV1.CoupledMemory ObeliskV1.ConeWithStores ObeliskV1.ConeFolds

set_option linter.unusedSectionVars false

noncomputable section

variable {n : ℕ}

/-! ## 1. Profiles with two levels -/

/-- ADDED candidate encoding, adopts nothing. The profile that is `s` on the cells of `S` and `t`
on the others. -/
def twoLevel (S : Finset (Fin n)) (s t : ℝ) : Fin n → ℝ := fun k => if k ∈ S then s else t

theorem twoLevel_of_mem {S : Finset (Fin n)} {s t : ℝ} {k : Fin n} (hk : k ∈ S) :
    twoLevel S s t k = s := by simp [twoLevel, hk]

theorem twoLevel_of_not_mem {S : Finset (Fin n)} {s t : ℝ} {k : Fin n} (hk : k ∉ S) :
    twoLevel S s t k = t := by simp [twoLevel, hk]

/-- The sum over all cells of `g` at the mean of `u` and a two-level profile: the `m` cells of `S`
contribute `g ((u + s)/2)` each, the other `n − m` contribute `g ((u + t)/2)` each. -/
theorem sum_twoLevel (S : Finset (Fin n)) (g : ℝ → ℝ) (u s t : ℝ) :
    ∑ l, g ((u + twoLevel S s t l) / 2) =
      S.card * g ((u + s) / 2) + (n - S.card) * g ((u + t) / 2) := by
  have h : ∀ l : Fin n, g ((u + twoLevel S s t l) / 2) =
      g ((u + t) / 2) + (if l ∈ S then g ((u + s) / 2) - g ((u + t) / 2) else 0) := by
    intro l
    unfold twoLevel
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  ring

/-- With at most one cell in 88 in `S`, the mean of a two-level sum is at most the off value plus
one 88th of the gap. -/
theorem mean_le_of_sparse (S : Finset (Fin n)) (hn : 0 < n) (hm : 88 * S.card ≤ n) {a b : ℝ}
    (hab : b ≤ a) :
    (S.card * a + (n - S.card) * b) / (2 * n) ≤ (b + (a - b) / 88) / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (88 : ℝ) * S.card ≤ n := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right hm' (sub_nonneg.2 hab)]

/-! ## 2. The surface map is order-preserving -/

variable {sc κ lam γ : ℝ}

/-- **The family's surface map is order-preserving** on all profiles. -/
theorem surf_mono (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ) :
    Monotone (surf n sc (famPatch hκ hl) (answer γ)) := by
  intro B B' h k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fam_surf hn hsc hκ hl hγ, fam_surf hn hsc hκ hl hγ]
  apply famBack_mono (kEff_pos hn hsc hκ) hl
  · exact div_nonneg (Finset.sum_nonneg fun l _ => answer_nonneg hγ _) (by positivity)
  · gcongr with l
    exact answer_mono hγ (by linarith [h k, h l])

/-- The surface map never sends a cell below zero. -/
theorem surf_nonneg (hsc : 0 < sc) (P : Patch) (g : ℝ → ℝ) (B : Fin n → ℝ) (k : Fin n) :
    0 ≤ surf n sc P g B k :=
  div_nonneg (P.sentBack_nonneg _) (mul_nonneg hsc.le (Nat.cast_nonneg n))

/-- A sending built from a profile rises with the profile, for a rising answer. -/
theorem liftB_mono {g : ℝ → ℝ} (hg : Monotone g) {B B' : Fin n → ℝ} (h : B ≤ B') :
    liftB g B ≤ liftB g B' := by
  intro z
  simp only [liftB]
  exact hg (by linarith [h z.1.1, h z.1.2])

/-! ## 3. The corner inequalities, in exact fractions

Three of the four corner values need arithmetic; the fourth (a dark cell at the low corner is sent
to at least `0`) is `surf_nonneg`. -/

/-- A lit cell with every other cell dark: `famBack 1 (120/7) (answer (480/11) (9/2) / 2)` is at
least `9` (it is about `9.106`). -/
theorem num_low :
    (9 : ℝ) ≤ famBack 1 (120 / 7) (answer (480 / 11) (9 / 2) / 2) := by
  rw [famBack_eq, answer_of_pos (by norm_num)]
  norm_num

/-- A lit cell at the high corner, one cell in 88 lit: at most `93/10` (it is about `9.204`). -/
theorem num_high_lit :
    famBack 1 (120 / 7) ((answer (480 / 11) (931 / 200) +
      (answer (480 / 11) (93 / 10) - answer (480 / 11) (931 / 200)) / 88) / 2) ≤ 93 / 10 := by
  rw [famBack_eq, answer_of_pos (by norm_num), answer_of_pos (by norm_num)]
  norm_num

/-- A dark cell at the high corner, one cell in 88 lit: at most `1/100` (it is about `0.00993`). -/
theorem num_high_dark :
    famBack 1 (120 / 7) ((answer (480 / 11) (1 / 100) +
      (answer (480 / 11) (931 / 200) - answer (480 / 11) (1 / 100)) / 88) / 2) ≤ 1 / 100 := by
  rw [famBack_eq, answer_of_pos (by norm_num), answer_of_pos (by norm_num)]
  norm_num

/-! ## 4. The corners and the box -/

/-- The low corner lies below the high corner. -/
theorem low_le_high (S : Finset (Fin n)) : twoLevel S 9 0 ≤ twoLevel S (93 / 10) (1 / 100) := by
  intro k
  unfold twoLevel
  split_ifs <;> norm_num

section corners

variable (hsc : 0 < sc) (hκ : 0 < κ) (hk : kEff n sc κ = 1)
include hsc hκ hk

/-- **The low corner is pushed up**: `L ≤ surf L`, for any set `S` of lit cells and any `n ≥ 1`. -/
theorem low_corner_up (hn : 0 < n) (S : Finset (Fin n)) :
    twoLevel S 9 0 ≤ surf n sc (famPatch hκ exLam_pos) (answer (480 / 11)) (twoLevel S 9 0) := by
  intro k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hkS : k ∈ S
  · rw [twoLevel_of_mem hkS, fam_surf hn hsc hκ exLam_pos (by norm_num), hk]
    refine le_trans num_low (famBack_mono one_pos exLam_pos
      (by rw [answer_of_pos (by norm_num)]; norm_num) ?_)
    rw [twoLevel_of_mem hkS]
    have hterm : ∀ l, answer (480 / 11) (9 / 2) ≤ answer (480 / 11) ((9 + twoLevel S 9 0 l) / 2) := by
      intro l
      apply answer_mono (by norm_num)
      unfold twoLevel
      split_ifs <;> norm_num
    calc answer (480 / 11) (9 / 2) / 2
        = (∑ _l : Fin n, answer (480 / 11) (9 / 2)) / (2 * n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ (∑ l, answer (480 / 11) ((9 + twoLevel S 9 0 l) / 2)) / (2 * n) := by
          gcongr with l
          exact hterm l
  · rw [twoLevel_of_not_mem hkS]
    exact surf_nonneg hsc _ _ _ k

/-- **The high corner is pushed down** when at most one cell in 88 is lit: `surf U ≤ U`. -/
theorem high_corner_down (hn : 0 < n) (S : Finset (Fin n)) (hm : 88 * S.card ≤ n) :
    surf n sc (famPatch hκ exLam_pos) (answer (480 / 11)) (twoLevel S (93 / 10) (1 / 100)) ≤
      twoLevel S (93 / 10) (1 / 100) := by
  intro k
  rw [fam_surf hn hsc hκ exLam_pos (by norm_num), hk, sum_twoLevel]
  have h0 : ∀ x y : ℝ,
      0 ≤ (S.card * answer (480 / 11) x + (n - S.card) * answer (480 / 11) y) / (2 * n) := by
    intro x y
    have hc : (S.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ S).trans (Fintype.card_fin n).le
    have := answer_nonneg (γ := 480 / 11) (by norm_num) x
    have := answer_nonneg (γ := 480 / 11) (by norm_num) y
    have : (0 : ℝ) ≤ n - S.card := sub_nonneg.2 hc
    positivity
  by_cases hkS : k ∈ S
  · rw [twoLevel_of_mem hkS]
    rw [show (93 / 10 + 93 / 10 : ℝ) / 2 = 93 / 10 by norm_num,
      show (93 / 10 + 1 / 100 : ℝ) / 2 = 931 / 200 by norm_num]
    refine le_trans (famBack_mono one_pos exLam_pos (h0 _ _)
      (mean_le_of_sparse S hn hm (answer_mono (by norm_num) (by norm_num)))) num_high_lit
  · rw [twoLevel_of_not_mem hkS]
    rw [show (1 / 100 + 93 / 10 : ℝ) / 2 = 931 / 200 by norm_num,
      show (1 / 100 + 1 / 100 : ℝ) / 2 = 1 / 100 by norm_num]
    refine le_trans (famBack_mono one_pos exLam_pos (h0 _ _)
      (mean_le_of_sparse S hn hm (answer_mono (by norm_num) (by norm_num)))) num_high_dark

/-- **The box between the corners is sent into itself** when at most one cell in 88 is lit. -/
theorem box_into_box (hn : 0 < n) (S : Finset (Fin n)) (hm : 88 * S.card ≤ n)
    {B : Fin n → ℝ} (h1 : twoLevel S 9 0 ≤ B) (h2 : B ≤ twoLevel S (93 / 10) (1 / 100)) :
    twoLevel S 9 0 ≤ surf n sc (famPatch hκ exLam_pos) (answer (480 / 11)) B ∧
      surf n sc (famPatch hκ exLam_pos) (answer (480 / 11)) B ≤ twoLevel S (93 / 10) (1 / 100) :=
  have hmono := surf_mono hn hsc hκ exLam_pos (by norm_num : (0 : ℝ) ≤ 480 / 11)
  ⟨(low_corner_up hsc hκ hk hn S).trans (hmono h1),
    (hmono h2).trans (high_corner_down hsc hκ hk hn S hm)⟩

/-! ## 5. A lit patch rests -/

/-- **A lit patch rests** (N2, for any scale and uptake with `sc n κ = 1`). On `n` cells with a set
`S` of `m` lit cells, `1 ≤ m`, `88 m ≤ n`, loss `120/7` and gain `480/11`, there is a sending `e`
of the whole cone with: `e` is a fixed point of the send map; `e` lies between the sendings built
from the low corner `L` and the high corner `U`; `e` is built from its own patch numbers `B`; `B`
solves the surface equation and lies between `L` and `U`; and `e` is not level. -/
theorem lit_patch_rests_of_kEff {m : ℕ} (hm1 : 1 ≤ m) (hmn : 88 * m ≤ n) (S : Finset (Fin n))
    (hS : S.card = m) :
    ∃ e : ConeSwitch.Place n → ℝ,
      (coneSys n (1 / 2) sc (famPatch hκ exLam_pos) (answer (480 / 11))).sendMap e = e ∧
      liftB (answer (480 / 11)) (twoLevel S 9 0) ≤ e ∧
      e ≤ liftB (answer (480 / 11)) (twoLevel S (93 / 10) (1 / 100)) ∧
      e = liftB (answer (480 / 11)) (patchNum n sc (famPatch hκ exLam_pos) (answer (480 / 11)) e) ∧
      surf n sc (famPatch hκ exLam_pos) (answer (480 / 11))
          (patchNum n sc (famPatch hκ exLam_pos) (answer (480 / 11)) e) =
        patchNum n sc (famPatch hκ exLam_pos) (answer (480 / 11)) e ∧
      twoLevel S 9 0 ≤ patchNum n sc (famPatch hκ exLam_pos) (answer (480 / 11)) e ∧
      patchNum n sc (famPatch hκ exLam_pos) (answer (480 / 11)) e ≤
        twoLevel S (93 / 10) (1 / 100) ∧
      ¬ ∃ u, e = fun _ => u := by
  subst hS
  have hn : 0 < n := by omega
  set Φ := surf n sc (famPatch hκ exLam_pos) (answer (480 / 11)) with hΦ
  have hmono : Monotone Φ := surf_mono hn hsc hκ exLam_pos (by norm_num)
  obtain ⟨g1, g2, g3, -⟩ := gfpBox_spec hmono (low_corner_up hsc hκ hk hn S)
    (high_corner_down hsc hκ hk hn S hmn) (low_le_high S)
  set B := gfpBox Φ (twoLevel S 9 0) (twoLevel S (93 / 10) (1 / 100)) with hB
  have hans : Monotone (answer (480 / 11)) := answer_mono (by norm_num)
  have hpn : patchNum n sc (famPatch hκ exLam_pos) (answer (480 / 11))
      (liftB (answer (480 / 11)) B) = B :=
    (surface_unique sc (famPatch hκ exLam_pos) (answer (480 / 11)) rfl g3).symm
  refine ⟨liftB (answer (480 / 11)) B, fixed_of_surface sc _ _ g3, liftB_mono hans g1,
    liftB_mono hans g2, by rw [hpn], by rw [hpn]; exact g3, by rw [hpn]; exact g1,
    by rw [hpn]; exact g2, ?_⟩
  rintro ⟨u, hu⟩
  have hfix := fixed_of_surface sc (famPatch hκ exLam_pos) (answer (480 / 11)) g3
  obtain ⟨b, hb⟩ := (level_iff_patch_level sc _ _ hfix).1 ⟨u, hu⟩
  rw [hpn] at hb
  obtain ⟨k, hkS⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨l, hlS⟩ : ∃ l, l ∉ S := by
    by_contra hall
    push Not at hall
    have : S = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    have := congrArg Finset.card this
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hk9 := g1 k
  have hl1 := g2 l
  rw [twoLevel_of_mem hkS] at hk9
  rw [twoLevel_of_not_mem hlS] at hl1
  have e1 := congrFun hb k
  have e2 := congrFun hb l
  linarith

end corners

/-- `sc n κ = 1` at the scale `sc = 1/n` and uptake `1`, on at least one cell. -/
theorem kEff_inv (hn : 0 < n) : kEff n (1 / n) 1 = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold kEff
  field_simp

/-- **A lit patch rests** (N2 as stated: `sc = 1/n`, uptake `κ = 1`, loss `120/7`, gain `480/11`).
On `n` cells with a set `S` of `m` lit cells, `1 ≤ m` and `88 m ≤ n`, the whole cone has a resting
state `e` lying between the sendings built from `L` (`9` on `S`, `0` off it) and `U` (`93/10` on
`S`, `1/100` off it), built from its own patch numbers, whose patch numbers solve the surface
equation and lie between `L` and `U`, and that is not level. -/
theorem lit_patch_rests {m : ℕ} (hm1 : 1 ≤ m) (hmn : 88 * m ≤ n) (S : Finset (Fin n))
    (hS : S.card = m) :
    ∃ e : ConeSwitch.Place n → ℝ,
      (coneSys n (1 / 2) (1 / n) (famPatch exK_pos exLam_pos) (answer (480 / 11))).sendMap e = e ∧
      liftB (answer (480 / 11)) (twoLevel S 9 0) ≤ e ∧
      e ≤ liftB (answer (480 / 11)) (twoLevel S (93 / 10) (1 / 100)) ∧
      e = liftB (answer (480 / 11))
        (patchNum n (1 / n) (famPatch exK_pos exLam_pos) (answer (480 / 11)) e) ∧
      surf n (1 / n) (famPatch exK_pos exLam_pos) (answer (480 / 11))
          (patchNum n (1 / n) (famPatch exK_pos exLam_pos) (answer (480 / 11)) e) =
        patchNum n (1 / n) (famPatch exK_pos exLam_pos) (answer (480 / 11)) e ∧
      twoLevel S 9 0 ≤ patchNum n (1 / n) (famPatch exK_pos exLam_pos) (answer (480 / 11)) e ∧
      patchNum n (1 / n) (famPatch exK_pos exLam_pos) (answer (480 / 11)) e ≤
        twoLevel S (93 / 10) (1 / 100) ∧
      ¬ ∃ u, e = fun _ => u := by
  have hn : 0 < n := by omega
  have hsc : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact lit_patch_rests_of_kEff hsc exK_pos (kEff_inv hn) hm1 hmn S hS

end

end ObeliskV1.LitPatchRests
