import Mathlib
import ObeliskV6.Analysis.Memory.ExteriorBank1a
import ObeliskV6.Analysis.Memory.ExteriorBank1b
import ObeliskV6.Analysis.Memory.ExteriorBank1c
import ObeliskV6.Analysis.Memory.ExteriorBank2a
import ObeliskV6.Analysis.Memory.ExteriorBank2b
import ObeliskV6.Analysis.Memory.ExteriorBank2c
import ObeliskV6.Analysis.Memory.ExteriorBank2d

/-!
# The exterior bank, checked in the kernel

Mathlib, over `ℝ`. Discharges the hypothesis `DesignGap.ExteriorBank` of BM-010's design gap: on the
product boundary `b = 1/(√3 a)`, `λ = 1/2`, every design with `a ∈ [1/√3, 0.754] ∪ [0.766, 1]` has
distance at most `Bext`. The proof is BM-006's continuum exclusion certificate, now checked by the
kernel: 575 exact rational models in two cover chains (`ExteriorBank1a`–`1c` over `[c_hi, 377/500]`,
`ExteriorBank2a`–`2d` over `[383/500, 1]`) and BM-006's endpoint patch model (record 13) over
`[1/√3, c_hi]`, where `c_lo ≤ 1/√3 ≤ c_hi` are BM-006's rational enclosures. Each model is checked
admissible and within `B` at three corners of its rectangle by `decide +kernel` on exact rational
arithmetic, and `ExteriorCover.err_rect` carries the corner bound to the whole rectangle.

**Proved.**
* `exteriorBank`: `DesignGap.ExteriorBank`, with no hypothesis.
* `designOptimum_of_peak_and_central`: BM-010's `DesignOptimum` now follows from the peak value and
  the central envelope alone.

What stays computer-assisted: the central envelope (BM-010's 60 interval slabs) and the peak value
(BM-009's 228 LP certificates).
-/

namespace ObeliskV6.Analysis.Memory.ExteriorBankProof

open ObeliskV6.Analysis.Memory.BoundaryMemory ObeliskV6.Analysis.Memory.ExteriorCover
  ObeliskV6.Analysis.Memory.ExteriorCheck ObeliskV6.Analysis.Memory.DesignGap

/-- BM-006's endpoint patch model (record 13); its interval fields are unused. -/
def patch : QEntry :=
  ⟨⟨![![(112200947231 / 200000000000 : ℚ), (5582103341 / 250000000000 : ℚ), (416666850481 / 1000000000000 : ℚ)], ![(6603870657 / 62500000000 : ℚ), (644338253303 / 1000000000000 : ℚ), (49999963237 / 200000000000 : ℚ)], ![(112200947231 / 200000000000 : ℚ), (416666850481 / 1000000000000 : ℚ), (5582103341 / 250000000000 : ℚ)], ![(6603870657 / 62500000000 : ℚ), (49999963237 / 200000000000 : ℚ), (644338253303 / 1000000000000 : ℚ)]],
      ![![(333333333333 / 1000000000000 : ℚ), (0 : ℚ), (666666666667 / 1000000000000 : ℚ)], ![(0 : ℚ), (666666666667 / 1000000000000 : ℚ), (333333333333 / 1000000000000 : ℚ)], ![(666666666667 / 1000000000000 : ℚ), (333333333333 / 1000000000000 : ℚ), (0 : ℚ)]],
      ![![(1 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ)], ![(0 : ℚ), (1 : ℚ), (0 : ℚ)]],
      ![![(5719134319 / 7812500000 : ℚ), (5719134319 / 7812500000 : ℚ)], ![(-999997794229 / 1000000000000 : ℚ), (66987150349 / 250000000000 : ℚ)], ![(66987150349 / 250000000000 : ℚ), (-999997794229 / 1000000000000 : ℚ)]]⟩,
    (33475240403684591108537889583528103955763 / 60000000000000000000000000000000000000000 : ℚ), (35806791899034620724821857355545399364237 / 60000000000000000000000000000000000000000 : ℚ),
    (58834224252270707184526421473051611075763 / 60000000000000000000000000000000000000000 : ℚ), (1 : ℚ),
    (0 : ℚ), (0 : ℚ)⟩

theorem patch_valid : checkEntry B6 patch = true := by decide +kernel
theorem patch_ok : patchOK clo6 chi6 patch = true := by decide +kernel

/-- Cover chain 1, over `[c_hi, 377/500]`. -/
def chain1 : List QEntry := ObeliskV6.Analysis.Memory.ExteriorBank1a.part ++ (ObeliskV6.Analysis.Memory.ExteriorBank1b.part ++ (ObeliskV6.Analysis.Memory.ExteriorBank1c.part))
/-- Cover chain 2, over `[383/500, 1]`. -/
def chain2 : List QEntry := ObeliskV6.Analysis.Memory.ExteriorBank2a.part ++ (ObeliskV6.Analysis.Memory.ExteriorBank2b.part ++ (ObeliskV6.Analysis.Memory.ExteriorBank2c.part ++ (ObeliskV6.Analysis.Memory.ExteriorBank2d.part)))

theorem chain1_valid : chain1.all (checkEntry B6) = true := by
  unfold chain1; exact all_append ObeliskV6.Analysis.Memory.ExteriorBank1a.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank1a.part_valid (all_append ObeliskV6.Analysis.Memory.ExteriorBank1b.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank1b.part_valid (ObeliskV6.Analysis.Memory.ExteriorBank1c.part_valid))
theorem chain2_valid : chain2.all (checkEntry B6) = true := by
  unfold chain2; exact all_append ObeliskV6.Analysis.Memory.ExteriorBank2a.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank2a.part_valid (all_append ObeliskV6.Analysis.Memory.ExteriorBank2b.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank2b.part_valid (all_append ObeliskV6.Analysis.Memory.ExteriorBank2c.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank2c.part_valid (ObeliskV6.Analysis.Memory.ExteriorBank2d.part_valid)))
theorem chain1_intervals : chain1.all (intervalOK clo6 chi6) = true := by
  unfold chain1; exact all_append ObeliskV6.Analysis.Memory.ExteriorBank1a.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank1a.part_intervals (all_append ObeliskV6.Analysis.Memory.ExteriorBank1b.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank1b.part_intervals (ObeliskV6.Analysis.Memory.ExteriorBank1c.part_intervals))
theorem chain2_intervals : chain2.all (intervalOK clo6 chi6) = true := by
  unfold chain2; exact all_append ObeliskV6.Analysis.Memory.ExteriorBank2a.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank2a.part_intervals (all_append ObeliskV6.Analysis.Memory.ExteriorBank2b.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank2b.part_intervals (all_append ObeliskV6.Analysis.Memory.ExteriorBank2c.part _ _ ObeliskV6.Analysis.Memory.ExteriorBank2c.part_intervals (ObeliskV6.Analysis.Memory.ExteriorBank2d.part_intervals)))
theorem chain1_chain : chainOK chi6 (377 / 500) chain1 = true := by
  unfold chain1; exact chainOK_append ObeliskV6.Analysis.Memory.ExteriorBank1a.part _ _ _ _ ObeliskV6.Analysis.Memory.ExteriorBank1a.part_chain (chainOK_append ObeliskV6.Analysis.Memory.ExteriorBank1b.part _ _ _ _ ObeliskV6.Analysis.Memory.ExteriorBank1b.part_chain (ObeliskV6.Analysis.Memory.ExteriorBank1c.part_chain))
theorem chain2_chain : chainOK (383 / 500) 1 chain2 = true := by
  unfold chain2; exact chainOK_append ObeliskV6.Analysis.Memory.ExteriorBank2a.part _ _ _ _ ObeliskV6.Analysis.Memory.ExteriorBank2a.part_chain (chainOK_append ObeliskV6.Analysis.Memory.ExteriorBank2b.part _ _ _ _ ObeliskV6.Analysis.Memory.ExteriorBank2b.part_chain (chainOK_append ObeliskV6.Analysis.Memory.ExteriorBank2c.part _ _ _ _ ObeliskV6.Analysis.Memory.ExteriorBank2c.part_chain (ObeliskV6.Analysis.Memory.ExteriorBank2d.part_chain)))

theorem valid_of_all (l : List QEntry) (h : l.all (checkEntry B6) = true) (e : QEntry)
    (he : e ∈ l) : e.toEntry.Valid Bext := by
  rw [← B6_eq]; exact checkEntry_sound B6 e (List.all_eq_true.1 h e he)

theorem serves_in_chain (l : List QEntry) (lo hi : ℚ) (hv : l.all (checkEntry B6) = true)
    (hi' : l.all (intervalOK clo6 chi6) = true) (hc : chainOK lo hi l = true) (hne : l ≠ [])
    (a : ℝ) (h1 : (lo : ℝ) ≤ a) (h2 : a ≤ hi) : ∃ e ∈ l, e.toEntry.Serves a ∧ e.toEntry.Valid Bext := by
  obtain ⟨e, he, k1, k2⟩ := chain_covers l lo hi hc hne a h1 h2
  have hval := valid_of_all l hv e he
  exact ⟨e, he, serves_of_interval clo6 chi6 clo6_le chi6_ge e (List.all_eq_true.1 hi' e he) a k1 k2
    hval.2.1 hval.2.2.1, hval⟩

/-- **The exterior bank, with no hypothesis.** -/
theorem exteriorBank : ExteriorBank := by
  intro a h1 h2 h3
  have key : ∃ e : QEntry, e.toEntry.Serves a ∧ e.toEntry.Valid Bext := by
    by_cases hp : a ≤ (chi6 : ℝ)
    · have hval : patch.toEntry.Valid Bext := by rw [← B6_eq]; exact checkEntry_sound B6 patch patch_valid
      exact ⟨patch, serves_of_patch clo6 chi6 clo6_le patch patch_ok hval.2.1 a h1 hp, hval⟩
    · push Not at hp
      rcases h3 with h3 | h3
      · obtain ⟨e, -, he⟩ := serves_in_chain chain1 chi6 (377 / 500) chain1_valid chain1_intervals
          chain1_chain (by simp only [chain1, ObeliskV6.Analysis.Memory.ExteriorBank1a.part, ObeliskV6.Analysis.Memory.ExteriorBank1a.c0, List.cons_append]; exact List.cons_ne_nil _ _) a hp.le (by push_cast; norm_num at h3 ⊢; linarith)
        exact ⟨e, he⟩
      · obtain ⟨e, -, he⟩ := serves_in_chain chain2 (383 / 500) 1 chain2_valid chain2_intervals
          chain2_chain (by simp only [chain2, ObeliskV6.Analysis.Memory.ExteriorBank2a.part, ObeliskV6.Analysis.Memory.ExteriorBank2a.c0, List.cons_append]; exact List.cons_ne_nil _ _) a (by push_cast; norm_num at h3 ⊢; linarith) (by simpa using h2)
        exact ⟨e, he⟩
  obtain ⟨e, hs, hv⟩ := key
  obtain ⟨hM, hb, hb', c1, c2, c3⟩ := hv
  obtain ⟨s1, s2, s3, s4⟩ := hs
  exact dist_on_boundary e.toEntry.M hM _ _ _ _ Bext hb hb' c1 c2 c3 a s1 s2 s3 s4

/-- **BM-010's design optimum from the peak value and the central envelope.** -/
theorem designOptimum_of_peak_and_central (a' b' ε : ℝ)
    (ha1 : 0.760308581336484998 ≤ a') (ha2 : a' ≤ 0.760308581336484999)
    (hb1 : 0.759363084097707267 ≤ b') (hb2 : b' ≤ 0.759363084097707268)
    (hab : a' * b' = 1 / Real.sqrt 3)
    (hε1 : 0.004858763021242055 ≤ ε) (hε2 : ε ≤ 0.004858763021242056)
    (hpeak : dist a' b' (1 / 2) = ε) (hcen : CentralEnvelope ε a') : DesignOptimum :=
  designOptimum_of_certificates a' b' ε ha1 ha2 hb1 hb2 hab hε1 hε2 hpeak hcen exteriorBank

end ObeliskV6.Analysis.Memory.ExteriorBankProof
