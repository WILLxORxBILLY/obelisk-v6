import Mathlib
import ObeliskV6.Analysis.V1.LandingKernel
import ObeliskV6.Analysis.V1.WholeSystem
import ObeliskV6.Analysis.V1.CoupledMemory

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ProductReply.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The product reply: silence at every gain, and the least start that lights
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #187**. Brief and results: `records/runs/20261112-product-reply/brief.md`,
`records/runs/20261112-product-reply/RESULTS.md`. Outside the build root (not loaded by
`Obelisk.lean`): build with `lake build ObeliskV1.ProductReply`; axioms in
`check/ProductReplyAxioms.lean`. No existing module is changed.

**ADDED candidate encoding, adopts nothing.** The reply studied here is in no record. It is an
encoding whose consequences are stated: a place hears the product of what its two patches send
back, `Φ(e)(i, j) = g(c · Dn(e)(i) · Ac(e)(j))`, on C-057's lattice of places
(`ConeSwitch.Place n`: pairs `(i, j)` with `j ≤ i`, `i` the down cell, `j` the across cell), every
place counted as one unit. It is not put forward as the cone's law and is not compared with the
summed reply. Nothing here is read as, or measures, activation. No meaning is proposed for any
held item. No definition is motivated by Canonicle or any other application.

Coordinates. The hand-off brief's `(ac, dn)` with `1 ≤ ac ≤ dn ≤ N` is `(j + 1, i + 1)` here,
with `N = n`. The number of places with down cell `i` is `i + 1`; with across cell `j`, `n - j`
(the brief's `dn` and `N - ac + 1`).

Off the non-negative patterns the map reads the positive part of the pattern (`pos`); on
non-negative patterns (the only ones the brief considers) it is exactly the brief's map
(`reply_of_nonneg`). This makes the map order-preserving on all patterns, which the box
fixed-point theorems of `WholeSystem` require.
-/

namespace ObeliskV1.ProductReply

open Finset Filter Topology ObeliskV1.LandingKernel ObeliskV1.WholeSystem

noncomputable section

variable {n : ℕ}

/-! ## 0. The class of answers, and two instances -/

/-- ADDED candidate encoding, adopts nothing. **The class of answers** a place may give to what
comes back: non-decreasing on all reals, zero at zero, at most its input on non-negative inputs,
and bounded above by a ceiling `top`. `CoupledMemory.answer 1` (ceiling 1) and clipping at `M`
are instances below; `tanh` on non-negative inputs is one mathematically, not proved here. -/
structure Ans where
  g : ℝ → ℝ
  top : ℝ
  mono : Monotone g
  zero : g 0 = 0
  le_self : ∀ x, 0 ≤ x → g x ≤ x
  le_top : ∀ x, g x ≤ top

namespace Ans

theorem nonneg (a : Ans) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ a.g x := by
  have := a.mono hx; rwa [a.zero] at this

theorem top_nonneg (a : Ans) : 0 ≤ a.top := by
  have := a.le_top 0; rwa [a.zero] at this

end Ans

/-- ADDED candidate encoding, adopts nothing. The answer `b / (b + 1)` of `CoupledMemory` with
slope one at zero, ceiling 1. -/
def answerOne : Ans where
  g := CoupledMemory.answer 1
  top := 1
  mono := fun a b h => by
    unfold CoupledMemory.answer
    exact mul_le_mul_of_nonneg_left (InteriorStore.hypHard_monotone one_pos h) zero_le_one
  zero := by rw [CoupledMemory.answer_of_pos le_rfl]; simp
  le_self := fun x hx => by
    rw [CoupledMemory.answer_of_pos hx, div_le_iff₀ (by linarith)]; nlinarith
  le_top := fun x => (CoupledMemory.answer_lt one_pos x).le

theorem answerOne_g : answerOne.g = CoupledMemory.answer 1 := rfl

theorem answerOne_strictMonoOn : StrictMonoOn answerOne.g (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rw [answerOne_g, CoupledMemory.answer_of_pos hx, CoupledMemory.answer_of_pos hy,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- ADDED candidate encoding, adopts nothing. Clipping at a ceiling `M ≥ 0`: `min x M`. Used
below as the counterexample to "level patterns never stay level" once the answer saturates. -/
def clip (M : ℝ) (hM : 0 ≤ M) : Ans where
  g := fun x => min x M
  top := M
  mono := fun _ _ h => min_le_min_right _ h
  zero := min_eq_left hM
  le_self := fun x _ => min_le_left x M
  le_top := fun x => min_le_right x M

/-! ## 1. Readings: order, levels, counts -/

/-- A tool only. The positive part of a pattern. -/
def pos (e : ConeSwitch.Place n → ℝ) : ConeSwitch.Place n → ℝ := fun z => max (e z) 0

theorem pos_nonneg (e : ConeSwitch.Place n → ℝ) : 0 ≤ pos e := fun _ => le_max_right _ _

theorem pos_mono {e e' : ConeSwitch.Place n → ℝ} (h : e ≤ e') : pos e ≤ pos e' :=
  fun z => max_le_max (h z) le_rfl

theorem pos_of_nonneg {e : ConeSwitch.Place n → ℝ} (h : 0 ≤ e) : pos e = e :=
  funext fun z => max_eq_left (h z)

theorem pos_zero : pos (0 : ConeSwitch.Place n → ℝ) = 0 := pos_of_nonneg le_rfl

theorem dnL_mono {e e' : ConeSwitch.Place n → ℝ} (h : e ≤ e') (k : Fin n) :
    dnL k e ≤ dnL k e' := by
  rw [dnL_apply, dnL_apply]
  exact Finset.sum_le_sum fun z _ => by split_ifs; exacts [h z, le_rfl]

theorem acL_mono {e e' : ConeSwitch.Place n → ℝ} (h : e ≤ e') (k : Fin n) :
    acL k e ≤ acL k e' := by
  rw [acL_apply, acL_apply]
  exact Finset.sum_le_sum fun z _ => by split_ifs; exacts [h z, le_rfl]

theorem dnL_nonneg {e : ConeSwitch.Place n → ℝ} (h : 0 ≤ e) (k : Fin n) : 0 ≤ dnL k e := by
  simpa using dnL_mono h k

theorem acL_nonneg {e : ConeSwitch.Place n → ℝ} (h : 0 ≤ e) (k : Fin n) : 0 ≤ acL k e := by
  simpa using acL_mono h k

/-- A tool only. A sum over the places is the sum over all pairs of a function that vanishes off
the places (as `ConeSwitch.sum_place`, restated against this module's instances). -/
theorem sum_place' (F : Fin n × Fin n → ℝ) (hF : ∀ z, ¬ z.2 ≤ z.1 → F z = 0) :
    ∑ z : ConeSwitch.Place n, F z.1 = ∑ z, F z := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun z : Fin n × Fin n => z.2 ≤ z.1))
    (by intro z; simp) F, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by split_ifs with h; rfl; exact (hF z h).symm

/-- A tool only. A sum over the places with down cell `i` is a sum over the across cells at or
below `i`. -/
theorem sum_dn (i : Fin n) (f : Fin n → Fin n → ℝ) :
    (∑ z : ConeSwitch.Place n, if z.1.1 = i then f z.1.1 z.1.2 else 0) =
      ∑ b : Fin n, if b ≤ i then f i b else 0 := by
  rw [show (∑ z : ConeSwitch.Place n, if z.1.1 = i then f z.1.1 z.1.2 else 0) =
      ∑ z : ConeSwitch.Place n,
        (fun p : Fin n × Fin n => if p.2 ≤ p.1 then (if p.1 = i then f p.1 p.2 else 0) else 0) z.1
      from Finset.sum_congr rfl fun z _ => by simp [z.2]]
  refine (sum_place' (fun p : Fin n × Fin n =>
    if p.2 ≤ p.1 then (if p.1 = i then f p.1 p.2 else 0) else 0) (fun p hp => by simp [hp])).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp

/-- A tool only. A sum over the places with across cell `j` is a sum over the down cells at or
above `j`. -/
theorem sum_ac (j : Fin n) (f : Fin n → Fin n → ℝ) :
    (∑ z : ConeSwitch.Place n, if z.1.2 = j then f z.1.1 z.1.2 else 0) =
      ∑ a : Fin n, if j ≤ a then f a j else 0 := by
  rw [show (∑ z : ConeSwitch.Place n, if z.1.2 = j then f z.1.1 z.1.2 else 0) =
      ∑ z : ConeSwitch.Place n,
        (fun p : Fin n × Fin n => if p.2 ≤ p.1 then (if p.2 = j then f p.1 p.2 else 0) else 0) z.1
      from Finset.sum_congr rfl fun z _ => by simp [z.2]]
  refine (sum_place' (fun p : Fin n × Fin n =>
    if p.2 ≤ p.1 then (if p.2 = j then f p.1 p.2 else 0) else 0) (fun p hp => by simp [hp])).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A tool only. `#{b < n : b < m} = min n m`. -/
theorem count_lt (n m : ℕ) :
    (∑ b ∈ range n, if b < m then (1 : ℝ) else 0) = ((min n m : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [min_eq_left h.le, min_eq_left (by omega : k + 1 ≤ m)]; push_cast; ring
    · rw [min_eq_right (by omega : m ≤ k), min_eq_right (by omega : m ≤ k + 1)]; simp

/-- A tool only. `#{a < n : k ≤ a} = n - k`. -/
theorem count_ge (n k : ℕ) :
    (∑ a ∈ range n, if k ≤ a then (1 : ℝ) else 0) = ((n - k : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [show m + 1 - k = (m - k) + 1 by omega]; push_cast; ring
    · rw [show m + 1 - k = m - k by omega]; simp

/-- **The count of places with down cell `i`** is `i + 1`: the down reading of a level pattern
`s` is `s (i + 1)`. -/
theorem dnL_level (i : Fin n) (s : ℝ) :
    dnL i (fun _ : ConeSwitch.Place n => s) = s * ((i : ℝ) + 1) := by
  rw [dnL_apply, sum_dn i (fun _ _ => s)]
  have h := count_lt n ((i : ℕ) + 1)
  rw [← Fin.sum_univ_eq_sum_range (fun b => if b < (i : ℕ) + 1 then (1 : ℝ) else 0) n,
    min_eq_right (by have := i.isLt; omega)] at h
  rw [show (∑ b : Fin n, if b ≤ i then s else 0) =
      s * ∑ b : Fin n, if (b : ℕ) < (i : ℕ) + 1 then (1 : ℝ) else 0 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by
      simp only [Fin.le_def, Nat.lt_succ_iff]; split_ifs <;> simp, h]
  push_cast; ring

/-- **The count of places with across cell `j`** is `n - j`: the across reading of a level
pattern `s` is `s (n - j)`. -/
theorem acL_level (j : Fin n) (s : ℝ) :
    acL j (fun _ : ConeSwitch.Place n => s) = s * ((n : ℝ) - j) := by
  rw [acL_apply, sum_ac j (fun _ _ => s)]
  have h := count_ge n (j : ℕ)
  rw [← Fin.sum_univ_eq_sum_range (fun a => if (j : ℕ) ≤ a then (1 : ℝ) else 0) n] at h
  rw [show (∑ a : Fin n, if j ≤ a then s else 0) =
      s * ∑ a : Fin n, if (j : ℕ) ≤ (a : ℕ) then (1 : ℝ) else 0 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by
      simp only [Fin.le_def]; split_ifs <;> simp, h]
  rw [Nat.cast_sub j.isLt.le]

theorem dnL_le_level {e : ConeSwitch.Place n → ℝ} {ε : ℝ} (h : e ≤ fun _ => ε) (i : Fin n) :
    dnL i e ≤ ε * ((i : ℝ) + 1) := (dnL_mono h i).trans_eq (dnL_level i ε)

theorem acL_le_level {e : ConeSwitch.Place n → ℝ} {ε : ℝ} (h : e ≤ fun _ => ε) (j : Fin n) :
    acL j e ≤ ε * ((n : ℝ) - j) := (acL_mono h j).trans_eq (acL_level j ε)

/-! ## 2. The map; statement 1 (order, and the least and greatest resting states) -/

/-- ADDED candidate encoding, adopts nothing. **The product reply**: the place `(i, j)` answers
`g (c · Dn(i) · Ac(j))`, the product of the down reading at its down cell and the across reading at
its across cell, times `c = gain × share² / 4` (`cOf`), through the answer `g`. Read on the
positive part of the pattern (equal to the pattern when it is non-negative). -/
def reply (a : Ans) (c : ℝ) (e : ConeSwitch.Place n → ℝ) : ConeSwitch.Place n → ℝ :=
  fun z => a.g (c * dnL z.1.1 (pos e) * acL z.1.2 (pos e))

/-- ADDED candidate encoding, adopts nothing. The one number: `c = gain × share² / 4`. -/
def cOf (gain share : ℝ) : ℝ := gain * share ^ 2 / 4

/-- ADDED candidate encoding, adopts nothing. The ceiling pattern: the ceiling at every place. -/
def ceil (a : Ans) : ConeSwitch.Place n → ℝ := fun _ => a.top

/-- On a non-negative pattern the map is the brief's map. -/
theorem reply_of_nonneg (a : Ans) (c : ℝ) {e : ConeSwitch.Place n → ℝ} (h : 0 ≤ e)
    (z : ConeSwitch.Place n) : reply a c e z = a.g (c * dnL z.1.1 e * acL z.1.2 e) := by
  rw [reply, pos_of_nonneg h]

theorem reply_nonneg (a : Ans) {c : ℝ} (hc : 0 ≤ c) (e : ConeSwitch.Place n → ℝ) :
    0 ≤ reply a c e := fun _ =>
  a.nonneg (mul_nonneg (mul_nonneg hc (dnL_nonneg (pos_nonneg e) _)) (acL_nonneg (pos_nonneg e) _))

/-- **Statement 1, order.** For `c ≥ 0` the map preserves order (on all patterns; on
non-negative ones it is the brief's map). -/
theorem reply_mono (a : Ans) {c : ℝ} (hc : 0 ≤ c) : Monotone (reply (n := n) a c) := by
  intro e e' h z
  refine a.mono ?_
  have h1 := dnL_mono (pos_mono h) z.1.1
  have h2 := acL_mono (pos_mono h) z.1.2
  have h3 := dnL_nonneg (pos_nonneg e) z.1.1
  have h4 := acL_nonneg (pos_nonneg e) z.1.2
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h4 (h3.trans h1)) hc

theorem reply_zero (a : Ans) (c : ℝ) : reply (n := n) a c 0 = 0 := by
  funext z; simp [reply, pos_zero, a.zero]

theorem reply_le_ceil (a : Ans) (c : ℝ) (e : ConeSwitch.Place n → ℝ) : reply a c e ≤ ceil a :=
  fun _ => a.le_top _

theorem zero_le_ceil (a : Ans) : (0 : ConeSwitch.Place n → ℝ) ≤ ceil a := fun _ => a.top_nonneg

/-- **Statement 1, the box.** The map sends the box between silence and the ceiling into itself. -/
theorem reply_maps_box (a : Ans) {c : ℝ} (hc : 0 ≤ c) (e : ConeSwitch.Place n → ℝ) :
    0 ≤ reply a c e ∧ reply a c e ≤ ceil a :=
  ⟨reply_nonneg a hc e, reply_le_ceil a c e⟩

/-- **Statement 1, the least and greatest resting states.** In the box between silence and the
ceiling the map has a least and a greatest fixed point (`lfpBox`, `gfpBox`), and every fixed
point in the box lies between them. -/
theorem least_greatest (a : Ans) {c : ℝ} (hc : 0 ≤ c) :
    reply a c (lfpBox (reply (n := n) a c) 0 (ceil a)) = lfpBox (reply a c) 0 (ceil a) ∧
    reply a c (gfpBox (reply (n := n) a c) 0 (ceil a)) = gfpBox (reply a c) 0 (ceil a) ∧
    ∀ e : ConeSwitch.Place n → ℝ, 0 ≤ e → e ≤ ceil a → reply a c e = e →
      lfpBox (reply a c) 0 (ceil a) ≤ e ∧ e ≤ gfpBox (reply a c) 0 (ceil a) := by
  have hm := reply_mono (n := n) a hc
  have hlo : (0 : ConeSwitch.Place n → ℝ) ≤ reply a c 0 := (reply_zero a c).ge
  have hhi := reply_le_ceil (n := n) a c (ceil a)
  have hle := zero_le_ceil (n := n) a
  exact ⟨(lfpBox_spec hm hlo hhi hle).2.2.1, (gfpBox_spec hm hlo hhi hle).2.2.1,
    fun e h1 h2 h3 => fixed_between hm hlo hhi hle h1 h2 h3⟩

/-- **Statement 1, the least is silence.** -/
theorem least_eq_zero (a : Ans) {c : ℝ} (hc : 0 ≤ c) :
    lfpBox (reply (n := n) a c) 0 (ceil a) = 0 := by
  have hm := reply_mono (n := n) a hc
  have hlo : (0 : ConeSwitch.Place n → ℝ) ≤ reply a c 0 := (reply_zero a c).ge
  have hhi := reply_le_ceil (n := n) a c (ceil a)
  have hle := zero_le_ceil (n := n) a
  obtain ⟨l1, -, -, l4⟩ := lfpBox_spec hm hlo hhi hle
  exact le_antisymm (l4 0 le_rfl hle (reply_zero a c).le) l1

/-! ## 3. Statement 2: silence holds at every gain -/

/-- **One step.** If `0 ≤ e ≤ ε` at every place, the reply at `(i, j)` is at most
`c (i + 1)(n - j) ε²`. -/
theorem reply_le_count (a : Ans) {c ε : ℝ} (hc : 0 ≤ c)
    {e : ConeSwitch.Place n → ℝ} (h0 : 0 ≤ e) (h1 : e ≤ fun _ => ε) (z : ConeSwitch.Place n) :
    reply a c e z ≤ c * ((z.1.1 : ℝ) + 1) * ((n : ℝ) - z.1.2) * ε ^ 2 := by
  rw [reply_of_nonneg a c h0]
  have hD := dnL_le_level h1 z.1.1
  have hA := acL_le_level h1 z.1.2
  have hD0 := dnL_nonneg h0 z.1.1
  have hA0 := acL_nonneg h0 z.1.2
  have hx : 0 ≤ c * dnL z.1.1 e * acL z.1.2 e := mul_nonneg (mul_nonneg hc hD0) hA0
  refine (a.le_self _ hx).trans ?_
  have hj : (0 : ℝ) ≤ (n : ℝ) - z.1.2 := by
    have := z.1.2.isLt; rw [sub_nonneg]; exact_mod_cast this.le
  have hDA : dnL z.1.1 e * acL z.1.2 e ≤ (ε * ((z.1.1 : ℝ) + 1)) * (ε * ((n : ℝ) - z.1.2)) :=
    mul_le_mul hD hA hA0 (hD0.trans hD)
  calc c * dnL z.1.1 e * acL z.1.2 e = c * (dnL z.1.1 e * acL z.1.2 e) := by ring
    _ ≤ c * ((ε * ((z.1.1 : ℝ) + 1)) * (ε * ((n : ℝ) - z.1.2))) :=
        mul_le_mul_of_nonneg_left hDA hc
    _ = _ := by ring

/-- **Statement 2, one step.** With `G = c n²`: if `0 ≤ e ≤ ε` at every place then
`0 ≤ Φ(e) ≤ (G ε) ε` at every place. -/
theorem reply_le_G (a : Ans) {c ε : ℝ} (hc : 0 ≤ c)
    {e : ConeSwitch.Place n → ℝ} (h0 : 0 ≤ e) (h1 : e ≤ fun _ => ε) :
    0 ≤ reply a c e ∧ reply a c e ≤ fun _ => (c * (n : ℝ) ^ 2 * ε) * ε := by
  refine ⟨reply_nonneg a hc e, fun z => (reply_le_count a hc h0 h1 z).trans ?_⟩
  have hi : (z.1.1 : ℝ) + 1 ≤ n := by have := z.1.1.isLt; exact_mod_cast this
  have hi0 : (0 : ℝ) ≤ (z.1.1 : ℝ) + 1 := by positivity
  have hj : (n : ℝ) - z.1.2 ≤ n := sub_le_self _ (by positivity)
  have hj0 : (0 : ℝ) ≤ (n : ℝ) - z.1.2 := by
    have := z.1.2.isLt; rw [sub_nonneg]; exact_mod_cast this.le
  have h := mul_le_mul hi hj hj0 (Nat.cast_nonneg n)
  have hce : 0 ≤ c * ε ^ 2 := mul_nonneg hc (sq_nonneg ε)
  calc c * ((z.1.1 : ℝ) + 1) * ((n : ℝ) - z.1.2) * ε ^ 2
      = (c * ε ^ 2) * (((z.1.1 : ℝ) + 1) * ((n : ℝ) - z.1.2)) := by ring
    _ ≤ (c * ε ^ 2) * ((n : ℝ) * n) := mul_le_mul_of_nonneg_left h hce
    _ = _ := by ring

/-- **Statement 2, the iterates.** If `0 ≤ e ≤ ε` at every place, the `k`-th iterate lies between
silence and `ε (G ε)^(2^k - 1)` at every place, `G = c n²`: the bound `ε ↦ G ε²` repeated. -/
theorem iterate_le (a : Ans) {c ε : ℝ} (hc : 0 ≤ c)
    {e : ConeSwitch.Place n → ℝ} (h0 : 0 ≤ e) (h1 : e ≤ fun _ => ε) (k : ℕ) :
    0 ≤ (reply a c)^[k] e ∧
      (reply a c)^[k] e ≤ fun _ => ε * (c * (n : ℝ) ^ 2 * ε) ^ (2 ^ k - 1) := by
  induction k with
  | zero => simpa using ⟨h0, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨r0, r1⟩ := reply_le_G a hc ih.1 ih.2
    refine ⟨r0, fun z => (r1 z).trans_eq ?_⟩
    have hp : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
    rw [hp]; ring

/-- **Statement 2, convergence.** If `0 ≤ e ≤ ε` at every place and `G ε < 1` (`G = c n²`), the
iterates converge to silence (at every place, at least as fast as `ε (G ε)^(2^k - 1)`). So every
start below `1/G` at every place ends silent, whatever the gain. -/
theorem tendsto_silence (a : Ans) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hGε : c * (n : ℝ) ^ 2 * ε < 1)
    {e : ConeSwitch.Place n → ℝ} (h0 : 0 ≤ e) (h1 : e ≤ fun _ => ε) :
    Tendsto (fun k => (reply a c)^[k] e) atTop (𝓝 0) := by
  set q := c * (n : ℝ) ^ 2 * ε
  have hq0 : 0 ≤ q := by positivity
  have hb : Tendsto (fun k : ℕ => ε * q ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hGε).const_mul ε
  rw [tendsto_pi_nhds]
  intro z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun k => (iterate_le a hc h0 h1 k).1 z) (fun k => ?_)
  refine ((iterate_le a hc h0 h1 k).2 z).trans ?_
  have hk : k ≤ 2 ^ k - 1 := by have := Nat.lt_two_pow_self (n := k); omega
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hGε.le hk) hε

/-- **Statement 2, no gain tips silence by an arbitrarily small start.** At every `c ≥ 0` there is a
level `δ > 0` such that every start between silence and `δ` at every place ends silent. -/
theorem silence_stable (a : Ans) {c : ℝ} (hc : 0 ≤ c) :
    ∃ δ > 0, ∀ e : ConeSwitch.Place n → ℝ, 0 ≤ e → (e ≤ fun _ => δ) →
      Tendsto (fun k => (reply a c)^[k] e) atTop (𝓝 0) := by
  have hG : 0 ≤ c * (n : ℝ) ^ 2 := by positivity
  refine ⟨1 / (c * (n : ℝ) ^ 2 + 1), by positivity, fun e h0 h1 =>
    tendsto_silence a hc (by positivity) ?_ h0 h1⟩
  rw [mul_one_div, div_lt_one (by linarith)]; linarith

/-- **Statement 8, what is proved: a non-silent resting state is not small.** A non-negative fixed
point below `ε` at every place with `G ε < 1` is silence. So every non-silent resting state has
some entry at least `1/G`. -/
theorem fixed_eq_zero (a : Ans) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hGε : c * (n : ℝ) ^ 2 * ε < 1) {e : ConeSwitch.Place n → ℝ} (h0 : 0 ≤ e)
    (h1 : e ≤ fun _ => ε) (hfix : reply a c e = e) : e = 0 := by
  have ht := tendsto_silence a hc hε hGε h0 h1
  have hconst : (fun k => (reply a c)^[k] e) = fun _ => e :=
    funext fun k => Function.iterate_fixed hfix k
  rw [hconst] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-! ## 4. Statement 3: one number -/

/-- **Statement 3.** The map depends on gain and share only through `c = gain × share² / 4`. -/
theorem reply_cOf (a : Ans) {gain share gain' share' : ℝ}
    (h : cOf gain share = cOf gain' share') :
    reply (n := n) a (cOf gain share) = reply a (cOf gain' share') := by rw [h]

/-- ADDED candidate encoding, adopts nothing. The map before saturation (`g` the identity):
`Q_c(e)(i, j) = c · Dn(e)(i) · Ac(e)(j)`, on all patterns. -/
def quad (c : ℝ) (e : ConeSwitch.Place n → ℝ) : ConeSwitch.Place n → ℝ :=
  fun z => c * dnL z.1.1 e * acL z.1.2 e

/-- On non-negative patterns the map is the answer applied to `Q_c`. -/
theorem reply_eq_quad (a : Ans) (c : ℝ) {e : ConeSwitch.Place n → ℝ} (h : 0 ≤ e) :
    reply a c e = fun z => a.g (quad c e z) :=
  funext fun z => reply_of_nonneg a c h z

/-- **Statement 3, degree two.** `Q(λ e) = λ² Q(e)`. -/
theorem quad_smul (c l : ℝ) (e : ConeSwitch.Place n → ℝ) : quad c (l • e) = l ^ 2 • quad c e := by
  funext z; simp only [quad, map_smul, smul_eq_mul, Pi.smul_apply]; ring

/-- **Statement 3, the scaling.** `c · Q_c(e) = Q_1(c · e)`. -/
theorem quad_scale (c : ℝ) (e : ConeSwitch.Place n → ℝ) : c • quad c e = quad 1 (c • e) := by
  funext z; simp only [quad, map_smul, smul_eq_mul, Pi.smul_apply]; ring

/-- **Statement 3, runs.** `c · Q_c^k(e) = Q_1^k(c · e)` for every `k`: before saturation, the run
at `c` is the run at `1` from the start scaled by `c`, scaled back. -/
theorem quad_iterate_scale (c : ℝ) (e : ConeSwitch.Place n → ℝ) (k : ℕ) :
    c • (quad c)^[k] e = (quad 1)^[k] (c • e) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, quad_scale]

/-! ## 5. Statement 4: the first reply to a level pattern -/

/-- **Statement 4.** `Q_c` applied to the level pattern `s` at the place `(i, j)` is
`c s² (i + 1)(n - j)`: (places with down cell `i`) × (places with across cell `j`). In the hand-off
brief's coordinates `(ac, dn) = (j + 1, i + 1)` this is `c s² dn (N - ac + 1)`. -/
theorem quad_level (c s : ℝ) (z : ConeSwitch.Place n) :
    quad c (fun _ => s) z = c * s ^ 2 * ((z.1.1 : ℝ) + 1) * ((n : ℝ) - z.1.2) := by
  simp only [quad, dnL_level, acL_level]; ring

/-- **Statement 4, on the surface.** At the surface place of cell `k` it is `c s² (k + 1)(n - k)`. -/
theorem quad_level_surface (c s : ℝ) (k : Fin n) :
    quad c (fun _ => s) (dg k) = c * s ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) - k) :=
  quad_level c s (dg k)

/-- **Statement 4, through the answer.** For `s ≥ 0`, the map's first reply to the level pattern
`s` is the answer applied to that count. -/
theorem reply_level (a : Ans) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) (z : ConeSwitch.Place n) :
    reply a c (fun _ => s) z = a.g (c * s ^ 2 * ((z.1.1 : ℝ) + 1) * ((n : ℝ) - z.1.2)) := by
  rw [reply_of_nonneg a c (fun _ => hs) z, ← quad_level]; rfl

/-! ## 6. Statement 5: level patterns do not stay level (before saturation) -/

/-- The apex surface place `(0, 0)`. -/
def apex (hn : 0 < n) : ConeSwitch.Place n := ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩

/-- The far corner `(n - 1, 0)`. -/
def corner (hn : 0 < n) : ConeSwitch.Place n :=
  ⟨(⟨n - 1, by omega⟩, ⟨0, hn⟩), by rw [Fin.mk_le_mk]; omega⟩

theorem quad_level_apex (c s : ℝ) (hn : 0 < n) : quad c (fun _ => s) (apex hn) = c * s ^ 2 * n := by
  rw [quad_level]; simp [apex]

theorem quad_level_corner (c s : ℝ) (hn : 0 < n) :
    quad c (fun _ => s) (corner hn) = c * s ^ 2 * n * n := by
  rw [quad_level]; simp only [corner]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring

/-- **Statement 5 (before saturation).** For `n ≥ 2`, `c ≠ 0`, `s ≠ 0`, the reply `Q_c` to a level
pattern is not level: the apex gets `c s² n` and the far corner `c s² n²`. -/
theorem quad_level_not_level (hn : 2 ≤ n) {c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) :
    ¬ ∃ t : ℝ, quad c (fun _ : ConeSwitch.Place n => s) = fun _ => t := by
  rintro ⟨t, ht⟩
  have h0 : 0 < n := by omega
  have e1 := congrFun ht (apex h0)
  have e2 := congrFun ht (corner h0)
  rw [quad_level_apex] at e1
  rw [quad_level_corner] at e2
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have : c * s ^ 2 * n * (n - 1) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hc h
      · exact hs (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)
    · exact hn0 h
  · exact hn1 h

/-- **Statement 5, through a strictly increasing answer.** If the answer is strictly increasing on
the non-negative reals (as `answerOne` is), the map's first reply to a level pattern `s > 0` is not
level, for `n ≥ 2` and `c > 0`. -/
theorem reply_level_not_level (a : Ans) (hg : StrictMonoOn a.g (Set.Ici 0)) (hn : 2 ≤ n)
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ¬ ∃ t : ℝ, reply a c (fun _ : ConeSwitch.Place n => s) = fun _ => t := by
  rintro ⟨t, ht⟩
  have h0 : 0 < n := by omega
  have e1 := congrFun ht (apex h0)
  have e2 := congrFun ht (corner h0)
  rw [reply_eq_quad a c (fun _ => hs.le)] at e1 e2
  simp only at e1 e2
  rw [quad_level_apex] at e1
  rw [quad_level_corner] at e2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : c * s ^ 2 * n < c * s ^ 2 * n * n := by
    have : 0 < c * s ^ 2 * n := by positivity
    nlinarith
  have hpos : (0 : ℝ) ≤ c * s ^ 2 * n := by positivity
  have := hg (Set.mem_Ici.2 hpos) (Set.mem_Ici.2 (hpos.trans hx.le)) hx
  rw [e1, e2] at this
  exact lt_irrefl _ this

/-- **Statement 5 corrected: a saturating answer can keep a level pattern level.** With the answer
clipped at `M ≥ 0`, if `M ≤ c s² n` then the first reply to the level pattern `s ≥ 0` is the level
pattern `M` (every place receives at least `c s² n`). With `s = M` and `M ≤ c M² n`, the level
pattern `M` is a resting state. -/
theorem clip_level (M : ℝ) (hM : 0 ≤ M) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : M ≤ c * s ^ 2 * n) :
    reply (clip M hM) c (fun _ : ConeSwitch.Place n => s) = fun _ => M := by
  funext z
  rw [reply_level _ c hs z]
  show min _ M = M
  apply min_eq_right
  refine h.trans ?_
  have hji : (z.1.2 : ℝ) ≤ z.1.1 := by exact_mod_cast z.2
  have hin : (z.1.1 : ℝ) + 1 ≤ n := by have := z.1.1.isLt; exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ z.1.2 := by positivity
  have hcount : (n : ℝ) ≤ ((z.1.1 : ℝ) + 1) * ((n : ℝ) - z.1.2) := by nlinarith
  have hcs : 0 ≤ c * s ^ 2 := by positivity
  calc c * s ^ 2 * n ≤ c * s ^ 2 * (((z.1.1 : ℝ) + 1) * ((n : ℝ) - z.1.2)) :=
        mul_le_mul_of_nonneg_left hcount hcs
    _ = _ := by ring

/-! ## 7. Statement 6: a lit pattern the map does not lower, and the least level start that lights -/

/-- ADDED candidate encoding, adopts nothing. **The block pattern**: level `x` on the places whose
down cell is among the top `m` cells (`n - m ≤ i`) and whose across cell is among the bottom `m`
cells (`j < m`), zero elsewhere. For `2 m ≤ n` every such pair is a place. -/
def block (m : ℕ) (x : ℝ) : ConeSwitch.Place n → ℝ :=
  fun z => if n - m ≤ (z.1.1 : ℕ) ∧ (z.1.2 : ℕ) < m then x else 0

theorem block_in (m : ℕ) (x : ℝ) (z : ConeSwitch.Place n)
    (hz : n - m ≤ (z.1.1 : ℕ) ∧ (z.1.2 : ℕ) < m) : block m x z = x := by
  unfold block; split_ifs; rfl

theorem block_out (m : ℕ) (x : ℝ) (z : ConeSwitch.Place n)
    (hz : ¬ (n - m ≤ (z.1.1 : ℕ) ∧ (z.1.2 : ℕ) < m)) : block m x z = 0 := by
  unfold block; split_ifs; rfl

theorem block_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : (0 : ConeSwitch.Place n → ℝ) ≤ block m x :=
  fun z => by unfold block; split_ifs; exacts [hx, le_rfl]

theorem block_le_level (m : ℕ) {x s : ℝ} (hx : 0 ≤ x) (hs : x ≤ s) :
    block (n := n) m x ≤ fun _ => s :=
  fun z => by unfold block; split_ifs; exacts [hs, hx.trans hs]

theorem dnL_block {m : ℕ} (hm : 2 * m ≤ n) (x : ℝ) (i : Fin n) (hi : n - m ≤ (i : ℕ)) :
    dnL i (block (n := n) m x) = x * m := by
  rw [dnL_apply]
  refine (sum_dn i (fun a b : Fin n => if n - m ≤ (a : ℕ) ∧ (b : ℕ) < m then x else 0)).trans ?_
  have h := count_lt n m
  rw [← Fin.sum_univ_eq_sum_range (fun b => if b < m then (1 : ℝ) else 0) n,
    min_eq_right (by omega)] at h
  rw [show (∑ b : Fin n, if b ≤ i then (if n - m ≤ (i : ℕ) ∧ (b : ℕ) < m then x else 0) else 0) =
      x * ∑ b : Fin n, if (b : ℕ) < m then (1 : ℝ) else 0 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (b : ℕ) < m
    · have : b ≤ i := by rw [Fin.le_def]; omega
      simp [this, hi, hb]
    · simp [hb], h]

theorem acL_block {m : ℕ} (hm : 2 * m ≤ n) (x : ℝ) (j : Fin n) (hj : (j : ℕ) < m) :
    acL j (block (n := n) m x) = x * m := by
  rw [acL_apply]
  refine (sum_ac j (fun a b : Fin n => if n - m ≤ (a : ℕ) ∧ (b : ℕ) < m then x else 0)).trans ?_
  have h := count_ge n (n - m)
  rw [← Fin.sum_univ_eq_sum_range (fun a => if n - m ≤ a then (1 : ℝ) else 0) n,
    show n - (n - m) = m by omega] at h
  rw [show (∑ a : Fin n, if j ≤ a then (if n - m ≤ (a : ℕ) ∧ (j : ℕ) < m then x else 0) else 0) =
      x * ∑ a : Fin n, if n - m ≤ (a : ℕ) then (1 : ℝ) else 0 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : n - m ≤ (a : ℕ)
    · have : j ≤ a := by rw [Fin.le_def]; omega
      simp [this, ha, hj]
    · simp [ha], h]

/-- **The reply on the block.** At a place of the block, the map's reply to the block pattern
`x ≥ 0` is `g (c m² x²)`. -/
theorem reply_block_in (a : Ans) (c : ℝ) {m : ℕ} (hm : 2 * m ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (z : ConeSwitch.Place n) (hz : n - m ≤ (z.1.1 : ℕ) ∧ (z.1.2 : ℕ) < m) :
    reply a c (block m x) z = a.g (c * (m : ℝ) ^ 2 * x ^ 2) := by
  rw [reply_of_nonneg a c (block_nonneg m hx), dnL_block hm x _ hz.1, acL_block hm x _ hz.2]
  congr 1; ring

/-- **Statement 6, a pattern the map does not lower.** For `c ≥ 0`, `2 m ≤ n`, `x ≥ 0` and
`x ≤ g (c m² x²)`, the block pattern `x` lies below its own reply. -/
theorem block_le_reply (a : Ans) {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hm : 2 * m ≤ n) {x : ℝ}
    (hx : 0 ≤ x) (hg : x ≤ a.g (c * (m : ℝ) ^ 2 * x ^ 2)) :
    block (n := n) m x ≤ reply a c (block m x) := by
  intro z
  by_cases hz : n - m ≤ (z.1.1 : ℕ) ∧ (z.1.2 : ℕ) < m
  · rw [reply_block_in a c hm hx z hz]; rw [block_in m x z hz]; exact hg
  · rw [block_out m x z hz]; exact reply_nonneg a hc _ z

/-- **Statement 6, every start at or above it stays at or above it.** -/
theorem stays_above (a : Ans) {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hm : 2 * m ≤ n) {x : ℝ}
    (hx : 0 ≤ x) (hg : x ≤ a.g (c * (m : ℝ) ^ 2 * x ^ 2)) {e : ConeSwitch.Place n → ℝ}
    (he : block m x ≤ e) (k : ℕ) : block m x ≤ (reply a c)^[k] e := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (block_le_reply a hc hm hx hg).trans (reply_mono a hc ih)

/-- The far corner lies in the block when `1 ≤ m`. -/
theorem corner_mem {m : ℕ} (hm1 : 1 ≤ m) (hn : 0 < n) :
    n - m ≤ ((corner (n := n) hn).1.1 : ℕ) ∧ ((corner (n := n) hn).1.2 : ℕ) < m := by
  simp only [corner]; omega

theorem block_corner {m : ℕ} (hm1 : 1 ≤ m) (hn : 0 < n) (x : ℝ) :
    block (n := n) m x (corner hn) = x := by
  exact block_in m x _ (corner_mem hm1 hn)

/-- **Statement 6, lights.** Every start at or above the block pattern (with `1 ≤ m`, `x > 0`)
does not converge to silence: its value at the far corner stays at least `x`. -/
theorem not_tendsto_zero (a : Ans) {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hm1 : 1 ≤ m) (hm : 2 * m ≤ n)
    {x : ℝ} (hx : 0 < x) (hg : x ≤ a.g (c * (m : ℝ) ^ 2 * x ^ 2)) {e : ConeSwitch.Place n → ℝ}
    (he : block m x ≤ e) : ¬ Tendsto (fun k => (reply a c)^[k] e) atTop (𝓝 0) := by
  intro ht
  have hn : 0 < n := by omega
  have hz := (continuous_apply (corner (n := n) hn)).continuousAt.tendsto.comp ht
  have hge : ∀ k, x ≤ ((reply a c)^[k] e) (corner hn) := fun k => by
    have := stays_above a hc hm hx.le hg he k (corner hn)
    rwa [block_corner hm1 hn] at this
  have := ge_of_tendsto hz (Eventually.of_forall hge)
  simp at this; linarith

/-- **Statement 6, the greatest resting state is not silence.** Under the same conditions the
block pattern lies below the greatest fixed point in the box, which is therefore not silence and
differs from the least. -/
theorem greatest_ne_zero (a : Ans) {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hm1 : 1 ≤ m) (hm : 2 * m ≤ n)
    {x : ℝ} (hx : 0 < x) (hg : x ≤ a.g (c * (m : ℝ) ^ 2 * x ^ 2)) :
    block m x ≤ gfpBox (reply (n := n) a c) 0 (ceil a) ∧
      gfpBox (reply (n := n) a c) 0 (ceil a) ≠ 0 ∧
      lfpBox (reply (n := n) a c) 0 (ceil a) ≠ gfpBox (reply (n := n) a c) 0 (ceil a) := by
  have hmono := reply_mono (n := n) a hc
  have hlo : (0 : ConeSwitch.Place n → ℝ) ≤ reply a c 0 := (reply_zero a c).ge
  have hhi := reply_le_ceil (n := n) a c (ceil a)
  have hle := zero_le_ceil (n := n) a
  have hb : block m x ≤ ceil a := (block_le_reply a hc hm hx.le hg).trans (reply_le_ceil a c _)
  have h1 : block m x ≤ gfpBox (reply (n := n) a c) 0 (ceil a) :=
    (gfpBox_spec hmono hlo hhi hle).2.2.2 _ (block_nonneg m hx.le) hb (block_le_reply a hc hm hx.le hg)
  have hn : 0 < n := by omega
  have h2 : gfpBox (reply (n := n) a c) 0 (ceil a) ≠ 0 := by
    intro h
    have := h1 (corner hn)
    rw [h, block_corner hm1 hn] at this
    simp at this; linarith
  refine ⟨h1, h2, ?_⟩
  rw [least_eq_zero a hc]; exact Ne.symm h2

/-- **Statement 6, level starts.** A level start `s ≥ x` lights: its iterates stay at or above the
block pattern `x`, and so do not converge to silence. -/
theorem level_lights (a : Ans) {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hm1 : 1 ≤ m) (hm : 2 * m ≤ n)
    {x s : ℝ} (hx : 0 < x) (hg : x ≤ a.g (c * (m : ℝ) ^ 2 * x ^ 2)) (hs : x ≤ s) :
    (∀ k, block m x ≤ (reply a c)^[k] (fun _ : ConeSwitch.Place n => s)) ∧
      ¬ Tendsto (fun k => (reply a c)^[k] (fun _ : ConeSwitch.Place n => s)) atTop (𝓝 0) :=
  ⟨stays_above a hc hm hx.le hg (block_le_level m hx.le hs),
    not_tendsto_zero a hc hm1 hm hx hg (block_le_level m hx.le hs)⟩

/-- **The condition for `answerOne`.** `x ≤ answer 1 (c m² x²)` holds at `x = 2 / (c m²)` once
`c m² ≥ 4`. -/
theorem answerOne_cond {c : ℝ} {m : ℕ} (h4 : 4 ≤ c * (m : ℝ) ^ 2) :
    2 / (c * (m : ℝ) ^ 2) ≤ answerOne.g (c * (m : ℝ) ^ 2 * (2 / (c * (m : ℝ) ^ 2)) ^ 2) := by
  set K := c * (m : ℝ) ^ 2 with hK
  have hK0 : 0 < K := by linarith
  have hy : K * (2 / K) ^ 2 = 2 * (2 / K) := by field_simp
  rw [hy]
  set x := 2 / K with hxdef
  have hx0 : 0 < x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hxdef, div_le_iff₀ hK0]; linarith
  rw [answerOne_g, CoupledMemory.answer_of_pos (by linarith), le_div_iff₀ (by linarith)]
  nlinarith

/-- **Statement 6 for `answerOne`, upper side.** With `1 ≤ m`, `2 m ≤ n` and `c m² ≥ 4`: the
greatest resting state is not silence, and every level start `s ≥ 2 / (c m²)` lights (its iterates
stay at or above the block pattern `2 / (c m²)` and do not converge to silence). -/
theorem answerOne_lights {c : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hm : 2 * m ≤ n)
    (h4 : 4 ≤ c * (m : ℝ) ^ 2) {s : ℝ} (hs : 2 / (c * (m : ℝ) ^ 2) ≤ s) :
    gfpBox (reply (n := n) answerOne c) 0 (ceil answerOne) ≠ 0 ∧
      ¬ Tendsto (fun k => (reply answerOne c)^[k] (fun _ : ConeSwitch.Place n => s)) atTop
        (𝓝 0) := by
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  have hc : 0 ≤ c := by
    by_contra h; have h' := lt_of_not_ge h; nlinarith
  have hK0 : 0 < c * (m : ℝ) ^ 2 := by linarith
  have hx : 0 < 2 / (c * (m : ℝ) ^ 2) := by positivity
  exact ⟨(greatest_ne_zero answerOne hc hm1 hm hx (answerOne_cond h4)).2.1,
    (level_lights answerOne hc hm1 hm hx (answerOne_cond h4) hs).2⟩

/-- **Statement 6, the two-sided bound (even `n = 2 m`, `answerOne`).** With `G = c n²` and
`G ≥ 16`: every level start `0 ≤ s < 1/G` ends silent, and every level start `s ≥ 8/G` lights
(does not converge to silence). So the level starts that light all lie at or above `1/G`, and all
starts at or above `8/G` light. -/
theorem answerOne_threshold {c : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hn : n = 2 * m)
    (hG : 16 ≤ c * (n : ℝ) ^ 2) :
    (∀ s : ℝ, 0 ≤ s → s < 1 / (c * (n : ℝ) ^ 2) →
      Tendsto (fun k => (reply answerOne c)^[k] (fun _ : ConeSwitch.Place n => s)) atTop (𝓝 0)) ∧
    (∀ s : ℝ, 8 / (c * (n : ℝ) ^ 2) ≤ s →
      ¬ Tendsto (fun k => (reply answerOne c)^[k] (fun _ : ConeSwitch.Place n => s)) atTop
        (𝓝 0)) := by
  have hnm : (n : ℝ) = 2 * m := by rw [hn]; push_cast; ring
  have hGm : c * (n : ℝ) ^ 2 = 4 * (c * (m : ℝ) ^ 2) := by rw [hnm]; ring
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  have hc : 0 ≤ c := by
    by_contra h; have h' := lt_of_not_ge h; nlinarith
  have hG0 : 0 < c * (n : ℝ) ^ 2 := by linarith
  refine ⟨fun s hs0 hs => tendsto_silence answerOne hc hs0 ?_ (fun _ => hs0) (fun _ => le_rfl),
    fun s hs => (answerOne_lights hm1 (by omega) (by linarith) ?_).2⟩
  · rwa [lt_div_iff₀ hG0, mul_comm] at hs
  · rw [hGm] at hs
    calc 2 / (c * (m : ℝ) ^ 2) = 8 / (4 * (c * (m : ℝ) ^ 2)) := by
          field_simp; ring
      _ ≤ s := hs

/-- **The level starts that light form an up-set.** If a level start `s' ≥ s ≥ 0` ends silent, so
does `s`. So "the least level start that lights" is the infimum of an up-set. -/
theorem level_silent_of_le (a : Ans) {c : ℝ} (hc : 0 ≤ c) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (h : Tendsto (fun k => (reply a c)^[k] (fun _ : ConeSwitch.Place n => s')) atTop (𝓝 0)) :
    Tendsto (fun k => (reply a c)^[k] (fun _ : ConeSwitch.Place n => s)) atTop (𝓝 0) := by
  have hm := reply_mono (n := n) a hc
  rw [tendsto_pi_nhds] at h ⊢
  intro z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h z) (fun k => ?_)
    (fun k => hm.iterate k (fun _ => hss) z)
  have h0 := hm.iterate k (show (0 : ConeSwitch.Place n → ℝ) ≤ fun _ => s from fun _ => hs) z
  rw [Function.iterate_fixed (reply_zero a c)] at h0
  exact h0

/-! ## 8. Statement 7: per unit of surface -/

/-- ADDED candidate encoding, adopts nothing. **The product reply per unit of surface**: both
readings divided by the number of cells `n`. -/
def replyU (a : Ans) (c : ℝ) (e : ConeSwitch.Place n → ℝ) : ConeSwitch.Place n → ℝ :=
  fun z => a.g (c * (dnL z.1.1 (pos e) / n) * (acL z.1.2 (pos e) / n))

/-- **Statement 7.** Per unit of surface the map is the product reply with `c / n²`; its `G` is
`(c / n²) n² = c`. -/
theorem replyU_eq (a : Ans) (c : ℝ) : replyU (n := n) a c = reply a (c / (n : ℝ) ^ 2) := by
  funext e z; simp only [replyU, reply]; congr 1; ring

/-- **Statement 7, silence.** Per unit of surface, every start between silence and `ε` with
`c ε < 1` ends silent, for every `n ≥ 1`. -/
theorem replyU_silence (a : Ans) {c ε : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hcε : c * ε < 1)
    {e : ConeSwitch.Place n → ℝ} (h0 : 0 ≤ e) (h1 : e ≤ fun _ => ε) :
    Tendsto (fun k => (replyU a c)^[k] e) atTop (𝓝 0) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [replyU_eq]
  refine tendsto_silence a (by positivity) hε ?_ h0 h1
  rwa [div_mul_cancel₀ c (pow_ne_zero 2 hn0)]

/-- **Statement 7, lights (even `n = 2 m`, `answerOne`).** Per unit of surface, with `c ≥ 16`, every
level start `s ≥ 8 / c` lights, and every level start `0 ≤ s < 1 / c` ends silent: no dependence
on `n`. -/
theorem replyU_threshold {c : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hn : n = 2 * m) (hc : 16 ≤ c) :
    (∀ s : ℝ, 0 ≤ s → s < 1 / c →
      Tendsto (fun k => (replyU answerOne c)^[k] (fun _ : ConeSwitch.Place n => s)) atTop (𝓝 0)) ∧
    (∀ s : ℝ, 8 / c ≤ s →
      ¬ Tendsto (fun k => (replyU answerOne c)^[k] (fun _ : ConeSwitch.Place n => s)) atTop
        (𝓝 0)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hcc : c / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = c := div_mul_cancel₀ c (pow_ne_zero 2 hn0)
  rw [replyU_eq]
  have := answerOne_threshold (c := c / (n : ℝ) ^ 2) hm1 hn (by rw [hcc]; exact hc)
  rw [hcc] at this
  exact this

/-! ## 9. Repetition from the ceiling (continuous answers) -/

theorem reply_continuous (a : Ans) (hg : Continuous a.g) (c : ℝ) :
    Continuous (reply (n := n) a c) := by
  have hp : Continuous (pos (n := n)) :=
    continuous_pi fun z => (continuous_apply z).max continuous_const
  refine continuous_pi fun z => hg.comp ?_
  exact (continuous_const.mul ((dnL z.1.1).continuous_of_finiteDimensional.comp hp)).mul
    ((acL z.1.2).continuous_of_finiteDimensional.comp hp)

/-- **Repetition from the ceiling reaches the greatest resting state** (continuous answer, `c ≥ 0`). -/
theorem ceil_tendsto_greatest (a : Ans) (hg : Continuous a.g) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k => (reply (n := n) a c)^[k] (ceil a)) atTop
      (𝓝 (gfpBox (reply (n := n) a c) 0 (ceil a))) :=
  iterate_top_tendsto (reply_mono a hc) (reply_continuous a hg c) (reply_zero a c).ge
    (reply_le_ceil a c _) (zero_le_ceil a)

theorem answerOne_continuous : Continuous answerOne.g := CoupledMemory.answer_continuous 1

end

end ObeliskV1.ProductReply
