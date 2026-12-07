import Mathlib
import ObeliskV6.Analysis.V1.MediumWalk
import ObeliskV6.Analysis.V1.LandingKernel
import ObeliskV6.Analysis.V1.ConeSwitch

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/KeepsTime.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A surface that records arrivals by cell and step (ADDED candidate encoding, adopts nothing)

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #189**. Brief and results: `records/runs/20261112-keeps-time/brief.md`,
`records/runs/20261112-keeps-time/RESULTS.md`. Outside the build root (not imported by
`Obelisk.lean`): build with `lake build ObeliskV1.KeepsTime`; axioms in
`check/KeepsTimeAxioms.lean`. No existing module is changed.

**ADDED candidate encoding, adopts nothing.** A surface that records what arrives at each cell at
each step is an encoding stated here for its consequences only; nothing here says the surface does
so. Nothing here is read as, or measures, activation. No meaning is proposed for any held item
(whether arrivals add, which medium acts). No definition is motivated by Canonicle or any other
application.

*Note 2026-11-13 (agent-written; head session `b7231f99`, tracker #211; docstring only, no statement
or proof changed):* of the two items named above as held, whether arrivals add has since been
answered by Will: the surface adds up what arrives by the two arms (W-097, TC-040). Which medium
acts stays open.

Coordinates and conventions (all ADDED).

* Places are C-057's lattice `ConeSwitch.Place n`: `z.1.1` the down cell `i`, `z.1.2` the across
  cell `j`, `j ≤ i`. The departure is `dep z = i - j` (cells between the two arms' landing points).
  The hand-off brief's `(ac, dn)` is `(j + 1, i + 1)`.
* The medium is C-042's walk `MediumWalk.walk a pD pX` (switching chance `a`, shares `pD` and
  `pX` started down and across). Its strip index `m` counts down steps; `m = 0` is the across cast
  point. A place at departure `d ≥ 1` is the walk with cast length `d`, i.e. `walk a pD pX (d - 1)`
  (the state after `d` steps). Strip index `m` of a place is surface cell `j + m`: index `0` is the
  across cell `j`, index `d` the down cell `i` (with `a = 0` the down share sits at index `d` and
  the across share at index `0`, `MediumWalk.cast_points`).
* Everything a place of departure `d` casts arrives at step `d` (C-042 item 1). The step is recorded
  as `d`.
* A surface place (`d = 0`) is not covered by the walk (`walk` starts after one step). Convention:
  it lands whole, `pD + pX`, on its own cell at step `0`. This agrees with the pinned
  `mix_check.py` (`walk_kernel(0, ...) = {0: 1}` with `pD + pX = 1`).
-/

namespace ObeliskV1.KeepsTime

open Finset ObeliskV1.MediumWalk ObeliskV1.LandingKernel ObeliskV1.ConeSwitch

noncomputable section

/-! ## 1. The spread of one departure -/

/-- ADDED candidate encoding, adopts nothing. `kappa a pD pX d m`: the amount a place of departure
`d` lands `m` cells along its strip from its across cell. For `d ≥ 1` it is the walk's total at
strip index `m` after `d` steps; for `d = 0` it is `pD + pX` at `m = 0` (convention above). -/
def kappa (a pD pX : ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then pD + pX else 0
  | t + 1, m => tot (walk a pD pX t) m

theorem kappa_zero (a pD pX : ℝ) (m : ℕ) : kappa a pD pX 0 m = if m = 0 then pD + pX else 0 := rfl

theorem kappa_succ (a pD pX : ℝ) (t m : ℕ) : kappa a pD pX (t + 1) m = tot (walk a pD pX t) m :=
  rfl

/-- **Statement 1 (strip).** Nothing lands beyond the down cell: `kappa d m = 0` for `m > d`. -/
theorem kappa_support (a pD pX : ℝ) {d m : ℕ} (hm : d < m) : kappa a pD pX d m = 0 := by
  cases d with
  | zero => simp [kappa, show m ≠ 0 by omega]
  | succ t =>
    rw [kappa_succ, tot, walk_support a pD pX t m (by omega)]
    simp

/-- **Statement 1 (total).** The profile of every departure has total `pD + pX` (C-042 item 4,
`MediumWalk.walk_mass`), for every real switching chance. -/
theorem kappa_sum (a pD pX : ℝ) (d : ℕ) : ∑ m ∈ range (d + 1), kappa a pD pX d m = pD + pX := by
  cases d with
  | zero => simp [kappa]
  | succ t => simpa [kappa_succ] using walk_mass a pD pX t

/-- **Statement 1 (non-negative).** For `0 ≤ a ≤ 1` and a non-negative split the profile is
non-negative (`MediumWalk.walk_nonneg`). -/
theorem kappa_nonneg (a pD pX : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hD : 0 ≤ pD) (hX : 0 ≤ pX)
    (d m : ℕ) : 0 ≤ kappa a pD pX d m := by
  cases d with
  | zero => simp only [kappa]; split_ifs <;> linarith
  | succ t =>
    rw [kappa_succ, tot]
    have := walk_nonneg a pD pX ha0 ha1 hD hX t m
    linarith [this.1, this.2]

/-- **Statement 1 (not zero).** If `pD + pX ≠ 0`, every departure's profile is not identically
zero, and its first non-zero offset is at most `d`. -/
theorem kappa_ne_zero (a pD pX : ℝ) (hp : pD + pX ≠ 0) (d : ℕ) :
    ∃ m ≤ d, kappa a pD pX d m ≠ 0 := by
  by_contra h
  push Not at h
  have hs := kappa_sum a pD pX d
  rw [Finset.sum_eq_zero fun m hm => h m (by simp at hm; omega)] at hs
  exact hp hs.symm

/-- **Statement 1 (the two ends).** At departure `d = t + 1` the across end holds
`pX (1 - a)^t` and the down end `pD (1 - a)^t` (C-042 item 2, `MediumWalk.cast_points`). -/
theorem kappa_ends (a pD pX : ℝ) (t : ℕ) :
    kappa a pD pX (t + 1) 0 = pX * (1 - a) ^ t ∧
      kappa a pD pX (t + 1) (t + 1) = pD * (1 - a) ^ t := by
  obtain ⟨c1, c2⟩ := cast_points a pD pX t
  obtain ⟨z1, z2⟩ := walk_ends_zero a pD pX t
  refine ⟨?_, ?_⟩
  · rw [kappa_succ, tot, z1, c2]; ring
  · rw [kappa_succ, tot, z2, c1]; ring

/-- The walk with no switching: the down share at the down end, the across share at the across
end, nothing between. -/
theorem walk_sharp (pD pX : ℝ) (t k : ℕ) :
    walk 0 pD pX t k = if k = t + 1 then (pD, 0) else if k = 0 then (0, pX) else (0, 0) := by
  induction t generalizing k with
  | zero => simp [walk, init]
  | succ t ih =>
    simp only [walk, step, sub_zero, one_mul, zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ih]
    · have hk0 : k ≠ 0 := by omega
      simp only [hk0, ite_false]
      rw [ih (k - 1), ih k]
      apply Prod.ext
      · simp only
        split_ifs <;> first | rfl | omega
      · simp only
        split_ifs <;> rfl

/-- **Statement 1, sharp casting.** With switching chance zero the profile of departure `d` is
`pX` at offset `0` plus `pD` at offset `d` (for `d = 0` the two coincide: `pD + pX`). -/
theorem kappa_sharp (pD pX : ℝ) (d m : ℕ) :
    kappa 0 pD pX d m = (if m = 0 then pX else 0) + (if m = d then pD else 0) := by
  cases d with
  | zero => simp only [kappa]; split_ifs <;> ring
  | succ t =>
    rw [kappa_succ, tot, walk_sharp]
    by_cases h1 : m = t + 1
    · subst h1; simp
    · by_cases h0 : m = 0
      · subst h0; simp
      · simp [h1, h0]

/-! ## 2. Sliding a spread that is not zero loses nothing -/

/-- ADDED candidate encoding, adopts nothing (a tool). A profile `κ` on offsets slid along a line
and weighted by `x`: `(slide κ x) k = Σ_{j ≤ k} κ (k - j) x j`. Weights on finitely many positions
are the case `x` zero beyond them. -/
def slide (κ : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun x k := ∑ j ∈ range (k + 1), κ (k - j) * x j
  map_add' x y := by
    funext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem slide_apply (κ x : ℕ → ℝ) (k : ℕ) :
    slide κ x k = ∑ j ∈ range (k + 1), κ (k - j) * x j := rfl

/-- **Statement 2.** If the profile is not identically zero, the only weights whose slid arrivals
all vanish are zero. (Argument from the first non-zero offset `m₀`: the arrival at `j + m₀` sees
`x j` through `κ m₀` and only earlier positions otherwise.) -/
theorem slide_eq_zero {κ : ℕ → ℝ} (hκ : ∃ m, κ m ≠ 0) {x : ℕ → ℝ} (hx : slide κ x = 0) :
    x = 0 := by
  classical
  set m₀ := Nat.find hκ with hm₀
  have hspec : κ m₀ ≠ 0 := Nat.find_spec hκ
  have hmin : ∀ m < m₀, κ m = 0 := fun m hm => by
    have := Nat.find_min hκ hm; push Not at this; exact this
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h := congrFun hx (j + m₀)
    rw [slide_apply, Pi.zero_apply] at h
    rw [Finset.sum_eq_single j] at h
    · rw [show j + m₀ - j = m₀ by omega] at h
      exact (mul_eq_zero.1 h).resolve_left hspec
    · intro j' hj' hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j' hlt, Pi.zero_apply, mul_zero]
      · simp only [Finset.mem_range] at hj'
        rw [hmin _ (by omega), zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **Statement 2, as injectivity.** -/
theorem slide_injective {κ : ℕ → ℝ} (hκ : ∃ m, κ m ≠ 0) : Function.Injective (slide κ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun x hx => slide_eq_zero hκ hx

/-- **Statement 2, sharp.** Sliding a profile loses nothing exactly when the profile is not
identically zero. -/
theorem slide_injective_iff (κ : ℕ → ℝ) : Function.Injective (slide κ) ↔ ∃ m, κ m ≠ 0 := by
  refine ⟨fun h => ?_, slide_injective⟩
  by_contra hc
  push Not at hc
  have h0 : slide κ (Pi.single 0 1) = slide κ 0 := by
    funext k; simp [slide_apply, hc]
  have := congrFun (h h0) 0
  simp at this

/-! ## 3. Arrivals recorded by cell and step recover every place -/

/-- ADDED candidate encoding, adopts nothing. The departure of a lattice place: `i - j`. -/
def dep {n : ℕ} (z : ConeSwitch.Place n) : ℕ := (z.1.1 : ℕ) - z.1.2

theorem dep_lt {n : ℕ} (z : ConeSwitch.Place n) : dep z < n := by
  unfold dep; have := z.1.1.isLt; omega

/-- ADDED candidate encoding, adopts nothing. The share of what place `z` casts that lands on cell
`k`: the profile of its departure, slid to start at its across cell. -/
def coef (a pD pX : ℝ) {n : ℕ} (z : ConeSwitch.Place n) (k : Fin n) : ℝ :=
  if (z.1.2 : ℕ) ≤ k then kappa a pD pX (dep z) ((k : ℕ) - z.1.2) else 0

/-- **Statement 1 (strip), on the lattice.** A place lands only on the cells of its own strip,
from its across cell to its down cell. -/
theorem coef_outside (a pD pX : ℝ) {n : ℕ} (z : ConeSwitch.Place n) (k : Fin n)
    (hk : (k : ℕ) < z.1.2 ∨ (z.1.1 : ℕ) < k) : coef a pD pX z k = 0 := by
  unfold coef
  split_ifs with h
  · have hz : (z.1.2 : ℕ) ≤ z.1.1 := z.2
    exact kappa_support a pD pX (by unfold dep; omega)
  · rfl

/-- ADDED candidate encoding, adopts nothing. The arrival at cell `k` at step `s`: what the places
of departure `s` land on `k`. A surface that records arrivals by cell and step is this map. -/
def arrT (a pD pX : ℝ) {n : ℕ} : (ConeSwitch.Place n → ℝ) →ₗ[ℝ] (Fin n → ℕ → ℝ) :=
  LinearMap.pi fun k => LinearMap.pi fun s => lin fun z => if dep z = s then coef a pD pX z k else 0

theorem arrT_apply (a pD pX : ℝ) {n : ℕ} (e : ConeSwitch.Place n → ℝ) (k : Fin n) (s : ℕ) :
    arrT a pD pX e k s = ∑ z, (if dep z = s then coef a pD pX z k else 0) * e z := rfl

/-- **Statement 3, one step at a time.** If `pD + pX ≠ 0`, the arrivals at step `s` (at every
cell) vanish only if the pattern vanishes at every place of departure `s`. -/
theorem step_block (a pD pX : ℝ) (hp : pD + pX ≠ 0) {n : ℕ} (e : ConeSwitch.Place n → ℝ) (s : ℕ)
    (h : ∀ k, arrT a pD pX e k s = 0) : ∀ z, dep z = s → e z = 0 := by
  classical
  have hκ : ∃ m, kappa a pD pX s m ≠ 0 := by
    obtain ⟨m, -, hm⟩ := kappa_ne_zero a pD pX hp s; exact ⟨m, hm⟩
  set m₀ := Nat.find hκ with hm₀
  have hspec : kappa a pD pX s m₀ ≠ 0 := Nat.find_spec hκ
  have hmin : ∀ m < m₀, kappa a pD pX s m = 0 := fun m hm => by
    have := Nat.find_min hκ hm; push Not at this; exact this
  have hm₀s : m₀ ≤ s := by
    by_contra hc; exact hspec (kappa_support a pD pX (by omega))
  -- strong induction on the across cell
  suffices H : ∀ j : ℕ, ∀ z : ConeSwitch.Place n, dep z = s → (z.1.2 : ℕ) = j → e z = 0 from
    fun z hz => H _ z hz rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro z hz hj
    have hzle : (z.1.2 : ℕ) ≤ z.1.1 := z.2
    have hlt : j + m₀ < n := by
      have := z.1.1.isLt; unfold dep at hz; omega
    have hk := h ⟨j + m₀, hlt⟩
    rw [arrT_apply, Finset.sum_eq_single z] at hk
    · have hc : (z.1.2 : ℕ) ≤ j + m₀ := by omega
      simp only [hz, coef, ite_true, hc] at hk
      rw [show j + m₀ - (z.1.2 : ℕ) = m₀ by omega] at hk
      exact (mul_eq_zero.1 hk).resolve_left hspec
    · intro z' _ hne
      by_cases hd : dep z' = s
      · simp only [hd, ite_true]
        rcases lt_trichotomy (z'.1.2 : ℕ) j with hl | he | hg
        · rw [ih _ hl z' hd rfl, mul_zero]
        · exfalso; apply hne
          have h2 : z'.1.2 = z.1.2 := Fin.ext (by omega)
          have hz2 : (z'.1.2 : ℕ) ≤ z'.1.1 := z'.2
          have h1 : z'.1.1 = z.1.1 := Fin.ext (by unfold dep at hd hz; omega)
          exact Subtype.ext (Prod.ext h1 h2)
        · rw [coef]
          split_ifs with hc
          · simp only at hc ⊢
            rw [hd, hmin _ (by omega), zero_mul]
          · rw [zero_mul]
      · simp only [hd, ite_false, zero_mul]
    · intro hz'; exact absurd (Finset.mem_univ z) hz'

/-- **Statement 3.** If `pD + pX ≠ 0`, for every real switching chance, the map from patterns over
the places to the arrivals indexed by (cell, step) is one-to-one. -/
theorem arrT_injective (a pD pX : ℝ) (hp : pD + pX ≠ 0) {n : ℕ} :
    Function.Injective (arrT a pD pX (n := n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro e he
  funext z
  exact step_block a pD pX hp e (dep z) (fun k => by rw [he]; rfl) z rfl

/-- **Statement 3, as equality.** Two patterns with the same arrivals at every cell and step are
equal. -/
theorem eq_of_arrT (a pD pX : ℝ) (hp : pD + pX ≠ 0) {n : ℕ} {e e' : ConeSwitch.Place n → ℝ}
    (h : ∀ k s, arrT a pD pX e k s = arrT a pD pX e' k s) : e = e' :=
  arrT_injective a pD pX hp (funext fun k => funext fun s => h k s)

/-- **Statement 3, in rank form.** What the arrivals register has dimension the number of places,
`n (n + 1) / 2`. -/
theorem arrT_finrank (a pD pX : ℝ) (hp : pD + pX ≠ 0) {n : ℕ} :
    2 * Module.finrank ℝ (LinearMap.range (arrT a pD pX (n := n))) = n * (n + 1) := by
  rw [LinearMap.finrank_range_of_inj (arrT_injective a pD pX hp), Module.finrank_fintype_fun_eq_card]
  exact card_place n

/-- The surface places' share under the convention: `pD + pX` on their own cell. -/
theorem coef_dg (a pD pX : ℝ) {n : ℕ} (k l : Fin n) :
    coef a pD pX (dg k) l = if k = l then pD + pX else 0 := by
  have hd : dep (dg k) = 0 := by simp [dep, dg]
  have h2 : ((dg k).1.2 : ℕ) = k := rfl
  rw [coef, hd, h2]
  by_cases h : k = l
  · subst h; simp [kappa]
  · have h' : (k : ℕ) ≠ l := fun e => h (Fin.ext e)
    simp only [h, ite_false]
    split_ifs with h1
    · rw [kappa_zero]
      simp only [Nat.sub_ne_zero_of_lt (lt_of_le_of_ne h1 h'), ite_false]
    · rfl

/-- **Statement 3, the hypothesis is needed.** If `pD + pX = 0` (and there is at least one cell),
a surface place's sending is lost under the convention, and the map is not one-to-one. -/
theorem arrT_not_injective (a pD pX : ℝ) (hp : pD + pX = 0) {n : ℕ} (hn : 0 < n) :
    ¬ Function.Injective (arrT a pD pX (n := n)) := by
  intro hinj
  have h0 : arrT a pD pX (Pi.single (dg ⟨0, hn⟩) (1 : ℝ)) = arrT a pD pX 0 := by
    funext k s
    simp only [arrT_apply, Pi.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [coef_dg, hp]; simp
  have := congrFun (hinj h0) (dg ⟨0, hn⟩)
  simp at this

/-! ## 4. Summed over steps it is one landing -/

/-- **Statement 4.** The arrivals at a cell summed over all steps are C-069's landing
(`LandingKernel.landing`) with unit weights and the shares `coef`, i.e. the medium whose shares
are the slid profiles. -/
theorem sum_arrT (a pD pX : ℝ) {n : ℕ} (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    ∑ s ∈ range n, arrT a pD pX e k s = landing (fun _ => 1) (coef a pD pX) e k := by
  simp only [arrT_apply, landing, LinearMap.pi_apply, lin_apply, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range, dep_lt z, ite_true]

/-- Rescaling: with `pD + pX ≠ 0` the summed landing is the landing with weights `pD + pX` and
shares `coef / (pD + pX)`. -/
theorem landing_coef_eq (a pD pX : ℝ) (hp : pD + pX ≠ 0) {n : ℕ} :
    landing (n := n) (fun _ => 1) (coef a pD pX) =
      landing (fun _ => pD + pX) (fun z k => coef a pD pX z k / (pD + pX)) := by
  apply LinearMap.ext; intro e; funext k
  simp only [landing, LinearMap.pi_apply, lin_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  field_simp

/-- **Statement 4, the count.** If `pD + pX ≠ 0`, for every real switching chance, the arrivals
summed over steps register exactly `n` things and lose `n (n - 1) / 2` dimensions. (Each surface
place lands whole on its own cell under the convention, `coef_dg`, so `landing_finrank` applies.) -/
theorem summed_finrank (a pD pX : ℝ) (hp : pD + pX ≠ 0) {n : ℕ} :
    Module.finrank ℝ (LinearMap.range (landing (n := n) (fun _ => 1) (coef a pD pX))) = n ∧
      2 * Module.finrank ℝ (LinearMap.ker (landing (n := n) (fun _ => 1) (coef a pD pX))) =
        n * (n - 1) := by
  rw [landing_coef_eq a pD pX hp]
  refine landing_finrank (fun _ => hp) fun k l => ?_
  rw [coef_dg]
  split_ifs
  · field_simp
  · simp

/-- **Statement 4, with C-057's area weights** (a surface place counting half), when
`pD + pX = 1`. -/
theorem summed_area_finrank (a pD pX : ℝ) (hp : pD + pX = 1) {n : ℕ} :
    Module.finrank ℝ (LinearMap.range (landing (n := n) coneA (coef a pD pX))) = n ∧
      2 * Module.finrank ℝ (LinearMap.ker (landing (n := n) coneA (coef a pD pX))) =
        n * (n - 1) :=
  landing_finrank coneA_dg_ne fun k l => by rw [coef_dg, hp]

/-- With switching chance zero a place lands `pD` on its down cell and `pX` on its across cell. -/
theorem coef_sharp (pD pX : ℝ) {n : ℕ} (z : ConeSwitch.Place n) (k : Fin n) :
    coef 0 pD pX z k = (if z.1.1 = k then pD else 0) + (if z.1.2 = k then pX else 0) := by
  have hz : (z.1.2 : ℕ) ≤ z.1.1 := z.2
  unfold coef dep
  by_cases hjk : (z.1.2 : ℕ) ≤ k
  · simp only [hjk, ite_true, kappa_sharp]
    rw [add_comm]
    congr 1
    · by_cases h : z.1.1 = k
      · have : (k : ℕ) - z.1.2 = (z.1.1 : ℕ) - z.1.2 := by rw [h]
        simp [h, this]
      · have : (k : ℕ) - z.1.2 ≠ (z.1.1 : ℕ) - z.1.2 := by
          intro e; apply h; apply Fin.ext; omega
        simp [h, this]
    · by_cases h : z.1.2 = k
      · simp [h]
      · have : (k : ℕ) - z.1.2 ≠ 0 := by
          intro e; apply h; apply Fin.ext; omega
        simp [h, this]
  · have h1 : z.1.1 ≠ k := fun e => by rw [Fin.ext_iff] at e; omega
    have h2 : z.1.2 ≠ k := fun e => hjk (by rw [e])
    simp [hjk, h1, h2]

/-- With switching chance zero and shares `p`, `1 - p` the shares are C-057's sharp cast. -/
theorem coef_sharp_coneK (p : ℝ) {n : ℕ} : coef (n := n) 0 p (1 - p) = coneK p := by
  funext z k
  rw [coef_sharp]
  rfl

/-- **Statement 4, sharp casting.** With switching chance zero and shares `p`, `1 - p`, the
arrivals summed over steps are C-069's added arrivals `addArr p` (so `addArr_finrank` gives the
count `n`). -/
theorem summed_sharp (p : ℝ) {n : ℕ} (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    ∑ s ∈ range n, arrT 0 p (1 - p) e k s = addArr p e k := by
  rw [sum_arrT, addArr_eq, coef_sharp_coneK]

/-! ## 5. A turning square (sharp casting, even split) -/

/-- A tool only: the indicator that cell `k` is cell number `m`. -/
def ind {n : ℕ} (m : ℕ) (k : Fin n) : ℝ := if m = (k : ℕ) then 1 else 0

theorem sum_ind {n : ℕ} (m : ℕ) (hm : m < n) : ∑ k : Fin n, ind m k = 1 := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp [ind]
  · intro k _ hk
    have : m ≠ (k : ℕ) := fun e => hk (Fin.ext e.symm)
    simp [ind, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ind_mul {n : ℕ} (m m' : ℕ) (k : Fin n) :
    ind m k * ind m' k = if m = m' then ind m k else 0 := by
  unfold ind
  split_ifs <;> first | omega | norm_num

section turning

variable {n : ℕ} (w : ConeSwitch.Place (n - 2))

/-- ADDED candidate encoding, adopts nothing. The departure of the square's first corner
`(a + 1, b + 1)`: `D = a - b`. The four corners have departures `D`, `D + 1`, `D + 2`, `D + 1`. -/
def D : ℕ := (w.1.1 : ℕ) - w.1.2

/-- The cells that hear the square's first step: the down cell `a + 1` and the across cell
`b + 1` (one cell counted twice when `a = b`). -/
def Acell (k : Fin n) : ℝ := ind (w.1.1 + 1) k + ind (w.1.2 + 1) k

/-- The cells that hear the square's last step: the down cell `a + 2` and the across cell `b`. -/
def Bcell (k : Fin n) : ℝ := ind (w.1.1 + 2) k + ind w.1.2 k

theorem dep_c0 : dep (c0 (n := n) w) = D w := by simp [dep, c0, D]
theorem dep_c1 : dep (c1 (n := n) w) = D w + 1 := by
  have := w_le w; simp [dep, c1, D]; omega
theorem dep_c2 : dep (c2 (n := n) w) = D w + 2 := by
  have := w_le w; simp [dep, c2, D]; omega
theorem dep_c3 : dep (c3 (n := n) w) = D w + 1 := by
  have := w_le w; simp [dep, c3, D]; omega

/-- **Statement 5, the real statement.** Sharp casting, even split: the arrivals of a unit-square
pattern, by cell and step. A cell hears `+1/2` at step `D` and `-1/2` at step `D + 1` for each
time it is a cell of the first kind (`Acell`), and `-1/2` at step `D + 1` and `+1/2` at step
`D + 2` for each time it is a cell of the second kind (`Bcell`): two corners of opposite sign one
step apart. -/
theorem arrT_sq (k : Fin n) (s : ℕ) :
    arrT 0 (1 / 2) (1 / 2) (sq w) k s =
      1 / 2 * (Acell w k * (if s = D w then 1 else 0) -
        (Acell w k + Bcell w k) * (if s = D w + 1 then 1 else 0) +
          Bcell w k * (if s = D w + 2 then 1 else 0)) := by
  have h : arrT 0 (1 / 2) (1 / 2) (sq w) k s =
      lin (fun z => if dep z = s then coef 0 (1 / 2) (1 / 2) z k else 0) (sq w) := rfl
  rw [h, lin_sq, dep_c0, dep_c1, dep_c2, dep_c3]
  simp only [coef_sharp, Acell, Bcell, ind, Fin.ext_iff, c0, c1, c2, c3]
  rcases (show s = D w ∨ s = D w + 1 ∨ s = D w + 2 ∨
      (s ≠ D w ∧ s ≠ D w + 1 ∧ s ≠ D w + 2) by omega) with hs | hs | hs | ⟨h0, h1, h2⟩
  · subst hs
    simp only [ite_true, show D w ≠ D w + 1 by omega, show D w ≠ D w + 2 by omega,
      show D w + 1 ≠ D w by omega, show D w + 2 ≠ D w by omega, ite_false]
    split_ifs <;> ring
  · subst hs
    simp only [ite_true, show D w + 1 ≠ D w by omega, show D w + 1 ≠ D w + 2 by omega,
      show D w + 2 ≠ D w + 1 by omega, show D w ≠ D w + 1 by omega, ite_false]
    split_ifs <;> ring
  · subst hs
    simp only [ite_true, show D w + 2 ≠ D w by omega, show D w + 2 ≠ D w + 1 by omega,
      show D w ≠ D w + 2 by omega, show D w + 1 ≠ D w + 2 by omega, ite_false]
    split_ifs <;> ring
  · have e0 : D w ≠ s := fun e => h0 e.symm
    have e1 : D w + 1 ≠ s := fun e => h1 e.symm
    have e2 : D w + 2 ≠ s := fun e => h2 e.symm
    simp only [h0, h1, h2, e0, e1, e2, ite_false]
    ring

/-- The general link between a turning pattern and the time record (any medium of this module):
weighting each place by `u ^ (its departure)` and summing one landing gives the generating
function, in `u`, of the arrivals recorded by step. -/
theorem phase_landing (a pD pX : ℝ) (e : ConeSwitch.Place n → ℝ) (k : Fin n) (u : ℂ) :
    ∑ z, ((coef a pD pX z k * e z : ℝ) : ℂ) * u ^ dep z =
      ∑ s ∈ range n, u ^ s * (arrT a pD pX e k s : ℂ) := by
  simp only [arrT_apply, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (dep z)]
  · simp only [ite_true]; push_cast; ring
  · intro s _ hs
    have : dep z ≠ s := fun e => hs e.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_range.2 (dep_lt z)) h

/-- ADDED candidate encoding, adopts nothing (hand-off A6). The arrivals, summed over steps, of the
unit-square pattern with each corner `c` weighted by `u ^ dep c` (`u = z⁻¹`, `z = e^{iθ}`: the
pattern's phase advances by `θ` per unit of departure), under sharp casting with an even split. -/
def turnArr (u : ℂ) (k : Fin n) : ℂ :=
  ∑ c, ((coef 0 (1 / 2) (1 / 2) c k * sq w c : ℝ) : ℂ) * u ^ dep c

theorem D_add_two_lt : D w + 2 < n := by
  have := w_lt w; unfold D; omega

/-- **Statement 5, closed form.** `turnArr u k = ½ u^D (1 - u) (A_k - u B_k)`. -/
theorem turnArr_eq (u : ℂ) (k : Fin n) :
    turnArr w u k = 1 / 2 * u ^ D w * (1 - u) * ((Acell w k : ℂ) - u * (Bcell w k : ℂ)) := by
  have hD := D_add_two_lt w
  rw [turnArr, phase_landing]
  have hs : ∀ s, u ^ s * (arrT 0 (1 / 2) (1 / 2) (sq w) k s : ℂ) =
      (if s = D w then u ^ D w * ((Acell w k : ℂ) / 2) else 0) -
        (if s = D w + 1 then u ^ (D w + 1) * (((Acell w k : ℂ) + Bcell w k) / 2) else 0) +
          (if s = D w + 2 then u ^ (D w + 2) * ((Bcell w k : ℂ) / 2) else 0) := by
    intro s
    rw [arrT_sq]
    rcases (show s = D w ∨ s = D w + 1 ∨ s = D w + 2 ∨
        (s ≠ D w ∧ s ≠ D w + 1 ∧ s ≠ D w + 2) by omega) with h | h | h | ⟨h0, h1, h2⟩
    · subst h
      simp only [ite_true, show D w ≠ D w + 1 by omega, show D w ≠ D w + 2 by omega, ite_false]
      push_cast; ring
    · subst h
      simp only [ite_true, show D w + 1 ≠ D w by omega, show D w + 1 ≠ D w + 2 by omega,
        ite_false]
      push_cast; ring
    · subst h
      simp only [ite_true, show D w + 2 ≠ D w by omega, show D w + 2 ≠ D w + 1 by omega,
        ite_false]
      push_cast; ring
    · simp only [h0, h1, h2, ite_false]
      push_cast; ring
  simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_range, show D w < n by omega, show D w + 1 < n by omega, hD, ite_true]
  ring

theorem Acell_mul_Bcell (k : Fin n) : Acell w k * Bcell w k = 0 := by
  have := w_le w
  simp only [Acell, Bcell, add_mul, mul_add, ind_mul]
  simp only [show (w.1.1 : ℕ) + 1 ≠ w.1.1 + 2 by omega, show (w.1.1 : ℕ) + 1 ≠ w.1.2 by omega,
    show (w.1.2 : ℕ) + 1 ≠ w.1.1 + 2 by omega, show (w.1.2 : ℕ) + 1 ≠ w.1.2 by omega, ite_false]
  ring

theorem Acell_nonneg (k : Fin n) : 0 ≤ Acell w k := by
  unfold Acell ind; split_ifs <;> norm_num

theorem Bcell_nonneg (k : Fin n) : 0 ≤ Bcell w k := by
  unfold Bcell ind; split_ifs <;> norm_num

/-- **Statement 5, cell by cell.** With `‖u‖ = 1`, the arrival at cell `k` has modulus
`‖1 - u‖ / 2` times the number of times `k` is one of the four cells `a + 1`, `b + 1`, `a + 2`,
`b` (`Acell + Bcell`). -/
theorem turnArr_norm (u : ℂ) (hu : ‖u‖ = 1) (k : Fin n) :
    ‖turnArr w u k‖ = ‖1 - u‖ / 2 * (Acell w k + Bcell w k) := by
  rw [turnArr_eq]
  have hAB := Acell_mul_Bcell w k
  have hA := Acell_nonneg w k
  have hB := Bcell_nonneg w k
  have key : ‖(Acell w k : ℂ) - u * (Bcell w k : ℂ)‖ = Acell w k + Bcell w k := by
    rcases mul_eq_zero.1 hAB with h | h
    · rw [h]; simp [hu, abs_of_nonneg hB]
    · rw [h]; simp [abs_of_nonneg hA]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hu, key, h2, one_pow]
  ring

theorem Acell_sq (k : Fin n) :
    Acell w k ^ 2 = ind (w.1.1 + 1) k + ind (w.1.2 + 1) k +
      2 * (if (w.1.1 : ℕ) = w.1.2 then ind (w.1.1 + 1) k else 0) := by
  unfold Acell ind
  split_ifs <;> first | omega | norm_num

theorem Bcell_sq (k : Fin n) : Bcell w k ^ 2 = ind (w.1.1 + 2) k + ind w.1.2 k := by
  have := w_le w
  unfold Bcell ind
  split_ifs <;> first | omega | norm_num

theorem sum_Acell_sq :
    ∑ k : Fin n, Acell w k ^ 2 = 2 + 2 * (if (w.1.1 : ℕ) = w.1.2 then 1 else 0) := by
  have := w_lt w; have := w_le w
  simp only [Acell_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_ind _ (by omega), sum_ind _ (by omega)]
  by_cases h : (w.1.1 : ℕ) = w.1.2
  · simp only [h, ite_true]
    rw [sum_ind _ (by omega)]; ring
  · simp [h]; ring

theorem sum_Bcell_sq : ∑ k : Fin n, Bcell w k ^ 2 = 2 := by
  have := w_lt w; have := w_le w
  simp only [Bcell_sq, Finset.sum_add_distrib]
  rw [sum_ind _ (by omega), sum_ind _ (by omega)]
  norm_num

/-- **Statement 5, the length squared.** With `‖u‖ = 1`: `Σ_k ‖turnArr u k‖² = ‖1 - u‖²` for a
square none of whose corners is a surface place (`b < a`), and `3/2 · ‖1 - u‖²` for a square with
a corner on the surface (`b = a`). -/
theorem turnArr_length_sq (u : ℂ) (hu : ‖u‖ = 1) :
    ∑ k, ‖turnArr w u k‖ ^ 2 =
      ‖1 - u‖ ^ 2 * (1 + (if (w.1.1 : ℕ) = w.1.2 then 1 else 0) / 2) := by
  have e : ∀ k, ‖turnArr w u k‖ ^ 2 = ‖1 - u‖ ^ 2 / 4 * (Acell w k ^ 2 + Bcell w k ^ 2) := by
    intro k
    rw [turnArr_norm w u hu]
    have := Acell_mul_Bcell w k
    linear_combination (‖1 - u‖ ^ 2 / 2) * this
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, sum_Acell_sq, sum_Bcell_sq]
  split_ifs <;> ring

/-- `‖1 - (e^{iθ})⁻¹‖ = 2 |sin (θ / 2)|`. -/
theorem norm_one_sub_inv_exp (θ : ℝ) :
    ‖1 - (Complex.exp (Complex.I * θ))⁻¹‖ = 2 * |Real.sin (θ / 2)| := by
  set z := Complex.exp (Complex.I * θ) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖z‖ = 1 := by
    rw [hz, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have : 1 - z⁻¹ = z⁻¹ * (z - 1) := by field_simp
  rw [this, norm_mul, norm_inv, hn, inv_one, one_mul, hz, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num

/-- **Statement 5 (hand-off A6).** Sharp casting, even split, the square's pattern turning by `θ`
per unit of departure (`u = (e^{iθ})⁻¹`). For a square none of whose corners is a surface place
(`b < a`) the length of the arrival vector is `2 |sin (θ / 2)|`; for a square with a corner on the
surface (`b = a`) it is `√6 |sin (θ / 2)|`. -/
theorem turning_length (θ : ℝ) :
    Real.sqrt (∑ k, ‖turnArr w (Complex.exp (Complex.I * θ))⁻¹ k‖ ^ 2) =
      (if (w.1.1 : ℕ) = w.1.2 then Real.sqrt 6 else 2) * |Real.sin (θ / 2)| := by
  have hu : ‖(Complex.exp (Complex.I * θ))⁻¹‖ = 1 := by
    rw [norm_inv, mul_comm, Complex.norm_exp_ofReal_mul_I, inv_one]
  rw [turnArr_length_sq w _ hu, norm_one_sub_inv_exp]
  split_ifs
  · rw [show (2 * |Real.sin (θ / 2)|) ^ 2 * (1 + 1 / 2) = 6 * |Real.sin (θ / 2)| ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
  · rw [show (2 * |Real.sin (θ / 2)|) ^ 2 * (1 + 0 / 2) = (2 * |Real.sin (θ / 2)|) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]

/-- **Statement 5, the four cells.** For a square none of whose corners is a surface place, the
four cells `a + 1`, `b + 1`, `a + 2`, `b` are distinct, and each has `Acell + Bcell = 1`; every
other cell has `0`. So the arrival vector has exactly four non-zero entries, each of modulus
`‖1 - u‖ / 2` (`turnArr_norm`), i.e. `|sin (θ / 2)|` at `u = (e^{iθ})⁻¹`. -/
theorem four_cells (hlt : (w.1.2 : ℕ) < w.1.1) (k : Fin n) :
    Acell w k + Bcell w k =
      if (k : ℕ) = w.1.1 + 1 ∨ (k : ℕ) = w.1.2 + 1 ∨ (k : ℕ) = w.1.1 + 2 ∨ (k : ℕ) = w.1.2
      then 1 else 0 := by
  unfold Acell Bcell ind
  split_ifs <;> first | omega | norm_num

end turning

end

end ObeliskV1.KeepsTime
