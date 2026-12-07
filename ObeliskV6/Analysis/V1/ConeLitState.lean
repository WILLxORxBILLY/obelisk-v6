import Mathlib
import ObeliskV6.Analysis.V1.SurfaceLoop
import ObeliskV6.Analysis.V1.ConeSwitch
import ObeliskV6.Analysis.V1.RoundTheAxis
import ObeliskV6.Analysis.V1.CheckLoopSwitch

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ConeLitState.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The cone's lit state, not only its leading pattern (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #174**. Brief and results: `records/runs/20261112-cone-lit-state/brief.md`,
`records/runs/20261112-cone-lit-state/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.ConeLitState`; axioms in
`check/ConeLitStateAxioms.lean`. No existing module is changed. It uses `Obelisk.SurfaceLoop`
(C-044: `loopM`, `loopMap`, `Response`, `Irreducible`, `fixed_pos`, `state_unique`, `switch_on`,
`switch_on_iff`, `exists_fixed_between`, `fixed_unique`), `Obelisk.ConeSwitch` (C-057: `placeT`,
`coneK`, `coneA`, `Place`, `latA`, `lattice_top`, `weighted_switch_iff`, `cone_switch_half`),
`Obelisk.RoundTheAxis` (C-059: `axisT`, `latA3`, `gram3`, `exists_top`, `concentrate`) and
`Obelisk.CheckLoopSwitch` (C-055 item 1: `lit_between`, `lit_order_one`, `lit_order_two`).

**ADDED candidate encoding, adopts nothing.** The five definitions below (`hub`, `arr`, `arrA`,
`liftF`, `surfMap`) are an agent's bookkeeping (a named place, and "what the lit state sends to the
surface"); they are not theory text. The standing assumptions are those of `ConeSwitch` (flat slice) and
`RoundTheAxis` (round the axis), each an example chosen to isolate the geometry. Nothing here is
read as, or measures, activation. No meaning is proposed for any held item, for the 45° angle or
for A. No way of counting is proposed for the theory: each result is stated for each count. No law
is chosen. No definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **The round trip is connected** (`cone_irreducible`, `axis_irreducible`; corrections at the end
  points `cone_not_irreducible_zero`, `cone_not_irreducible_one`, `axis_not_irreducible_zero`,
  `axis_not_irreducible_one`). For `0 < p < 1`, `σ > 0`, both counts: every place reaches every
  other through at most four shared cells. At `p = 0` (all across) and `p = 1` (all down), with at
  least two cells, it is not connected.
* **One lit state, lit everywhere** (`cone_lit_unique`, `axis_top_pos`, `axis_lit_unique`). Above
  the switch exactly one non-zero non-negative state, positive at every place; at or below it none.
  Round the axis the switch is exactly `γ·σ·μ = 1` with `μ` the largest value of `latA3`, whose
  pattern is proved positive here (a Perron–Frobenius step done by hand).
* **Even split, flat slice: level at every gain** (`half_lit_level`, `half_lit_arrivals`,
  `half_lit_rat`). The lit state sends the same `c` from every place, `c` the unique positive root
  of `g(σc/2) = c`; what arrives per unit length is `c/2` at every cell; for `γy/(1 + y)` and
  `σ = 1`, `c = γ − 2`.
* **Close to the switch** (`cone_lit_order_one`, `cone_lit_order_two`, `axis_lit_order_one`,
  `axis_lit_order_two`, `cone_lit_rat`). C-055 item 1 holds for the cone in both counts with the
  place pattern `v = Σ_s K x s ψ(s)` built from the positive leading surface pattern.
* **Round the axis, where the lit state's arrivals sit** (`axis_arrivals_concentrate`,
  `axis_offShare_le`, `axis_offShare_ge_far`). Every non-zero lit state puts at most
  `(p(1 − p)·hsum n + μ·ε/(1 + ε)) / gapN` of its arrivals' area-weighted square off the band
  nearest A, `ε = γσμ − 1` (true for every non-negative state; not sharp, see RESULTS.md); far
  above the switch the share is at least `((H − η)/H)²` times the share of the arrivals of a level
  sending, which is positive on every lattice of two or more cells (`level_offA_pos`).
* **Uneven split, flat slice, which way it leans** (`lit_arrivals_mono`, `lit_arrivals_anti`). At
  every gain above the switch, what the lit state sends to the surface per unit length rises
  strictly toward the rim for `p > 1/2` and toward A for `p < 1/2`.
* **Far above the switch** (`far_above`, `cone_far_above`, `axis_far_above`). For the family
  `γ·h` with `h` fixed in C-044's class with ceiling `H`, the lit state at every place lies between
  `γ(H − η)` and `γH` once `γ` is large enough, in both counts.
-/

namespace ObeliskV1.ConeLitState
noncomputable section
open Finset ObeliskV1.SurfaceLoop ObeliskV1.ConeSwitch ObeliskV1.RoundTheAxis

variable {n : ℕ}

/-! ## 1. The round trip is connected -/

theorem castK_down_pos {p : ℝ} (hp0 : 0 < p) (z : Fin n × Fin n) :
    0 < castK p z z.1 := by
  unfold castK; simp only [↓reduceIte]; split_ifs <;> linarith

theorem castK_across_pos {p : ℝ} (hp1 : p < 1) (z : Fin n × Fin n) :
    0 < castK p z z.2 := by
  unfold castK; simp only [↓reduceIte]; split_ifs <;> linarith

/-- A sum of non-negative terms with one positive term is positive. -/
theorem loopM_pos {X S : Type*} [Fintype S] (K : X → S → ℝ) (hK : ∀ x s, 0 ≤ K x s)
    (w : S → ℝ) (hw : ∀ s, 0 < w s) {σ : ℝ} (hσ : 0 < σ) {x y : X} {s : S} (hx : 0 < K x s)
    (hy : 0 < K y s) : 0 < loopM K w (fun _ => σ) x y := by
  show 0 < ∑ t, K x t * w t * σ * K y t
  have h1 : ∀ t ∈ (Finset.univ : Finset S), 0 ≤ K x t * w t * σ * K y t := fun t _ => by
    have := hK x t; have := (hw t).le; have := hK y t; positivity
  have h2 : 0 < K x s * w s * σ * K y s := by have := hw s; positivity
  exact lt_of_lt_of_le h2 (Finset.single_le_sum h1 (Finset.mem_univ s))

/-- Two places that share their down cell or their across cell read each other. -/
theorem link_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : Fin n → ℝ) (hw : ∀ s, 0 < w s)
    (a : ConeSwitch.Place n → ℝ) (ha : ∀ x, 0 < a x) {σ : ℝ} (hσ : 0 < σ) (x y : ConeSwitch.Place n)
    (h : x.1.1 = y.1.1 ∨ x.1.2 = y.1.2) :
    0 < loopM (coneK p) w (fun _ => σ) x y * a y := by
  have hK : ∀ (z : ConeSwitch.Place n) (k : Fin n), 0 ≤ coneK p z k := fun z k => castK_nonneg hp0.le hp1.le z.1 k
  refine mul_pos ?_ (ha y)
  rcases h with h | h
  · refine loopM_pos (coneK p) hK w hw hσ (s := x.1.1) (castK_down_pos hp0 x.1) ?_
    show 0 < castK p y.1 x.1.1
    rw [h]; exact castK_down_pos hp0 y.1
  · refine loopM_pos (coneK p) hK w hw hσ (s := x.1.2) (castK_across_pos hp1 x.1) ?_
    show 0 < castK p y.1 x.1.2
    rw [h]; exact castK_across_pos hp1 y.1

/-- ADDED candidate encoding, adopts nothing. The place `(i, 0)`: down cell `i`, across cell the one
nearest A. -/
def hub (hn : 0 < n) (i : Fin n) : ConeSwitch.Place n := ⟨(i, ⟨0, hn⟩), Fin.mk_le_mk.mpr (Nat.zero_le _)⟩

/-- Any round trip in which places sharing a cell read each other is connected: every place reaches
every other through `(i, 0)`, `(0, 0)`, `(j, 0)`. -/
theorem irreducible_of_links (hn : 0 < n) (T : ConeSwitch.Place n → ConeSwitch.Place n → ℝ)
    (hT : ∀ x y : ConeSwitch.Place n, (x.1.1 = y.1.1 ∨ x.1.2 = y.1.2) → 0 < T x y) : SurfaceLoop.Irreducible T := by
  classical
  intro S hS hSu
  obtain ⟨y, hy⟩ := hS
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra h; push Not at h
    exact hSu (Finset.eq_univ_iff_forall.mpr h)
  set c1 := hub hn x.1.1
  set c2 := hub hn ⟨0, hn⟩
  set c3 := hub hn y.1.1
  by_cases h1 : c1 ∈ S
  · exact ⟨x, hx, c1, h1, hT x c1 (Or.inl rfl)⟩
  by_cases h2 : c2 ∈ S
  · exact ⟨c1, h1, c2, h2, hT c1 c2 (Or.inr rfl)⟩
  by_cases h3 : c3 ∈ S
  · exact ⟨c2, h2, c3, h3, hT c2 c3 (Or.inr rfl)⟩
  · exact ⟨c3, h3, y, hy, hT c3 y (Or.inl rfl)⟩

/-- **Statement 1, flat slice.** For `0 < p < 1` and `σ > 0` the cone's place round trip is
connected. -/
theorem cone_irreducible (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ) :
    SurfaceLoop.Irreducible (placeT (coneK (n := n) p) coneA (1 / n) σ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact irreducible_of_links hn _ fun x y h =>
    link_pos hp0 hp1 (fun _ => 1 / n) (fun _ => by positivity) coneA coneA_pos hσ x y h

/-- **Statement 1, round the axis.** -/
theorem axis_irreducible (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ) :
    SurfaceLoop.Irreducible (axisT n p σ) :=
  irreducible_of_links hn _ fun x y h =>
    link_pos hp0 hp1 (wA n) (fun k => one_div_pos.mpr (area_pos k)) volP volP_pos hσ x y h

/-- Every place reads itself: every row of the round trip is lit. -/
theorem self_link_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : Fin n → ℝ) (hw : ∀ s, 0 < w s)
    (a : ConeSwitch.Place n → ℝ) (ha : ∀ x, 0 < a x) {σ : ℝ} (hσ : 0 < σ) (x : ConeSwitch.Place n) :
    0 < loopM (coneK p) w (fun _ => σ) x x * a x :=
  link_pos hp0 hp1 w hw a ha hσ x x (Or.inl rfl)

/-- With all cast one way, the round trip links only places with the same cell on that arm. -/
theorem end_zero (w : Fin n → ℝ) (a : ConeSwitch.Place n → ℝ) (σ : ℝ) (x y : ConeSwitch.Place n)
    (h : ∀ s, coneK 1 x s = 0 ∨ coneK 1 y s = 0) :
    loopM (coneK 1) w (fun _ => σ) x y * a y = 0 := by
  show (∑ t, coneK 1 x t * w t * σ * coneK 1 y t) * a y = 0
  rw [Finset.sum_eq_zero, zero_mul]
  intro t _
  rcases h t with h | h <;> rw [h] <;> ring

theorem end_zero' (w : Fin n → ℝ) (a : ConeSwitch.Place n → ℝ) (σ : ℝ) (x y : ConeSwitch.Place n)
    (h : ∀ s, coneK 0 x s = 0 ∨ coneK 0 y s = 0) :
    loopM (coneK 0) w (fun _ => σ) x y * a y = 0 := by
  show (∑ t, coneK 0 x t * w t * σ * coneK 0 y t) * a y = 0
  rw [Finset.sum_eq_zero, zero_mul]
  intro t _
  rcases h t with h | h <;> rw [h] <;> ring

/-- **Correction at `p = 1`** (all going down): with at least two cells the round trip is not
connected, for every patch weight and place weight. The places with down cell nearest A read only
each other. -/
theorem not_irreducible_one (hn : 2 ≤ n) (w : Fin n → ℝ) (a : ConeSwitch.Place n → ℝ) (σ : ℝ) :
    ¬ SurfaceLoop.Irreducible (fun x y : ConeSwitch.Place n => loopM (coneK 1) w (fun _ => σ) x y * a y) := by
  classical
  intro hirr
  have h0 : 0 < n := by omega
  set c0 : Fin n := ⟨0, h0⟩
  set c1 : Fin n := ⟨1, by omega⟩
  set S := Finset.univ.filter (fun y : ConeSwitch.Place n => y.1.1 = c0)
  have hne : S.Nonempty := ⟨hub h0 c0, by simp [S, hub, c0]⟩
  have hnu : S ≠ Finset.univ := by
    intro h
    have : hub h0 c1 ∈ S := h ▸ Finset.mem_univ _
    simp [S, hub, c0, c1] at this
  obtain ⟨x, hx, y, hy, hT⟩ := hirr S hne hnu
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have : loopM (coneK 1) w (fun _ => σ) x y * a y = 0 := by
    refine end_zero w a σ x y fun s => ?_
    by_cases hs : x.1.1 = s
    · right
      have hne : y.1.1 ≠ s := fun h => hx (hs.trans (h.symm.trans hy))
      unfold coneK castK; simp [hne]
    · left; unfold coneK castK; simp [hs]
  exact absurd hT (by simp only []; rw [this]; exact lt_irrefl 0)

/-- **Correction at `p = 0`** (all going across): with at least two cells the round trip is not
connected. The places with across cell nearest A read only each other. -/
theorem not_irreducible_zero (hn : 2 ≤ n) (w : Fin n → ℝ) (a : ConeSwitch.Place n → ℝ) (σ : ℝ) :
    ¬ SurfaceLoop.Irreducible (fun x y : ConeSwitch.Place n => loopM (coneK 0) w (fun _ => σ) x y * a y) := by
  classical
  intro hirr
  have h0 : 0 < n := by omega
  set c0 : Fin n := ⟨0, h0⟩
  set c1 : Fin n := ⟨1, by omega⟩
  set S := Finset.univ.filter (fun y : ConeSwitch.Place n => y.1.2 = c0)
  have hne : S.Nonempty := ⟨hub h0 c0, by simp [S, hub, c0]⟩
  have hnu : S ≠ Finset.univ := by
    intro h
    have : (⟨(c1, c1), le_rfl⟩ : ConeSwitch.Place n) ∈ S := h ▸ Finset.mem_univ _
    simp [S, c0, c1] at this
  obtain ⟨x, hx, y, hy, hT⟩ := hirr S hne hnu
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have : loopM (coneK 0) w (fun _ => σ) x y * a y = 0 := by
    refine end_zero' w a σ x y fun s => ?_
    by_cases hs : x.1.2 = s
    · right
      have hne : y.1.2 ≠ s := fun h => hx (hs.trans (h.symm.trans hy))
      unfold coneK castK; simp [hne]
    · left; unfold coneK castK; simp [hs]
  exact absurd hT (by simp only []; rw [this]; exact lt_irrefl 0)

theorem cone_not_irreducible_one (hn : 2 ≤ n) (σ : ℝ) :
    ¬ SurfaceLoop.Irreducible (placeT (coneK (n := n) 1) coneA (1 / n) σ) :=
  not_irreducible_one hn (fun _ => 1 / n) coneA σ

theorem cone_not_irreducible_zero (hn : 2 ≤ n) (σ : ℝ) :
    ¬ SurfaceLoop.Irreducible (placeT (coneK (n := n) 0) coneA (1 / n) σ) :=
  not_irreducible_zero hn (fun _ => 1 / n) coneA σ

theorem axis_not_irreducible_one (hn : 2 ≤ n) (σ : ℝ) : ¬ SurfaceLoop.Irreducible (axisT n 1 σ) :=
  not_irreducible_one hn (wA n) volP σ

theorem axis_not_irreducible_zero (hn : 2 ≤ n) (σ : ℝ) : ¬ SurfaceLoop.Irreducible (axisT n 0 σ) :=
  not_irreducible_zero hn (wA n) volP σ

/-! ## 2. One lit state, lit everywhere -/

section unique
variable {X : Type*} [Fintype X] {g : ℝ → ℝ} {γ : ℝ}

/-- In a connected round trip with every row lit, whenever the existence of a non-zero non-negative
state is equivalent to some condition `P`, so is the existence of exactly one; and every such state
is positive at every place. -/
theorem lit_unique_of (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hg : Response g γ)
    (hirr : SurfaceLoop.Irreducible T) (hrow : ∀ x, ∃ y, 0 < T x y) (P : Prop)
    (hiff : (∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap T 0 g e = e) ↔ P) :
    ((∃! e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap T 0 g e = e) ↔ P) ∧
      ∀ e : X → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 → loopMap T 0 g e = e → ∀ x, 0 < e x := by
  have hrow' : ∀ x, (∃ y, 0 < T x y) ∨ 0 < (0 : X → ℝ) x := fun x => Or.inl (hrow x)
  refine ⟨⟨fun ⟨e, he, _⟩ => hiff.mp ⟨e, he⟩, fun hP => ?_⟩, fun e he hne hfix =>
    fixed_pos T hT 0 (fun _ => le_rfl) hg hirr e he hne hfix⟩
  obtain ⟨e, he⟩ := hiff.mpr hP
  exact ⟨e, he, fun e' he' => state_unique T hT 0 (fun _ => le_rfl) hg hirr hrow' e' e he'.1 he.1
    he'.2.1 he.2.1 he'.2.2 he.2.2⟩

end unique

/-- **Statement 2, flat slice.** For `0 < p < 1`, `σ > 0` and a response in C-044's class with
slope `γ` at zero: with `μ` the largest value of the lattice round trip (C-057), there is exactly
one non-zero non-negative state when `γσμ > 1` and none when `γσμ ≤ 1`; every such state is
positive at every place. -/
theorem cone_lit_unique (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ, (∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ μ) ∧
      HasEigen (latA n p) μ (fun k => 1 / (μ - mLine p (mid n k))) ∧
      ((∃! e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
          loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e) ↔ 1 < γ * (σ * μ)) ∧
      ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
        loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e → ∀ x, 0 < e x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ, htop, -, heig, hiff⟩ := cone_switch_iff hn hp0 hp1 hσ.le hg
  have hT : ∀ x y, 0 ≤ placeT (coneK (n := n) p) coneA (1 / n) σ x y := fun x y =>
    mul_nonneg (loopM_nonneg _ (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) _ _
      (fun _ => by positivity) (fun _ => hσ.le) x y) (coneA_pos y).le
  obtain ⟨h1, h2⟩ := lit_unique_of _ hT hg (cone_irreducible hn hp0 hp1 hσ)
    (fun x => ⟨x, self_link_pos hp0 hp1 (fun _ => 1 / n) (fun _ => by positivity) coneA
      coneA_pos hσ x⟩) _ hiff
  exact ⟨μ, htop, heig, h1, h2⟩

/-- **Statement 2, flat slice, even split.** Exactly one lit state when `γσ > 2`, none when
`γσ ≤ 2`, positive at every place. -/
theorem cone_lit_unique_half (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℝ} {γ : ℝ}
    (hg : Response g γ) :
    ((∃! e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (placeT (coneK (n := n) (1/2)) coneA (1 / n) σ) 0 g e = e) ↔ 2 < γ * σ) ∧
      ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
        loopMap (placeT (coneK (n := n) (1/2)) coneA (1 / n) σ) 0 g e = e → ∀ x, 0 < e x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp0 : (0:ℝ) < 1/2 := by norm_num
  have hp1 : (1/2:ℝ) < 1 := by norm_num
  have hT : ∀ x y, 0 ≤ placeT (coneK (n := n) (1/2)) coneA (1 / n) σ x y := fun x y =>
    mul_nonneg (loopM_nonneg _ (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) _ _
      (fun _ => by positivity) (fun _ => hσ.le) x y) (coneA_pos y).le
  exact lit_unique_of _ hT hg (cone_irreducible hn hp0 hp1 hσ)
    (fun x => ⟨x, self_link_pos hp0 hp1 (fun _ => 1 / n) (fun _ => by positivity) coneA
      coneA_pos hσ x⟩) _ (cone_switch_half hn hσ.le hg)

/-! ### Round the axis: the leading pattern is positive (Perron–Frobenius by hand) -/

section pf
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a symmetric form with every entry positive and positive weights, if `ψ ≠ 0` attains an
area bound `μ` as a characteristic vector, then `μ > 0`, `|ψ|` is positive at every cell and `|ψ|`
is a characteristic vector for the same `μ`. -/
theorem pf_pos {G : S → S → ℝ} (hG : ∀ k l, 0 < G k l) (hsym : ∀ k l, G k l = G l k)
    {s : S → ℝ} (hs : ∀ k, 0 < s k) {μ : ℝ} (hB : IsAreaBound G s μ) {ψ : S → ℝ} (hψ : ψ ≠ 0)
    (heig : ∀ k, ∑ l, G k l * ψ l = μ * s k * ψ k) :
    0 < μ ∧ (∀ k, 0 < |ψ k|) ∧ ∀ k, ∑ l, G k l * |ψ l| = μ * s k * |ψ k| := by
  obtain ⟨k1, hk1⟩ : ∃ k1, ψ k1 ≠ 0 := by
    by_contra h; push Not at h; exact hψ (funext h)
  have hμ : 0 < μ := by
    have h := bound_ge_cell hB k1 (hs k1)
    have := div_pos (hG k1 k1) (hs k1)
    linarith
  set u : S → ℝ := fun k => |ψ k| with hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => abs_nonneg _
  have hsub : ∀ k, μ * s k * u k ≤ ∑ l, G k l * u l := by
    intro k
    have e1 : μ * s k * u k = |∑ l, G k l * ψ l| := by
      rw [heig k, abs_mul, abs_of_pos (mul_pos hμ (hs k))]
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun l _ => by rw [abs_mul, abs_of_pos (hG k l)]
  set d : S → ℝ := fun k => ∑ l, G k l * u l - μ * s k * u k with hd
  have hd0 : ∀ k, 0 ≤ d k := fun k => by simp only [hd]; linarith [hsub k]
  have hq : quad G u = μ * ∑ k, s k * u k ^ 2 + ∑ k, u k * d k := by
    unfold quad
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ l, u k * G k l * u l = u k * ∑ l, G k l * u l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]; simp only [hd]; ring
  have hud : ∑ k, u k * d k = 0 := by
    have h1 := hB u
    have h2 : 0 ≤ ∑ k, u k * d k := Finset.sum_nonneg fun k _ => mul_nonneg (hu0 k) (hd0 k)
    linarith
  have hud' : ∀ k, u k * d k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hu0 k) (hd0 k))).mp hud k
      (Finset.mem_univ k)
  have hpos : ∀ k, 0 < u k := by
    intro k0
    by_contra hc
    have hk0 : u k0 = 0 := le_antisymm (not_lt.mp hc) (hu0 k0)
    set A := ∑ l, G k0 l * u l with hA
    have hApos : 0 < A := by
      have h1 : G k0 k1 * u k1 ≤ A :=
        Finset.single_le_sum (f := fun l => G k0 l * u l)
          (fun l _ => mul_nonneg (hG k0 l).le (hu0 l)) (Finset.mem_univ k1)
      have h2 : 0 < G k0 k1 * u k1 := mul_pos (hG k0 k1) (abs_pos.mpr hk1)
      linarith
    set r : S → ℝ := fun k => if k = k0 then 1 else 0 with hr
    set t : ℝ := A / (μ * s k0) with ht
    have ht0 : 0 < t := div_pos hApos (mul_pos hμ (hs k0))
    have htA : t * (μ * s k0) = A := by
      have := (hs k0).ne'; have := hμ.ne'; rw [ht]; field_simp
    have hB' := hB (fun k => u k + t * r k)
    rw [quad_add_smul hsym u r t, wnorm_add_smul s u r t] at hB'
    have e1 : ∑ k, r k * ∑ l, G k l * u l = A := by simp [hr, hA]
    have e2 : quad G r = G k0 k0 := quad_single G k0
    have e3 : ∑ k, r k * (s k * u k) = 0 := by simp [hr, hk0]
    have e4 : ∑ k, s k * r k ^ 2 = s k0 := by simp [hr]
    rw [e1, e2, e3, e4, hq, hud] at hB'
    have hG0 := hG k0 k0
    nlinarith [mul_pos ht0 hApos, mul_pos (mul_pos ht0 ht0) hG0]
  refine ⟨hμ, hpos, fun k => ?_⟩
  have h1 := hud' k
  have h2 : d k = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (hpos k).ne'
    · exact h
  simp only [hd] at h2
  linarith

end pf

theorem gram3_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k l : Fin n) : 0 < gram3 n p k l := by
  rw [gram3_eq]
  have hn := n_pos_of k
  have h1 : 0 ≤ (if k = l then diagE n p k else 0) := by
    split_ifs
    · exact diagE_nonneg k
    · exact le_rfl
  have h2 : 0 < p * (1 - p) * hq (max k l) := by
    have := hq_pos (max k l); have : 0 < 1 - p := by linarith
    positivity
  positivity

/-- **The leading pattern round the axis is positive.** For `0 < p < 1` the lattice round trip
round the axis has a largest value `μ > 0` with a pattern `ψ` positive at every cell; every
value lies at or below `μ`, and `μ` is an area bound. -/
theorem axis_top_pos (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ ψ, HasEigen (latA3 n p) μ ψ ∧ (∀ μ' ψ', HasEigen (latA3 n p) μ' ψ' → μ' ≤ μ) ∧
      IsAreaBound (gram3 n p) (area n) μ ∧ 0 < μ ∧ (∀ k, 0 < ψ k) ∧
      (∀ k, ∑ l, gram3 n p k l * ψ l = μ * area n k * ψ k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, ψ, hψ, heig, hB⟩ := exists_top (gram3_symm (n := n) p) (area_pos (n := n))
  obtain ⟨hμ, hpos, heig'⟩ := pf_pos (gram3_pos hp0 hp1) (gram3_symm p) area_pos hB hψ heig
  have hE : HasEigen (latA3 n p) μ (fun k => |ψ k|) := by
    refine ⟨fun h => ?_, fun k => ?_⟩
    · have := hpos ⟨0, hn⟩; rw [congrFun h ⟨0, hn⟩] at this; simp at this
    · have ha := (area_pos k).ne'
      unfold latA3
      have : ∑ l, gram3 n p k l / area n k * |ψ l| = (∑ l, gram3 n p k l * |ψ l|) / area n k := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, heig' k]; field_simp
  exact ⟨μ, fun k => |ψ k|, hE, fun μ' ψ' h => latA3_eigen_le hB h, hB, hμ, hpos, heig'⟩

/-! ### The switch with a patch weight that varies (C-057's `weighted_switch_iff`, generalised) -/

section wswitch
variable {X S : Type*} [Fintype X] [Fintype S]

theorem T_apply (K : X → S → ℝ) (w : S → ℝ) (σ : ℝ) (a v : X → ℝ) (x : X) :
    ∑ y, loopM K w (fun _ => σ) x y * a y * v y =
      ∑ s, K x s * σ * (w s * ∑ y, a y * K y s * v y) := by
  simp only [loopM, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring

theorem T_left (K : X → S → ℝ) (w : S → ℝ) (σ : ℝ) (a v : X → ℝ) (y : X) :
    ∑ x, a x * v x * (loopM K w (fun _ => σ) x y * a y) =
      a y * ∑ s, K y s * σ * (w s * ∑ x, a x * K x s * v x) := by
  simp only [loopM, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => by ring

theorem push_eig_w (K : X → S → ℝ) (a : X → ℝ) (w : S → ℝ) (μ : ℝ) (ψ : S → ℝ)
    (heig : ∀ k, w k * ∑ l, (∑ x, a x * K x k * K x l) * ψ l = μ * ψ k) (s : S) :
    w s * ∑ x, a x * K x s * (∑ l, K x l * ψ l) = μ * ψ s := by
  rw [← heig s]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by ring

/-- The place pattern built from a surface characteristic vector is a characteristic vector of
the place round trip, with value `σ μ`. -/
theorem place_eig (K : X → S → ℝ) (a : X → ℝ) (w : S → ℝ) (σ μ : ℝ) (ψ : S → ℝ)
    (heig : ∀ k, w k * ∑ l, (∑ x, a x * K x k * K x l) * ψ l = μ * ψ k) (x : X) :
    ∑ y, loopM K w (fun _ => σ) x y * a y * (∑ s, K y s * ψ s) =
      σ * μ * ∑ s, K x s * ψ s := by
  rw [T_apply]
  simp_rw [push_eig_w K a w μ ψ heig, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem weighted_switch_iff_w [Nonempty X] {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (K : X → S → ℝ) (hK : ∀ x s, 0 ≤ K x s) (a : X → ℝ) (ha : ∀ x, 0 < a x)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) {σ : ℝ} (hσ : 0 ≤ σ) (ψ : S → ℝ)
    (hKψ : ∀ x, 0 < ∑ s, K x s * ψ s) (μ : ℝ)
    (heig : ∀ k, w k * ∑ l, (∑ x, a x * K x k * K x l) * ψ l = μ * ψ k) :
    (∃ e : X → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
        loopMap (fun x y => loopM K w (fun _ => σ) x y * a y) 0 g e = e) ↔ 1 < γ * (σ * μ) := by
  set v : X → ℝ := fun x => ∑ s, K x s * ψ s with hv
  have hp := push_eig_w K a w μ ψ heig
  have hT : ∀ x y, 0 ≤ loopM K w (fun _ => σ) x y * a y := fun x y =>
    mul_nonneg (loopM_nonneg K hK _ _ hw (fun _ => hσ) x y) (ha y).le
  have hright : ∀ x, σ * μ * v x ≤ ∑ y, loopM K w (fun _ => σ) x y * a y * v y := fun x =>
    (place_eig K a w σ μ ψ heig x).ge
  have hleft : ∀ y, ∑ x, a x * v x * (loopM K w (fun _ => σ) x y * a y) ≤ σ * μ * (a y * v y) := by
    intro y
    apply le_of_eq
    rw [T_left]
    simp only [hv] at hp ⊢
    simp_rw [hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hv0 : v ≠ 0 := by
    intro h; obtain ⟨x⟩ := ‹Nonempty X›
    have := hKψ x; rw [show (∑ s, K x s * ψ s) = v x from rfl, h] at this; simp at this
  exact switch_on_iff _ hT hg (fun x => a x * v x) (fun x => mul_pos (ha x) (hKψ x)) v
    (fun x => (hKψ x).le) hv0 (σ * μ) hleft hright

end wswitch

theorem axis_heig {p μ : ℝ} {ψ : Fin n → ℝ}
    (heig : ∀ k, ∑ l, gram3 n p k l * ψ l = μ * area n k * ψ k) (k : Fin n) :
    wA n k * ∑ l, (∑ x : ConeSwitch.Place n, volP x * coneK p x k * coneK p x l) * ψ l =
      μ * ψ k := by
  simp_rw [place_gram p k]
  rw [heig k]
  have := (area_pos k).ne'
  unfold wA; field_simp

theorem coneK_pos_of {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ψ : Fin n → ℝ} (hψ : ∀ k, 0 < ψ k)
    (x : ConeSwitch.Place n) : 0 < ∑ s, coneK p x s * ψ s := by
  unfold coneK; rw [castK_apply]
  have h1 := hψ x.1.1; have h2 := hψ x.1.2
  rcases hp0.lt_or_eq with h | h
  · have := mul_pos h h1; have := mul_nonneg (sub_nonneg.mpr hp1) h2.le; linarith
  · subst h; linarith

/-- **Statement 2, round the axis, exact.** For `0 < p < 1`, `σ > 0`, a response in C-044's class
with slope `γ`: with `μ` the largest value of `latA3` (its pattern `ψ` positive), there is exactly
one non-zero non-negative state when `γσμ > 1` and none when `γσμ ≤ 1`; every such state is
positive at every place. -/
theorem axis_lit_unique (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ ψ, HasEigen (latA3 n p) μ ψ ∧ (∀ μ' ψ', HasEigen (latA3 n p) μ' ψ' → μ' ≤ μ) ∧
      (∀ k, 0 < ψ k) ∧
      ((∃! e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧
          loopMap (axisT n p σ) 0 g e = e) ↔ 1 < γ * (σ * μ)) ∧
      ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
        loopMap (axisT n p σ) 0 g e = e → ∀ x, 0 < e x := by
  obtain ⟨μ, ψ, hE, htop, -, -, hpos, heig⟩ := axis_top_pos hn hp0 hp1
  have : Nonempty (ConeSwitch.Place n) := ⟨hub hn ⟨0, hn⟩⟩
  have hiff := weighted_switch_iff_w hg (coneK p) (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k)
    volP volP_pos (wA n) (fun k => (one_div_pos.mpr (area_pos k)).le) hσ.le ψ
    (coneK_pos_of hp0.le hp1.le hpos) μ (axis_heig heig)
  obtain ⟨h1, h2⟩ := lit_unique_of _ (axisT_nonneg hp0.le hp1.le hσ.le) hg
    (axis_irreducible hn hp0 hp1 hσ)
    (fun x => ⟨x, self_link_pos hp0 hp1 (wA n) (fun k => one_div_pos.mpr (area_pos k)) volP
      volP_pos hσ x⟩) _ hiff
  exact ⟨μ, ψ, hE, htop, hpos, h1, h2⟩

/-! ## 3. Even split, flat slice: the lit state is level at every gain -/

/-- ADDED candidate encoding, adopts nothing. What a place pattern `e` sends to surface cell `k`
in the flat slice, per unit length of surface: `(1/n) Σ_x a(x)·K(x, k)·e(x)` (place area in units
of `1/n²`, as in `ConeSwitch.latA`). -/
def arr (n : ℕ) (p : ℝ) (e : ConeSwitch.Place n → ℝ) (k : Fin n) : ℝ :=
  (1 / n) * ∑ x : ConeSwitch.Place n, coneA x * coneK p x k * e x

theorem coneK_sum (p : ℝ) (x : ConeSwitch.Place n) : ∑ s, coneK p x s * 1 = 1 := by
  unfold coneK; rw [castK_apply]; ring

theorem cone_heig {p μ : ℝ} {ψ : Fin n → ℝ} (h : HasEigen (latA n p) μ ψ)
    (k : Fin n) :
    (fun _ => (1:ℝ) / n) k * ∑ l, (∑ x : ConeSwitch.Place n, coneA x * coneK p x k * coneK p x l) *
      ψ l = μ * ψ k := by
  rw [← h.2 k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cone_gram]; unfold latA; ring

/-- The flat-slice round trip at an even split sends a level pattern back level, `σ/2`-fold. -/
theorem half_row (hn : 0 < n) (σ c : ℝ) (x : ConeSwitch.Place n) :
    ∑ y, placeT (coneK (n := n) (1/2)) coneA (1 / n) σ x y * c = σ / 2 * c := by
  have h := place_eig (coneK (n := n) (1/2)) coneA (fun _ => (1:ℝ) / n) σ (1/2) (fun _ => 1)
    (cone_heig (half_const hn)) x
  simp only [coneK_sum] at h
  have e : ∑ y, placeT (coneK (n := n) (1/2)) coneA (1 / n) σ x y * c =
      c * ∑ y, loopM (coneK (1/2)) (fun _ => (1:ℝ) / n) (fun _ => σ) x y * coneA y * 1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by unfold placeT; ring
  rw [e, h]; ring

/-- **Statement 3, flat slice, even split.** For a response in C-044's class and `γσ > 2`, there
is exactly one positive `c` with `g(σc/2) = c`, and the lit state sends exactly `c` from every
place, on and off the diagonal. -/
theorem half_lit_level (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℝ} {γ : ℝ}
    (hg : Response g γ) (h2 : 2 < γ * σ) :
    ∃ c, 0 < c ∧ g (σ * c / 2) = c ∧ (∀ c', 0 < c' → g (σ * c' / 2) = c' → c' = c) ∧
      ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
        loopMap (placeT (coneK (n := n) (1/2)) coneA (1 / n) σ) 0 g e = e → ∀ x, e x = c := by
  -- a one-place state
  obtain ⟨e1, hfix1, s1, hs1, hse1⟩ := switch_on (X := Unit) (fun _ _ => σ / 2)
    (fun _ _ => by positivity) 0 (fun _ => le_rfl) hg (fun _ => 1) (fun _ => zero_le_one) (σ / 2)
    (fun _ => by simp) (by linarith)
  set c := e1 () with hc
  have hc0 : 0 < c := by have := hse1 (); simp at this; linarith
  have hgc : ∀ c', g (σ * c' / 2) = c' ↔ loopMap (placeT (coneK (n := n) (1/2)) coneA (1 / n) σ) 0 g
      (fun _ => c') = fun _ => c' := by
    intro c'
    constructor
    · intro h; funext x
      show g (∑ y, placeT (coneK (n := n) (1/2)) coneA (1 / n) σ x y * c' + 0) = c'
      rw [half_row hn, add_zero, show σ / 2 * c' = σ * c' / 2 by ring]; exact h
    · intro h
      have := congrFun h (hub hn ⟨0, hn⟩)
      change g (∑ y, placeT (coneK (n := n) (1/2)) coneA (1 / n) σ _ y * c' + 0) = c' at this
      rw [half_row hn, add_zero] at this
      rw [show σ * c' / 2 = σ / 2 * c' by ring]; exact this
  have hcfix : g (σ * c / 2) = c := by
    have := congrFun hfix1 ()
    change g (∑ _y : Unit, σ / 2 * e1 () + 0) = e1 () at this
    simp at this
    rw [← hc] at this; rw [show σ * c / 2 = σ / 2 * c by ring]; exact this
  obtain ⟨huniq, -⟩ := cone_lit_unique_half hn hσ hg
  obtain ⟨E, hE, hEu⟩ := huniq.mpr h2
  have hne : ∀ c' : ℝ, 0 < c' → (fun _ : ConeSwitch.Place n => c') ≠ 0 := fun c' hc' h => by
    have := congrFun h (hub hn ⟨0, hn⟩); simp at this; linarith
  have hEc : (fun _ => c) = E :=
    hEu _ ⟨fun _ => hc0.le, hne c hc0, (hgc c).mp hcfix⟩
  refine ⟨c, hc0, hcfix, fun c' hc' hfix' => ?_, fun e he hne' hfix x => ?_⟩
  · have := hEu _ ⟨fun _ => hc'.le, hne c' hc', (hgc c').mp hfix'⟩
    rw [← hEc] at this
    exact congrFun this (hub hn ⟨0, hn⟩)
  · have := hEu e ⟨he, hne', hfix⟩
    rw [this, ← hEc]

theorem arr_const (hn : 0 < n) (p c : ℝ) (k : Fin n) :
    arr n p (fun _ => c) k = c * ObeliskV1.ArrivalProfile.sharpDensity p (mid n k) := by
  rw [← lattice_arrival hn p k]
  unfold arr
  have : ∑ x : ConeSwitch.Place n, coneA x * coneK p x k * c =
      c * ∑ z, tri z * castK p z k := by
    rw [Finset.mul_sum]
    rw [show (∑ x : ConeSwitch.Place n, coneA x * coneK p x k * c) =
      ∑ x : ConeSwitch.Place n, (fun z => c * (tri z * castK p z k)) x.1 from
      Finset.sum_congr rfl fun x _ => by unfold coneA coneK; ring]
    refine sum_place (fun z => c * (tri z * castK p z k)) fun z h => ?_
    unfold tri
    simp [show ¬ z.2 < z.1 from fun h' => h h'.le, show ¬ z.2 = z.1 from fun h' => h h'.le]
  rw [this]; ring

/-- **Statement 3, what arrives.** At an even split the lit state's arrivals per unit length are
`c/2` at every surface cell. -/
theorem half_lit_arrivals (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℝ} {γ : ℝ}
    (hg : Response g γ) (h2 : 2 < γ * σ) :
    ∃ c, 0 < c ∧ g (σ * c / 2) = c ∧
      ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
        loopMap (placeT (coneK (n := n) (1/2)) coneA (1 / n) σ) 0 g e = e →
          ∀ k, arr n (1/2) e k = c / 2 := by
  obtain ⟨c, hc0, hgc, -, hlev⟩ := half_lit_level hn hσ hg h2
  refine ⟨c, hc0, hgc, fun e he hne hfix k => ?_⟩
  have : e = fun _ => c := funext (hlev e he hne hfix)
  rw [this, arr_const hn, show ((1:ℝ)/2) = 1/2 from rfl, ObeliskV1.ArrivalProfile.sharpDensity_even]
  ring

/-- **Statement 3 for `γy/(1 + y)` and `σ = 1`**: the lit state is `γ − 2` at every place. -/
theorem half_lit_rat (hn : 0 < n) {γ : ℝ} (h2 : 2 < γ) (e : ConeSwitch.Place n → ℝ)
    (he : ∀ x, 0 ≤ e x) (hne : e ≠ 0)
    (hfix : loopMap (placeT (coneK (n := n) (1/2)) coneA (1 / n) 1) 0
      (ObeliskV1.TheoristCheck.T1.ratResp γ) e = e) : ∀ x, e x = γ - 2 := by
  have hγ : 0 < γ := by linarith
  obtain ⟨c, -, -, huniq, hlev⟩ := half_lit_level hn one_pos
    (ObeliskV1.TheoristCheck.T1.response_rat hγ) (by linarith)
  have hroot : ObeliskV1.TheoristCheck.T1.ratResp γ (1 * (γ - 2) / 2) = γ - 2 := by
    rw [ObeliskV1.TheoristCheck.T1.ratResp_of_nonneg (by linarith),
      show (1:ℝ) + 1 * (γ - 2) / 2 = γ / 2 by ring, div_eq_iff (by positivity)]
    ring
  have := huniq (γ - 2) (by linarith) hroot
  intro x; rw [hlev e he hne hfix x, this]

/-! ## 4. Close to the switch: held by the leading pattern (C-055 item 1 for the cone) -/

/-- The flat-slice place pattern `v(x) = p ψ(down) + (1 − p) ψ(across)` built from the leading
surface pattern `ψ_k = 1/(μ − m(ρ_k))` lies between `1/μ` and `n/(p(1 − p))`. -/
theorem cone_v_bounds (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {μ : ℝ}
    (hlo : ∀ k, mLine p (mid n k) + p * (1 - p) / n ≤ μ) (x : ConeSwitch.Place n) :
    1 / μ ≤ ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s))) ∧
      ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s))) ≤ n / (p * (1 - p)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                      positivity
  have hm : ∀ k, 0 ≤ mLine p (mid n k) := fun k =>
    mLine_nonneg (mid_mem hn k).1.le (mid_mem hn k).2.le
  have hψlo : ∀ k, 1 / μ ≤ 1 / (μ - mLine p (mid n k)) := fun k =>
    one_div_le_one_div_of_le (by linarith [hlo k]) (by linarith [hm k])
  have hψhi : ∀ k, 1 / (μ - mLine p (mid n k)) ≤ n / (p * (1 - p)) := fun k => by
    have : p * (1 - p) / n ≤ μ - mLine p (mid n k) := by linarith [hlo k]
    calc 1 / (μ - mLine p (mid n k)) ≤ 1 / (p * (1 - p) / n) := one_div_le_one_div_of_le hc this
      _ = n / (p * (1 - p)) := by field_simp
  unfold coneK; rw [castK_apply]
  have a1 := hψlo x.1.1; have a2 := hψlo x.1.2; have b1 := hψhi x.1.1; have b2 := hψhi x.1.2
  have h1p : 0 < 1 - p := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a1 hp0.le, mul_le_mul_of_nonneg_left a2 h1p.le]
  · nlinarith [mul_le_mul_of_nonneg_left b1 hp0.le, mul_le_mul_of_nonneg_left b2 h1p.le]

/-- **Statement 4, flat slice, first order.** With `μ` the largest value and `ψ` its positive
pattern (C-057), the place pattern `v = Σ_s K(·, s) ψ(s)` satisfies `T v = σμ v`, and C-055
item 1 holds verbatim with `λ = σμ`: under first-order bending of the response on `(0, δ)` and
any bounds `vmin ≤ v ≤ vmax` (for instance `1/μ` and `n/(p(1 − p))`, `cone_v_bounds`), every
positive state lies between `s v` and `S v`. -/
theorem cone_lit_order_one (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ, (∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ μ) ∧
      HasEigen (latA n p) μ (fun k => 1 / (μ - mLine p (mid n k))) ∧
      (∀ k, mLine p (mid n k) + p * (1 - p) / n ≤ μ) ∧
      (∀ x, ∑ y, placeT (coneK (n := n) p) coneA (1 / n) σ x y *
          (∑ s, coneK p y s * (1 / (μ - mLine p (mid n s)))) =
        σ * μ * ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s)))) ∧
      ∀ (c₁ c₂ δ : ℝ), 0 < c₁ → c₁ ≤ c₂ →
        (∀ y, 0 < y → y < δ → γ - c₂ * y ≤ g y / y ∧ g y / y ≤ γ - c₁ * y) →
        ∀ (vmin vmax : ℝ), 0 < vmin →
        (∀ x, vmin ≤ ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s)))) →
        (∀ x, ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s))) ≤ vmax) →
        ∀ (s S : ℝ), 0 < s → c₂ * (σ * μ) ^ 2 * vmax * s ≤ γ * (σ * μ) - 1 →
        γ * (σ * μ) - 1 ≤ c₁ * (σ * μ) ^ 2 * vmin * S → σ * μ * S * vmax < δ →
        (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 < e x) ∧
          loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e) ∧
        ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 < e x) →
          loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e →
          ∀ x, s * (∑ t, coneK p x t * (1 / (μ - mLine p (mid n t)))) ≤ e x ∧
            e x ≤ S * (∑ t, coneK p x t * (1 / (μ - mLine p (mid n t)))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ, hlo, -, -, heig, hψ, -, htop⟩ := lattice_top hn hp0 hp1
  have hμ : 0 < μ := by
    have := hlo ⟨0, hn⟩
    have := mLine_nonneg (p := p) (mid_mem hn ⟨0, hn⟩).1.le (mid_mem hn ⟨0, hn⟩).2.le
    have : 0 < p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                     positivity
    linarith
  have hT : ∀ x y, 0 ≤ placeT (coneK (n := n) p) coneA (1 / n) σ x y := fun x y =>
    mul_nonneg (loopM_nonneg _ (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) _ _
      (fun _ => by positivity) (fun _ => hσ.le) x y) (coneA_pos y).le
  have hpe := place_eig (coneK (n := n) p) coneA (fun _ => (1:ℝ) / n) σ μ _ (cone_heig heig)
  refine ⟨μ, htop, heig, hlo, hpe, fun c₁ c₂ δ hc1 hc12 hbend vmin vmax hv0 hvmin hvmax s S hs
    hslo hShi hSδ => ?_⟩
  exact ObeliskV1.TheoristCheck.T1.lit_order_one _ hT hg _ (coneK_pos_of hp0.le hp1.le hψ) (σ * μ)
    hpe (by positivity) c₁ c₂ δ hc1 hc12 hbend vmin vmax hv0 hvmin hvmax s S hs hslo hShi
    (by linarith)

/-- **Statement 4, flat slice, second order** (a response straight to second order, bending at
third): C-055 item 1's square-root law for the cone. -/
theorem cone_lit_order_two (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ, (∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ μ) ∧
      HasEigen (latA n p) μ (fun k => 1 / (μ - mLine p (mid n k))) ∧
      ∀ (c₁ c₂ δ : ℝ), 0 < c₁ →
        (∀ y, 0 < y → y < δ → γ - c₂ * y ^ 2 ≤ g y / y ∧ g y / y ≤ γ - c₁ * y ^ 2) →
        ∀ (vmin vmax : ℝ), 0 < vmin →
        (∀ x, vmin ≤ ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s)))) →
        (∀ x, ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s))) ≤ vmax) →
        ∀ (s S : ℝ), 0 < s → s ≤ S → c₂ * (σ * μ) ^ 3 * vmax ^ 2 * s ^ 2 ≤ γ * (σ * μ) - 1 →
        γ * (σ * μ) - 1 ≤ c₁ * (σ * μ) ^ 3 * vmin ^ 2 * S ^ 2 → σ * μ * S * vmax < δ →
        ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 < e x) →
          loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e →
          ∀ x, s * (∑ t, coneK p x t * (1 / (μ - mLine p (mid n t)))) ≤ e x ∧
            e x ≤ S * (∑ t, coneK p x t * (1 / (μ - mLine p (mid n t)))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ, hlo, -, -, heig, hψ, -, htop⟩ := lattice_top hn hp0 hp1
  have hμ : 0 < μ := by
    have := hlo ⟨0, hn⟩
    have := mLine_nonneg (p := p) (mid_mem hn ⟨0, hn⟩).1.le (mid_mem hn ⟨0, hn⟩).2.le
    have : 0 < p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                     positivity
    linarith
  have hT : ∀ x y, 0 ≤ placeT (coneK (n := n) p) coneA (1 / n) σ x y := fun x y =>
    mul_nonneg (loopM_nonneg _ (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) _ _
      (fun _ => by positivity) (fun _ => hσ.le) x y) (coneA_pos y).le
  have hpe := place_eig (coneK (n := n) p) coneA (fun _ => (1:ℝ) / n) σ μ _ (cone_heig heig)
  refine ⟨μ, htop, heig, fun c₁ c₂ δ hc1 hbend vmin vmax hv0 hvmin hvmax s S hs hsS
    hslo hShi hSδ => ?_⟩
  exact (ObeliskV1.TheoristCheck.T1.lit_order_two _ hT hg _ (coneK_pos_of hp0.le hp1.le hψ) (σ * μ)
    hpe (by positivity) c₁ c₂ δ hc1 hbend vmin vmax hv0 hvmin hvmax s S hs hsS hslo hShi
    (by linarith)).2

/-- **Statement 4, round the axis, first order.** The same with `μ` the largest value of `latA3`
and its positive pattern `ψ` (`axis_top_pos`). -/
theorem axis_lit_order_one (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ ψ, HasEigen (latA3 n p) μ ψ ∧ (∀ μ' ψ', HasEigen (latA3 n p) μ' ψ' → μ' ≤ μ) ∧
      (∀ k, 0 < ψ k) ∧
      (∀ x, ∑ y, axisT n p σ x y * (∑ s, coneK p y s * ψ s) = σ * μ * ∑ s, coneK p x s * ψ s) ∧
      ∀ (c₁ c₂ δ : ℝ), 0 < c₁ → c₁ ≤ c₂ →
        (∀ y, 0 < y → y < δ → γ - c₂ * y ≤ g y / y ∧ g y / y ≤ γ - c₁ * y) →
        ∀ (vmin vmax : ℝ), 0 < vmin → (∀ x, vmin ≤ ∑ s, coneK p x s * ψ s) →
        (∀ x, ∑ s, coneK p x s * ψ s ≤ vmax) →
        ∀ (s S : ℝ), 0 < s → c₂ * (σ * μ) ^ 2 * vmax * s ≤ γ * (σ * μ) - 1 →
        γ * (σ * μ) - 1 ≤ c₁ * (σ * μ) ^ 2 * vmin * S → σ * μ * S * vmax < δ →
        ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 < e x) → loopMap (axisT n p σ) 0 g e = e →
          ∀ x, s * (∑ t, coneK p x t * ψ t) ≤ e x ∧ e x ≤ S * (∑ t, coneK p x t * ψ t) := by
  obtain ⟨μ, ψ, hE, htop, -, hμ, hpos, heig⟩ := axis_top_pos hn hp0 hp1
  have hpe := place_eig (coneK (n := n) p) volP (wA n) σ μ ψ (axis_heig heig)
  refine ⟨μ, ψ, hE, htop, hpos, hpe, fun c₁ c₂ δ hc1 hc12 hbend vmin vmax hv0 hvmin hvmax s S hs
    hslo hShi hSδ => ?_⟩
  exact (ObeliskV1.TheoristCheck.T1.lit_order_one _ (axisT_nonneg hp0.le hp1.le hσ.le) hg _
    (coneK_pos_of hp0.le hp1.le hpos) (σ * μ) hpe (by positivity) c₁ c₂ δ hc1 hc12 hbend vmin vmax
    hv0 hvmin hvmax s S hs hslo hShi (by linarith)).2

/-- **Statement 4, round the axis, second order.** -/
theorem axis_lit_order_two (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) :
    ∃ μ ψ, HasEigen (latA3 n p) μ ψ ∧ (∀ μ' ψ', HasEigen (latA3 n p) μ' ψ' → μ' ≤ μ) ∧
      (∀ k, 0 < ψ k) ∧
      ∀ (c₁ c₂ δ : ℝ), 0 < c₁ →
        (∀ y, 0 < y → y < δ → γ - c₂ * y ^ 2 ≤ g y / y ∧ g y / y ≤ γ - c₁ * y ^ 2) →
        ∀ (vmin vmax : ℝ), 0 < vmin → (∀ x, vmin ≤ ∑ s, coneK p x s * ψ s) →
        (∀ x, ∑ s, coneK p x s * ψ s ≤ vmax) →
        ∀ (s S : ℝ), 0 < s → s ≤ S → c₂ * (σ * μ) ^ 3 * vmax ^ 2 * s ^ 2 ≤ γ * (σ * μ) - 1 →
        γ * (σ * μ) - 1 ≤ c₁ * (σ * μ) ^ 3 * vmin ^ 2 * S ^ 2 → σ * μ * S * vmax < δ →
        ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 < e x) → loopMap (axisT n p σ) 0 g e = e →
          ∀ x, s * (∑ t, coneK p x t * ψ t) ≤ e x ∧ e x ≤ S * (∑ t, coneK p x t * ψ t) := by
  obtain ⟨μ, ψ, hE, htop, -, hμ, hpos, heig⟩ := axis_top_pos hn hp0 hp1
  have hpe := place_eig (coneK (n := n) p) volP (wA n) σ μ ψ (axis_heig heig)
  refine ⟨μ, ψ, hE, htop, hpos, fun c₁ c₂ δ hc1 hbend vmin vmax hv0 hvmin hvmax s S hs hsS
    hslo hShi hSδ => ?_⟩
  exact (ObeliskV1.TheoristCheck.T1.lit_order_two _ (axisT_nonneg hp0.le hp1.le hσ.le) hg _
    (coneK_pos_of hp0.le hp1.le hpos) (σ * μ) hpe (by positivity) c₁ c₂ δ hc1 hbend vmin vmax
    hv0 hvmin hvmax s S hs hsS hslo hShi (by linarith)).2

/-- The saturating response bends at first order: on `0 < y < δ`,
`γ − γ y ≤ g(y)/y ≤ γ − (γ/(1 + δ)) y`. -/
theorem rat_bend {γ : ℝ} (hγ : 0 < γ) {δ : ℝ} (y : ℝ) (hy : 0 < y) (hyδ : y < δ) :
    γ - γ * y ≤ ObeliskV1.TheoristCheck.T1.ratResp γ y / y ∧
      ObeliskV1.TheoristCheck.T1.ratResp γ y / y ≤ γ - γ / (1 + δ) * y := by
  rw [ObeliskV1.TheoristCheck.T1.ratResp_of_nonneg hy.le]
  have e : γ * y / (1 + y) / y = γ / (1 + y) := by field_simp
  rw [e]
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith [mul_pos hγ (mul_pos hy hy)]
  · rw [div_le_iff₀ (by linarith)]
    have : γ / (1 + δ) * y * (1 + y) ≤ γ * y := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_pos hγ hy]
    nlinarith

/-- **Statement 4 with explicit constants**, flat slice, response `γy/(1 + y)`, `δ = 1`. With
`λ = σμ`, `ε = γλ − 1 > 0` and bounds `vmin ≤ v ≤ vmax` of the place pattern, if
`2 ε vmax < γ λ vmin` ("close"), every positive state lies between `ε/(γ λ² vmax)·v` and
`2ε/(γ λ² vmin)·v`. -/
theorem cone_lit_rat (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ μ, (∀ μ' u, HasEigen (latA n p) μ' u → μ' ≤ μ) ∧
      HasEigen (latA n p) μ (fun k => 1 / (μ - mLine p (mid n k))) ∧
      ∀ (vmin vmax : ℝ), 0 < vmin →
        (∀ x, vmin ≤ ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s)))) →
        (∀ x, ∑ s, coneK p x s * (1 / (μ - mLine p (mid n s))) ≤ vmax) →
        0 < γ * (σ * μ) - 1 → 2 * (γ * (σ * μ) - 1) * vmax < γ * (σ * μ) * vmin →
        ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 < e x) →
          loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0
            (ObeliskV1.TheoristCheck.T1.ratResp γ) e = e →
          ∀ x, (γ * (σ * μ) - 1) / (γ * (σ * μ) ^ 2 * vmax) *
              (∑ t, coneK p x t * (1 / (μ - mLine p (mid n t)))) ≤ e x ∧
            e x ≤ 2 * (γ * (σ * μ) - 1) / (γ * (σ * μ) ^ 2 * vmin) *
              (∑ t, coneK p x t * (1 / (μ - mLine p (mid n t)))) := by
  obtain ⟨μ, htop, heig, hlo, -, hmain⟩ :=
    cone_lit_order_one hn hp0 hp1 hσ (ObeliskV1.TheoristCheck.T1.response_rat hγ)
  refine ⟨μ, htop, heig, fun vmin vmax hv0 hvmin hvmax hε hclose e he hfix x => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hμ : 0 < μ := by
    have := hlo ⟨0, hn⟩
    have := mLine_nonneg (p := p) (mid_mem hn ⟨0, hn⟩).1.le (mid_mem hn ⟨0, hn⟩).2.le
    have : 0 < p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                     positivity
    linarith
  set lam := σ * μ with hlam
  have hl : 0 < lam := by positivity
  obtain ⟨x0⟩ : Nonempty (ConeSwitch.Place n) := ⟨hub hn ⟨0, hn⟩⟩
  have hvv : vmin ≤ vmax := (hvmin x0).trans (hvmax x0)
  have hvmax0 : 0 < vmax := lt_of_lt_of_le hv0 hvv
  set ε := γ * lam - 1
  refine (hmain (γ / (1 + 1)) γ 1 (by positivity) (by
      rw [div_le_iff₀ (by norm_num)]; linarith) (rat_bend hγ) vmin vmax hv0 hvmin hvmax
    (ε / (γ * lam ^ 2 * vmax)) (2 * ε / (γ * lam ^ 2 * vmin)) (by positivity)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp; ring)) ?_).2 e he hfix x
  rw [show lam * (2 * ε / (γ * lam ^ 2 * vmin)) * vmax = 2 * ε * vmax / (γ * lam * vmin) by
    field_simp]
  rw [div_lt_one (by positivity)]; exact hclose

/-! ## 6. Round the axis: where the lit state's arrivals sit -/

/-- ADDED candidate encoding, adopts nothing. What a place pattern `e` sends to surface cell `k`
round the axis, per unit area: `wA_k Σ_x vol(x)·K(x, k)·e(x)`. -/
def arrA (n : ℕ) (p : ℝ) (e : ConeSwitch.Place n → ℝ) (k : Fin n) : ℝ :=
  wA n k * ∑ x : ConeSwitch.Place n, volP x * coneK p x k * e x

theorem area_arrA (p : ℝ) (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    area n k * arrA n p e k = ∑ x : ConeSwitch.Place n, volP x * coneK p x k * e x := by
  unfold arrA wA
  rw [← mul_assoc, mul_one_div_cancel (area_pos k).ne', one_mul]

/-- The round trip round the axis, applied to a place pattern, is `σ` times the pattern read back
from its arrivals. -/
theorem axis_arg (p σ : ℝ) (e : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    ∑ y, axisT n p σ x y * e y = σ * ∑ s, coneK p x s * arrA n p e s := by
  rw [axisT_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold arrA
  rw [show (∑ y, coneK p y s * volP y * e y) = ∑ y, volP y * coneK p y s * e y from
    Finset.sum_congr rfl fun y _ => by ring]
  ring

theorem axis_norm_eq (p : ℝ) (e : ConeSwitch.Place n → ℝ) :
    ∑ k, area n k * arrA n p e k ^ 2 =
      ∑ y : ConeSwitch.Place n, volP y * e y * ∑ k, coneK p y k * arrA n p e k := by
  have h : ∀ k, area n k * arrA n p e k ^ 2 =
      ∑ y : ConeSwitch.Place n, arrA n p e k * (volP y * coneK p y k * e y) := by
    intro k
    rw [← Finset.mul_sum, ← area_arrA]; ring
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem axis_quad_eq (p : ℝ) (φ : Fin n → ℝ) :
    quad (gram3 n p) φ = ∑ x : ConeSwitch.Place n, volP x * (∑ k, coneK p x k * φ k) ^ 2 := by
  have e1 : quad (gram3 n p) φ =
      ∑ k, ∑ l, ∑ x : ConeSwitch.Place n, volP x * (coneK p x k * φ k) * (coneK p x l * φ l) := by
    unfold quad
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← place_gram, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1]
  rw [Finset.sum_congr rfl fun k _ => (Finset.sum_comm :
    ∑ l, ∑ x : ConeSwitch.Place n, volP x * (coneK p x k * φ k) * (coneK p x l * φ l) =
      ∑ x : ConeSwitch.Place n, ∑ l, volP x * (coneK p x k * φ k) * (coneK p x l * φ l))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **The lit state's arrivals have quotient at least `1/(γσ)`.** For any non-negative state of
the loop round the axis, with `γ, σ > 0`, the area-weighted square of its arrivals is at most `γσ`
times their round-trip quadratic form. Only `g(y) ≤ γ y` is used. -/
theorem axis_arrivals_quot {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℝ}
    {γ : ℝ} (hg : Response g γ) (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap (axisT n p σ) 0 g e = e) :
    ∑ k, area n k * arrA n p e k ^ 2 ≤ γ * σ * quad (gram3 n p) (arrA n p e) := by
  rw [axis_norm_eq, axis_quad_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  set B := ∑ k, coneK p y k * arrA n p e k with hB
  have hφ0 : ∀ k, 0 ≤ arrA n p e k := fun k => mul_nonneg (one_div_pos.mpr (area_pos k)).le
    (Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (volP_pos x).le
      (castK_nonneg h0 h1 x.1 k)) (he x))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => mul_nonneg (castK_nonneg h0 h1 y.1 k) (hφ0 k)
  have hey : e y = g (σ * B) := by
    have := fixed_apply hfix y
    rw [this, axis_arg]; simp only [Pi.zero_apply, add_zero, hB]
  have hle : e y ≤ γ * (σ * B) := by rw [hey]; exact hg.le_slope (by positivity)
  have hv := (volP_pos y).le
  have := mul_le_mul_of_nonneg_left hle (mul_nonneg hv hB0)
  nlinarith

/-- The concentration bound for any pattern whose quotient is at least `q`. -/
theorem concentrate_q (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (q : ℝ) (u : Fin n → ℝ)
    (hu : q * ∑ k, area n k * u k ^ 2 ≤ quad (gram3 n p) u) :
    gapN n p * ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * u k ^ 2 ≤
      (p * (1 - p) * hsum n + (Dg n p ⟨0, hn⟩ - q)) * ∑ k, area n k * u k ^ 2 := by
  set c0 : Fin n := ⟨0, hn⟩
  have hsp := quad_split h0 h1 u
  have hD : ∑ k, Dg n p k * area n k * u k ^ 2 ≤
      Dg n p c0 * (area n c0 * u c0 ^ 2) +
        (p ^ 2 + (1 - p) ^ 2 * n / 3) * ∑ k ∈ Finset.univ.erase c0, area n k * u k ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0), Finset.mul_sum]
    have : ∑ k ∈ Finset.univ.erase c0, Dg n p k * area n k * u k ^ 2 ≤
        ∑ k ∈ Finset.univ.erase c0, (p ^ 2 + (1 - p) ^ 2 * n / 3) * (area n k * u k ^ 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk0 : k ≠ c0 := Finset.ne_of_mem_erase hk
      have hk' : (k:ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
      have := Dg_le (p := p) k hk'
      have := mul_nonneg (area_pos k).le (sq_nonneg (u k))
      nlinarith
    linarith
  have hsplitN : ∑ k, area n k * u k ^ 2 =
      area n c0 * u c0 ^ 2 + ∑ k ∈ Finset.univ.erase c0, area n k * u k ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ c0)).symm
  have hDz : Dg n p c0 = p ^ 2 / (2 * n) + (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) := Dg_zero hn p
  set a0 := area n c0 * u c0 ^ 2
  set R := ∑ k ∈ Finset.univ.erase c0, area n k * u k ^ 2
  set D1 := p ^ 2 + (1 - p) ^ 2 * n / 3
  set D0 := Dg n p c0
  rw [hsplitN] at hu hsp ⊢
  have hgap : gapN n p = D0 - D1 := by unfold gapN; rw [hDz]
  rw [hgap]
  nlinarith

/-- **Statement 6, round the axis, a lit state's arrivals off the band nearest A.** For
`0 ≤ p ≤ 1`, `γ, σ > 0` and any non-negative state of the loop, the area-weighted square of its
arrivals off the cell nearest A is bounded:
`gapN · (off A) ≤ (p(1 − p)·hsum n + Dg₀ − 1/(γσ)) · (all)`. -/
theorem axis_arrivals_concentrate (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) (hγ : 0 < γ)
    (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x) (hfix : loopMap (axisT n p σ) 0 g e = e) :
    gapN n p * ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * arrA n p e k ^ 2 ≤
      (p * (1 - p) * hsum n + (Dg n p ⟨0, hn⟩ - 1 / (γ * σ))) *
        ∑ k, area n k * arrA n p e k ^ 2 := by
  refine concentrate_q hn h0 h1 _ _ ?_
  have h := axis_arrivals_quot h0 h1 hσ hg e he hfix
  have hγσ : 0 < γ * σ := mul_pos hγ hσ
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hγσ]
  linarith

/-- **Statement 6 in terms of how far past the switch.** With `μ` the largest value of `latA3`
(any area bound, in fact), for every non-negative state:
`gapN · (off A) ≤ (p(1 − p)·hsum n + μ·(1 − 1/(γσμ))) · (all)`; with `γσμ = 1 + ε` the second
term is `μ ε/(1 + ε)`. -/
theorem axis_offShare_le (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) (hγ : 0 < γ) {μ : ℝ}
    (hB : IsAreaBound (gram3 n p) (area n) μ)
    (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x) (hfix : loopMap (axisT n p σ) 0 g e = e) :
    gapN n p * ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * arrA n p e k ^ 2 ≤
      (p * (1 - p) * hsum n + μ * (1 - 1 / (γ * (σ * μ)))) *
        ∑ k, area n k * arrA n p e k ^ 2 := by
  have hge : Dg n p ⟨0, hn⟩ + p * (1 - p) / n ≤ μ := by
    have h := bound_ge_cell hB ⟨0, hn⟩ (area_pos _)
    have e' : gram3 n p ⟨0, hn⟩ ⟨0, hn⟩ / area n ⟨0, hn⟩ = latA3 n p ⟨0, hn⟩ ⟨0, hn⟩ := rfl
    rw [e', latA3_eq] at h
    simp only [↓reduceIte, max_self] at h
    unfold Dg
    have hq0 := (hq_pos (⟨0, hn⟩ : Fin n)).ne'
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [add_div, show p * (1 - p) * hq (⟨0, hn⟩ : Fin n) / (n * hq ⟨0, hn⟩) = p * (1 - p) / n by
      field_simp] at h
    exact h
  have hc : 0 ≤ p * (1 - p) / n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
    positivity
  have hμ : 0 < μ := by
    have := Dg_zero hn p
    have : 0 < Dg n p ⟨0, hn⟩ := by
      unfold Dg diagE
      have := hq_pos (⟨0, hn⟩ : Fin n); have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hq0 : hq (⟨0, hn⟩ : Fin n) = 1/2 := by unfold hq; simp
      rw [hq0]
      rcases (sub_nonneg.mpr h1).lt_or_eq with h | h
      · have : 0 < (1 - p) ^ 2 * ((n:ℝ) ^ 2 - (1/2) ^ 2 - 1/4) / 2 := by
          have : (0:ℝ) < (n:ℝ) ^ 2 - (1/2) ^ 2 - 1/4 := by nlinarith
          positivity
        have : 0 ≤ p ^ 2 * (1/2) ^ 2 := by positivity
        positivity
      · have hp : p = 1 := by linarith
        subst hp; norm_num; positivity
    linarith
  have h := axis_arrivals_concentrate hn h0 h1 hσ hg hγ e he hfix
  have hN : 0 ≤ ∑ k, area n k * arrA n p e k ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (area_pos k).le (sq_nonneg _)
  have hrw : μ * (1 - 1 / (γ * (σ * μ))) = μ - 1 / (γ * σ) := by field_simp
  rw [hrw]
  have : Dg n p ⟨0, hn⟩ - 1 / (γ * σ) ≤ μ - 1 / (γ * σ) := by linarith
  nlinarith

/-! ## 7. Far above the switch -/

section far
variable {X : Type*} [Fintype X]

/-- **Near the ceiling.** For a response `h` in C-044's class with ceiling `H = sup h`, and any
`η > 0`, there is `R` such that for every round trip whose row sums are all at least `R`, every
positive state lies between `H − η` and `H` at every place. -/
theorem lit_near_ceiling {h : ℝ → ℝ} {κ : ℝ} (hh : Response h κ) (η : ℝ) (hη : 0 < η) :
    ∃ R > 0, ∀ T : X → X → ℝ, (∀ x y, 0 ≤ T x y) → (∀ x, R ≤ ∑ y, T x y) →
      ∀ e : X → ℝ, (∀ x, 0 < e x) → loopMap T 0 h e = e →
        ∀ x, sSup (Set.range h) - η ≤ e x ∧ e x ≤ sSup (Set.range h) := by
  set H := sSup (Set.range h) with hH
  have hle : ∀ y, h y ≤ H := fun y => le_csSup hh.bdd ⟨y, rfl⟩
  have hup : ∀ (T : X → X → ℝ) (e : X → ℝ), loopMap T 0 h e = e → ∀ x, e x ≤ H := fun T e hfix x => by
    rw [fixed_apply hfix x]; exact hle _
  by_cases hηH : H ≤ η
  · refine ⟨1, one_pos, fun T _ _ e he hfix x => ⟨by linarith [he x], hup T e hfix x⟩⟩
  push Not at hηH
  obtain ⟨_, ⟨y0, rfl⟩, hy0⟩ := exists_lt_of_lt_csSup (Set.range_nonempty h)
    (show H - η < H by linarith)
  set Y := max y0 1
  have hY : 0 < Y := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hhY : H - η < h Y := lt_of_lt_of_le hy0 (hh.mono (le_max_left _ _))
  set c := H - η with hc
  have hc0 : 0 < c := by linarith
  refine ⟨Y / c, by positivity, fun T hT hrow e he hfix x => ⟨?_, hup T e hfix x⟩⟩
  have hR : 0 < Y / c := by positivity
  have hrowlit : ∀ x, (∃ y, 0 < T x y) ∨ 0 < (0 : X → ℝ) x := by
    intro x; left
    by_contra hcon; push Not at hcon
    have : ∑ y, T x y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (hcon y) (hT x y)
    linarith [hrow x]
  have hlo : (fun _ : X => c) ≤ loopMap T 0 h (fun _ => c) := fun x => by
    show c ≤ h (∑ y, T x y * c + 0)
    rw [add_zero, ← Finset.sum_mul]
    have : Y ≤ (∑ y, T x y) * c := by
      have := mul_le_mul_of_nonneg_right (hrow x) hc0.le
      rwa [div_mul_cancel₀ _ hc0.ne'] at this
    exact hhY.le.trans (hh.mono this)
  have hhi : loopMap T 0 h (fun _ => H) ≤ (fun _ => H) := fun x => hle _
  obtain ⟨e', he'lo, -, he'fix⟩ := exists_fixed_between _ (loopMap_mono hT 0 hh.mono) _ _ hlo hhi
    (fun _ => by show c ≤ H; linarith)
  have he'pos : ∀ x, 0 < e' x := fun x => lt_of_lt_of_le hc0 (he'lo x)
  have := fixed_unique T hT 0 (fun _ => le_rfl) hh hrowlit e e' he he'pos hfix he'fix
  rw [this]; exact he'lo x

/-- Scaling a response by a positive gain keeps it in C-044's class. -/
theorem response_smul {h : ℝ → ℝ} {κ : ℝ} (hh : Response h κ) {γ : ℝ} (hγ : 0 < γ) :
    Response (fun y => γ * h y) (γ * κ) where
  mono := fun a b hab => mul_le_mul_of_nonneg_left (hh.mono hab) hγ.le
  zero := by simp [hh.zero]
  bdd := by
    obtain ⟨M, hM⟩ := hh.bdd
    exact ⟨γ * M, by rintro _ ⟨y, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨y, rfl⟩) hγ.le⟩
  sub := by
    intro a ha b hb hab
    show γ * h b / b < γ * h a / a
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hh.sub ha hb hab) hγ
  slope := by
    have := hh.slope.const_mul γ
    refine this.congr fun y => ?_
    simp only [mul_div_assoc]

/-- **Statement 7, generic.** For the family `γ·h` with `h` fixed in C-044's class, ceiling
`H = sup h`, in a connected round trip with every row lit: for every `η > 0` there is `Γ` such that
for every `γ ≥ Γ` the lit state lies between `γ(H − η)` and `γH` at every place. -/
theorem far_above (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hirr : SurfaceLoop.Irreducible T)
    (hrow : ∀ x, ∃ y, 0 < T x y) {h : ℝ → ℝ} {κ : ℝ} (hh : Response h κ) (η : ℝ) (hη : 0 < η) :
    ∃ Γ > 0, ∀ γ, Γ ≤ γ → ∀ e : X → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
      loopMap T 0 (fun y => γ * h y) e = e →
        ∀ x, γ * (sSup (Set.range h) - η) ≤ e x ∧ e x ≤ γ * sSup (Set.range h) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_pos, fun _ _ e _ _ _ x => (IsEmpty.false x).elim⟩
  obtain ⟨R, hR, hmain⟩ := lit_near_ceiling (X := X) hh η hη
  have hrs : ∀ x, 0 < ∑ y, T x y := fun x => by
    obtain ⟨y, hy⟩ := hrow x
    exact lt_of_lt_of_le hy (Finset.single_le_sum (f := fun y => T x y) (fun y _ => hT x y)
      (Finset.mem_univ y))
  obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image Finset.univ (fun x => ∑ y, T x y)
    Finset.univ_nonempty
  set r := ∑ y, T x0 y
  have hr : 0 < r := hrs x0
  refine ⟨R / r, by positivity, fun γ hγ e he hne hfix x => ?_⟩
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hepos := fixed_pos T hT 0 (fun _ => le_rfl) (response_smul hh hγ0) hirr e he hne hfix
  set u : X → ℝ := fun x => e x / γ
  have hufix : loopMap (fun x y => γ * T x y) 0 h u = u := by
    funext x
    show h (∑ y, γ * T x y * (e y / γ) + 0) = e x / γ
    have : ∑ y, γ * T x y * (e y / γ) + 0 = ∑ y, T x y * e y + 0 :=
      by rw [Finset.sum_congr rfl fun y _ =>
        (show γ * T x y * (e y / γ) = T x y * e y by field_simp)]
    rw [this, eq_div_iff hγ0.ne', mul_comm]
    exact (fixed_apply hfix x).symm
  have hrowR : ∀ x, R ≤ ∑ y, γ * T x y := fun x => by
    rw [← Finset.mul_sum]
    have h1 : R / r * r ≤ γ * r := mul_le_mul_of_nonneg_right hγ hr.le
    rw [div_mul_cancel₀ _ hr.ne'] at h1
    have h2 : γ * r ≤ γ * ∑ y, T x y := mul_le_mul_of_nonneg_left (hx0 x (Finset.mem_univ x)) hγ0.le
    linarith
  obtain ⟨hlo, hhi⟩ := hmain _ (fun x y => mul_nonneg hγ0.le (hT x y)) hrowR u
    (fun x => div_pos (hepos x) hγ0) hufix x
  have hux : u x = e x / γ := rfl
  rw [hux, le_div_iff₀ hγ0] at hlo
  rw [hux, div_le_iff₀ hγ0] at hhi
  constructor <;> linarith

end far

/-- **Statement 7, flat slice.** -/
theorem cone_far_above (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {h : ℝ → ℝ} {κ : ℝ} (hh : Response h κ) (η : ℝ) (hη : 0 < η) :
    ∃ Γ > 0, ∀ γ, Γ ≤ γ → ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
      loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 (fun y => γ * h y) e = e →
        ∀ x, γ * (sSup (Set.range h) - η) ≤ e x ∧ e x ≤ γ * sSup (Set.range h) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : ∀ x y, 0 ≤ placeT (coneK (n := n) p) coneA (1 / n) σ x y := fun x y =>
    mul_nonneg (loopM_nonneg _ (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) _ _
      (fun _ => by positivity) (fun _ => hσ.le) x y) (coneA_pos y).le
  exact far_above _ hT (cone_irreducible hn hp0 hp1 hσ)
    (fun x => ⟨x, self_link_pos hp0 hp1 (fun _ => 1 / n) (fun _ => by positivity) coneA
      coneA_pos hσ x⟩) hh η hη

/-- **Statement 7, round the axis.** -/
theorem axis_far_above (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {h : ℝ → ℝ} {κ : ℝ} (hh : Response h κ) (η : ℝ) (hη : 0 < η) :
    ∃ Γ > 0, ∀ γ, Γ ≤ γ → ∀ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) → e ≠ 0 →
      loopMap (axisT n p σ) 0 (fun y => γ * h y) e = e →
        ∀ x, γ * (sSup (Set.range h) - η) ≤ e x ∧ e x ≤ γ * sSup (Set.range h) :=
  far_above _ (axisT_nonneg hp0.le hp1.le hσ.le) (axis_irreducible hn hp0 hp1 hσ)
    (fun x => ⟨x, self_link_pos hp0 hp1 (wA n) (fun k => one_div_pos.mpr (area_pos k)) volP
      volP_pos hσ x⟩) hh η hη

/-- Arrivals are monotone and scale with the sending. -/
theorem arrA_le (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) {e e' : ConeSwitch.Place n → ℝ}
    (hle : ∀ x, e x ≤ e' x) (k : Fin n) : arrA n p e k ≤ arrA n p e' k := by
  unfold arrA
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
    (one_div_pos.mpr (area_pos k)).le
  exact mul_le_mul_of_nonneg_left (hle x) (mul_nonneg (volP_pos x).le (castK_nonneg h0 h1 x.1 k))

theorem arrA_const (p c : ℝ) (k : Fin n) : arrA n p (fun _ => c) k = c * arrA n p (fun _ => 1) k := by
  unfold arrA; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem arrA_one_pos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin n) : 0 < arrA n p (fun _ => 1) k := by
  unfold arrA
  refine mul_pos (one_div_pos.mpr (area_pos k)) ?_
  set d : ConeSwitch.Place n := ⟨(k, k), le_rfl⟩
  have hd : 0 < volP d * coneK p d k * 1 := by
    have : coneK p d k = 1 := by unfold coneK castK; simp [d]
    rw [this]; simpa using volP_pos d
  exact lt_of_lt_of_le hd (Finset.single_le_sum (f := fun x => volP x * coneK p x k * 1)
    (fun x _ => mul_nonneg (mul_nonneg (volP_pos x).le (castK_nonneg h0 h1 x.1 k)) zero_le_one)
    (Finset.mem_univ d))

/-- **Statement 6, the failure far above the switch.** With the lit state between `γ(H − η)` and
`γH` at every place (`axis_far_above`), its share of arrivals off the cell nearest A is at least
`((H − η)/H)²` times the share of the arrivals of a level sending `A_k = arrA 1`:
`(H − η)²·R(A)·N(e) ≤ H²·R(e)·N(A)`. -/
theorem axis_offShare_ge_far (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {γ H η : ℝ}
    (hγ : 0 < γ) (hηH : η ≤ H) (e : ConeSwitch.Place n → ℝ)
    (hb : ∀ x, γ * (H - η) ≤ e x ∧ e x ≤ γ * H) :
    (H - η) ^ 2 * (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * arrA n p (fun _ => 1) k ^ 2) *
        (∑ k, area n k * arrA n p e k ^ 2) ≤
      H ^ 2 * (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * arrA n p e k ^ 2) *
        (∑ k, area n k * arrA n p (fun _ => 1) k ^ 2) := by
  set A := arrA n p (fun _ => 1)
  have hL : 0 ≤ γ * (H - η) := mul_nonneg hγ.le (by linarith)
  have hlo : ∀ k, γ * (H - η) * A k ≤ arrA n p e k := fun k => by
    rw [← arrA_const]; exact arrA_le p h0 h1 (fun x => (hb x).1) k
  have hhi : ∀ k, arrA n p e k ≤ γ * H * A k := fun k => by
    rw [← arrA_const]; exact arrA_le p h0 h1 (fun x => (hb x).2) k
  have hA0 : ∀ k, 0 < A k := arrA_one_pos h0 h1
  have hsq_lo : ∀ k, (γ * (H - η)) ^ 2 * (area n k * A k ^ 2) ≤ area n k * arrA n p e k ^ 2 := by
    intro k
    have h1' : 0 ≤ γ * (H - η) * A k := mul_nonneg hL (hA0 k).le
    have := pow_le_pow_left₀ h1' (hlo k) 2
    have ha := (area_pos k).le
    nlinarith
  have hsq_hi : ∀ k, area n k * arrA n p e k ^ 2 ≤ (γ * H) ^ 2 * (area n k * A k ^ 2) := by
    intro k
    have h1' : 0 ≤ arrA n p e k := le_trans (mul_nonneg hL (hA0 k).le) (hlo k)
    have := pow_le_pow_left₀ h1' (hhi k) 2
    have ha := (area_pos k).le
    nlinarith
  set RA := ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * A k ^ 2
  set NA := ∑ k, area n k * A k ^ 2
  set Re := ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * arrA n p e k ^ 2
  set Ne := ∑ k, area n k * arrA n p e k ^ 2
  have hR : (γ * (H - η)) ^ 2 * RA ≤ Re := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hsq_lo k
  have hN : Ne ≤ (γ * H) ^ 2 * NA := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hsq_hi k
  have hRA : 0 ≤ RA := Finset.sum_nonneg fun k _ => mul_nonneg (area_pos k).le (sq_nonneg _)
  have hNA : 0 ≤ NA := Finset.sum_nonneg fun k _ => mul_nonneg (area_pos k).le (sq_nonneg _)
  have hγ2 : 0 < γ ^ 2 := by positivity
  have key : γ ^ 2 * ((H - η) ^ 2 * RA * Ne) ≤ γ ^ 2 * (H ^ 2 * Re * NA) := by
    have a1 : (H - η) ^ 2 * RA * Ne ≤ (H - η) ^ 2 * RA * ((γ * H) ^ 2 * NA) :=
      mul_le_mul_of_nonneg_left hN (mul_nonneg (sq_nonneg _) hRA)
    have a2 : (γ * (H - η)) ^ 2 * RA * (H ^ 2 * NA) ≤ Re * (H ^ 2 * NA) :=
      mul_le_mul_of_nonneg_right hR (mul_nonneg (sq_nonneg _) hNA)
    nlinarith
  exact le_of_mul_le_mul_left key hγ2

/-- The level sending's arrivals put a positive share off the cell nearest A on every lattice of
two or more cells. -/
theorem level_offA_pos (hn : 2 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 < ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), area n k * arrA n p (fun _ => 1) k ^ 2 := by
  have hk : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n) := by simp
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => area n k * arrA n p (fun _ => 1) k ^ 2)
    (fun k _ => mul_nonneg (area_pos k).le (sq_nonneg _)) hk)
  have := arrA_one_pos (n := n) h0 h1 ⟨1, by omega⟩
  have := area_pos (n := n) ⟨1, by omega⟩
  positivity

/-! ## 5. Uneven split, flat slice: which way the lit state leans -/

/-- ADDED candidate encoding, adopts nothing. What a place cell `z` sends when the surface returns
the pattern `φ`: `g(σ(p φ(down) + (1 − p) φ(across)))`. -/
def liftF (p σ : ℝ) (g : ℝ → ℝ) (φ : Fin n → ℝ) (z : Fin n × Fin n) : ℝ :=
  g (σ * (p * φ z.1 + (1 - p) * φ z.2))

/-- ADDED candidate encoding, adopts nothing. The loop read on the surface: the arrivals per unit
length when every place sends `liftF φ`. -/
def surfMap (n : ℕ) (p σ : ℝ) (g : ℝ → ℝ) (φ : Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 / n) * ∑ z, tri z * castK p z k * liftF p σ g φ z

theorem cone_arg (p σ : ℝ) (e : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    ∑ y, placeT (coneK (n := n) p) coneA (1 / n) σ x y * e y =
      σ * (p * arr n p e x.1.1 + (1 - p) * arr n p e x.1.2) := by
  have h := T_apply (coneK (n := n) p) (fun _ => (1:ℝ) / n) σ coneA e x
  have e1 : ∑ y, placeT (coneK (n := n) p) coneA (1 / n) σ x y * e y =
      ∑ y, loopM (coneK p) (fun _ => (1:ℝ) / n) (fun _ => σ) x y * coneA y * e y := rfl
  rw [e1, h]
  have e2 : ∀ s, coneK p x s * σ * ((fun _ => (1:ℝ) / n) s * ∑ y, coneA y * coneK p y s * e y) =
      σ * (coneK p x s * arr n p e s) := fun s => by unfold arr; ring
  rw [Finset.sum_congr rfl fun s _ => e2 s, ← Finset.mul_sum]
  unfold coneK; rw [castK_apply]

theorem fixed_lift {p σ : ℝ} {g : ℝ → ℝ} {e : ConeSwitch.Place n → ℝ}
    (hfix : loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e) (x : ConeSwitch.Place n) :
    e x = liftF p σ g (arr n p e) x.1 := by
  rw [fixed_apply hfix x, cone_arg]; simp only [Pi.zero_apply, add_zero]; rfl

theorem arr_lift (p σ : ℝ) (g : ℝ → ℝ) (φ : Fin n → ℝ) (k : Fin n) :
    arr n p (fun x => liftF p σ g φ x.1) k = surfMap n p σ g φ k := by
  unfold arr surfMap
  congr 1
  refine sum_place (fun z => tri z * castK p z k * liftF p σ g φ z) fun z h => ?_
  unfold tri
  simp [show ¬ z.2 < z.1 from fun h' => h h'.le, show ¬ z.2 = z.1 from fun h' => h h'.le]

theorem surfMap_fix {p σ : ℝ} {g : ℝ → ℝ} {e : ConeSwitch.Place n → ℝ}
    (hfix : loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e) :
    surfMap n p σ g (arr n p e) = arr n p e := by
  funext k
  rw [← arr_lift]
  congr 1
  funext x; exact (fixed_lift hfix x).symm

theorem lift_fixed {p σ : ℝ} {g : ℝ → ℝ} {φ : Fin n → ℝ} (hφ : surfMap n p σ g φ = φ) :
    loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g (fun x => liftF p σ g φ x.1) =
      fun x => liftF p σ g φ x.1 := by
  funext x
  show g (∑ y, placeT (coneK (n := n) p) coneA (1 / n) σ x y * liftF p σ g φ y.1 + 0) = _
  rw [cone_arg, add_zero]
  have : arr n p (fun x => liftF p σ g φ x.1) = φ := by
    funext k; rw [arr_lift, hφ]
  rw [this]; rfl

theorem surfMap_monotone {p σ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hσ : 0 ≤ σ) {g : ℝ → ℝ}
    (hg : Monotone g) : Monotone (surfMap n p σ g) := by
  intro φ φ' hle k
  unfold surfMap
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (hg ?_) (mul_nonneg (tri_nonneg z) (castK_nonneg h0 h1 z k))
  have a := hle z.1; have b := hle z.2
  have : p * φ z.1 + (1 - p) * φ z.2 ≤ p * φ' z.1 + (1 - p) * φ' z.2 := by
    nlinarith [mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1)]
  exact mul_le_mul_of_nonneg_left this hσ

/-- The arrivals per unit length of a level sending: `A_k = (1/n) Σ_z tri z · castK z k`, which is
C-054's arrival line at the cell midpoint (`ConeSwitch.lattice_arrival`). -/
theorem surfMap_le (hn : 0 < n) {p σ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : ℝ → ℝ} {G : ℝ}
    (hG : ∀ y, g y ≤ G) (φ : Fin n → ℝ) (k : Fin n) :
    surfMap n p σ g φ k ≤ G * ObeliskV1.ArrivalProfile.sharpDensity p (mid n k) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← lattice_arrival hn p k]
  unfold surfMap
  rw [show G * (1 / n * ∑ z, tri z * castK p z k) = 1 / n * ∑ z, tri z * castK p z k * G by
    rw [mul_left_comm, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun z _ => by ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (hG _) (mul_nonneg (tri_nonneg z) (castK_nonneg h0 h1 z k))

theorem sharpDensity_mono {p : ℝ} (hp : 1/2 ≤ p) {a b : ℝ} (h : a ≤ b) :
    ObeliskV1.ArrivalProfile.sharpDensity p a ≤ ObeliskV1.ArrivalProfile.sharpDensity p b := by
  unfold ObeliskV1.ArrivalProfile.sharpDensity; nlinarith

theorem sharpDensity_anti {p : ℝ} (hp : p ≤ 1/2) {a b : ℝ} (h : a ≤ b) :
    ObeliskV1.ArrivalProfile.sharpDensity p b ≤ ObeliskV1.ArrivalProfile.sharpDensity p a := by
  unfold ObeliskV1.ArrivalProfile.sharpDensity; nlinarith

/-- A Knaster–Tarski step inside a class of patterns closed under bounded suprema and preserved by
the map: a fixed point in the class between `lo` and `hi`. -/
theorem exists_fixed_good {ι : Type*} (Φ : (ι → ℝ) → (ι → ℝ)) (hΦ : Monotone Φ)
    (Good : (ι → ℝ) → Prop)
    (hgood : ∀ S : Set (ι → ℝ), S.Nonempty → BddAbove S → (∀ f ∈ S, Good f) → Good (sSup S))
    (lo hi : ι → ℝ) (hpres : ∀ f, lo ≤ f → Good f → Good (Φ f)) (hlog : Good lo)
    (hlo : lo ≤ Φ lo) (hhi : Φ hi ≤ hi) (hle : lo ≤ hi) :
    ∃ e, Good e ∧ lo ≤ e ∧ e ≤ hi ∧ Φ e = e := by
  set P := {x | Good x ∧ lo ≤ x ∧ x ≤ hi ∧ x ≤ Φ x}
  have hne : P.Nonempty := ⟨lo, hlog, le_rfl, hle, hlo⟩
  have hbdd : BddAbove P := ⟨hi, fun x hx => hx.2.2.1⟩
  have hle_e : ∀ x ∈ P, x ≤ sSup P := fun x hx => le_csSup hbdd hx
  have he_hi : sSup P ≤ hi := csSup_le hne fun x hx => hx.2.2.1
  have hlo_e : lo ≤ sSup P := hle_e lo ⟨hlog, le_rfl, hle, hlo⟩
  have hG : Good (sSup P) := hgood P hne hbdd fun x hx => hx.1
  have h1 : sSup P ≤ Φ (sSup P) := csSup_le hne fun x hx => hx.2.2.2.trans (hΦ (hle_e x hx))
  have hΦe : Φ (sSup P) ∈ P :=
    ⟨hpres _ hlo_e hG, hlo_e.trans h1, (hΦ he_hi).trans hhi, hΦ h1⟩
  exact ⟨sSup P, hG, hlo_e, he_hi, le_antisymm (hle_e _ hΦe) h1⟩

theorem sSup_apply_le_of {ι : Type*} {S : Set (ι → ℝ)} (hbdd : BddAbove S)
    (f : ι → ℝ) (hf : f ∈ S) (i : ι) : f i ≤ sSup S i := by
  rw [sSup_apply_eq_sSup_image]
  obtain ⟨u, hu⟩ := hbdd
  exact le_csSup ⟨u i, by rintro _ ⟨g, hg, rfl⟩; exact hu hg i⟩ ⟨f, hf, rfl⟩

theorem sSup_apply_le {ι : Type*} {S : Set (ι → ℝ)} (hne : S.Nonempty) (i : ι) (c : ℝ)
    (h : ∀ f ∈ S, f i ≤ c) : sSup S i ≤ c := by
  rw [sSup_apply_eq_sSup_image]
  exact csSup_le (hne.image _) (by rintro _ ⟨g, hg, rfl⟩; exact h g hg)

theorem monotone_sSup {ι : Type*} [Preorder ι] (S : Set (ι → ℝ)) (hne : S.Nonempty)
    (hbdd : BddAbove S) (h : ∀ f ∈ S, Monotone f) : Monotone (sSup S) := by
  intro i j hij
  exact sSup_apply_le hne i _ fun f hf =>
    (h f hf hij).trans (sSup_apply_le_of hbdd f hf j)

theorem antitone_sSup {ι : Type*} [Preorder ι] (S : Set (ι → ℝ)) (hne : S.Nonempty)
    (hbdd : BddAbove S) (h : ∀ f ∈ S, Antitone f) : Antitone (sSup S) := by
  intro i j hij
  exact sSup_apply_le hne j _ fun f hf =>
    (h f hf hij).trans (sSup_apply_le_of hbdd f hf i)

theorem surf_expand (p : ℝ) (F : Fin n × Fin n → ℝ) (k : Fin n) :
    ∑ z, tri z * castK p z k * F z =
      ∑ j, (p * (tri (k, j) * F (k, j)) + (1 - p) * (tri (j, k) * F (j, k))) := by
  rw [Fintype.sum_prod_type, Finset.sum_add_distrib]
  simp only [castK, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem tri_le_of_le {k l : Fin n} (h : k ≤ l) (j : Fin n) : tri (k, j) ≤ tri (l, j) := by
  have h' := Fin.le_def.mp h
  unfold tri; dsimp only
  simp only [Fin.lt_def, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem tri_gap_cases {k l : Fin n} (hkl : k ≤ l) (j : Fin n) :
    tri (l, j) - tri (k, j) = 0 ∨ (k ≤ j ∧ j ≤ l) := by
  have h' := Fin.le_def.mp hkl
  unfold tri; dsimp only
  simp only [Fin.lt_def, Fin.ext_iff, Fin.le_def]
  split_ifs <;> first | (exfalso; omega) | (left; norm_num; done) | (right; omega)

theorem tri_gap_self {k l : Fin n} (h : k < l) : tri (l, k) - tri (k, k) = 1/2 := by
  unfold tri; dsimp only
  simp [h]; norm_num

/-- **The surface map keeps arrivals rising toward the rim when more goes down.** For
`1/2 ≤ p ≤ 1`, `σ ≥ 0`, a non-decreasing response that is non-negative on non-negative arguments,
a non-negative non-decreasing pattern `φ`, and `k < l`:
`surfMap φ k + (2p − 1)/(2n)·liftF φ (k, k) ≤ surfMap φ l`. -/
theorem surf_gap_mono {p σ : ℝ} (hp : 1/2 ≤ p) (h1 : p ≤ 1) (hσ : 0 ≤ σ) {g : ℝ → ℝ}
    (hg : Monotone g) (hg0 : ∀ y, 0 ≤ y → 0 ≤ g y) {φ : Fin n → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφ : Monotone φ) {k l : Fin n} (hkl : k < l) :
    surfMap n p σ g φ k + (1 / n) * ((2 * p - 1) / 2 * liftF p σ g φ (k, k)) ≤
      surfMap n p σ g φ l := by
  have hn' : (0:ℝ) < n := by have := l.isLt; exact_mod_cast (by omega : 0 < n)
  set F := liftF p σ g φ
  have hF0 : ∀ z, 0 ≤ F z := fun z => hg0 _ (mul_nonneg hσ (by
    have := hφ0 z.1; have := hφ0 z.2; have : 0 ≤ 1 - p := by linarith
    positivity))
  have hFmono : ∀ a b c d : Fin n, φ a ≤ φ c → φ b ≤ φ d → F (a, b) ≤ F (c, d) := by
    intro a b c d hac hbd
    apply hg
    apply mul_le_mul_of_nonneg_left _ hσ
    nlinarith [mul_le_mul_of_nonneg_left hac (by linarith : (0:ℝ) ≤ p),
      mul_le_mul_of_nonneg_left hbd (by linarith : (0:ℝ) ≤ 1 - p)]
  have hkl' : k ≤ l := hkl.le
  -- per-j lower bound
  have hD : ∀ j, (tri (l, j) - tri (k, j)) * (p * F (l, j) - (1 - p) * F (j, k)) ≤
      (p * (tri (l, j) * F (l, j)) + (1 - p) * (tri (j, l) * F (j, l))) -
        (p * (tri (k, j) * F (k, j)) + (1 - p) * (tri (j, k) * F (j, k))) := by
    intro j
    have e1 : tri (j, l) = 1 - tri (l, j) := by linarith [tri_swap l j]
    have e2 : tri (j, k) = 1 - tri (k, j) := by linarith [tri_swap k j]
    have a1 : F (k, j) ≤ F (l, j) := hFmono _ _ _ _ (hφ hkl') le_rfl
    have a2 : F (j, k) ≤ F (j, l) := hFmono _ _ _ _ le_rfl (hφ hkl')
    have t1 := tri_nonneg (k, j); have t2 := tri_nonneg (j, l)
    have key : (p * (tri (l, j) * F (l, j)) + (1 - p) * (tri (j, l) * F (j, l))) -
        (p * (tri (k, j) * F (k, j)) + (1 - p) * (tri (j, k) * F (j, k))) -
        (tri (l, j) - tri (k, j)) * (p * F (l, j) - (1 - p) * F (j, k)) =
        p * tri (k, j) * (F (l, j) - F (k, j)) + (1 - p) * tri (j, l) * (F (j, l) - F (j, k)) := by
      rw [e1, e2]; ring
    have b1 : 0 ≤ p * tri (k, j) * (F (l, j) - F (k, j)) :=
      mul_nonneg (mul_nonneg (by linarith) t1) (by linarith)
    have b2 : 0 ≤ (1 - p) * tri (j, l) * (F (j, l) - F (j, k)) :=
      mul_nonneg (mul_nonneg (by linarith) t2) (by linarith)
    linarith
  have hW : ∀ j, (2 * p - 1) * (tri (l, j) - tri (k, j)) * F (j, k) ≤
      (tri (l, j) - tri (k, j)) * (p * F (l, j) - (1 - p) * F (j, k)) := by
    intro j
    rcases tri_gap_cases hkl' j with h | ⟨hkj, hjl⟩
    · rw [h]; ring_nf; exact le_rfl
    · have hw := sub_nonneg.mpr (tri_le_of_le hkl' j)
      have a : F (j, k) ≤ F (l, j) := hFmono _ _ _ _ (hφ hjl) (hφ hkj)
      nlinarith [mul_le_mul_of_nonneg_left a (mul_nonneg hw (by linarith : (0:ℝ) ≤ p))]
  have hterm : ∀ j, 0 ≤ (2 * p - 1) * (tri (l, j) - tri (k, j)) * F (j, k) := fun j =>
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (tri_le_of_le hkl' j))) (hF0 _)
  unfold surfMap
  rw [surf_expand, surf_expand]
  have hsum : (2 * p - 1) / 2 * F (k, k) ≤
      ∑ j, ((p * (tri (l, j) * F (l, j)) + (1 - p) * (tri (j, l) * F (j, l))) -
        (p * (tri (k, j) * F (k, j)) + (1 - p) * (tri (j, k) * F (j, k)))) := by
    have h1 : (2 * p - 1) * (tri (l, k) - tri (k, k)) * F (k, k) ≤
        ∑ j, (2 * p - 1) * (tri (l, j) - tri (k, j)) * F (j, k) :=
      Finset.single_le_sum (f := fun j => (2 * p - 1) * (tri (l, j) - tri (k, j)) * F (j, k))
        (fun j _ => hterm j) (Finset.mem_univ k)
    rw [tri_gap_self hkl] at h1
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hW j).trans (hD j)
    linarith
  rw [Finset.sum_sub_distrib] at hsum
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 1 / n)
  linarith

/-- **The mirror: arrivals rising toward A when more goes across.** For `0 ≤ p ≤ 1/2`, a
non-negative non-increasing `φ`, and `k < l`:
`surfMap φ l + (1 − 2p)/(2n)·liftF φ (k, k) ≤ surfMap φ k`. -/
theorem surf_gap_anti {p σ : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 1/2) (hσ : 0 ≤ σ) {g : ℝ → ℝ}
    (hg : Monotone g) (hg0 : ∀ y, 0 ≤ y → 0 ≤ g y) {φ : Fin n → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφ : Antitone φ) {k l : Fin n} (hkl : k < l) :
    surfMap n p σ g φ l + (1 / n) * ((1 - 2 * p) / 2 * liftF p σ g φ (k, k)) ≤
      surfMap n p σ g φ k := by
  have hn' : (0:ℝ) < n := by have := l.isLt; exact_mod_cast (by omega : 0 < n)
  set F := liftF p σ g φ
  have hF0 : ∀ z, 0 ≤ F z := fun z => hg0 _ (mul_nonneg hσ (by
    have := hφ0 z.1; have := hφ0 z.2; have : 0 ≤ 1 - p := by linarith
    positivity))
  have hFmono : ∀ a b c d : Fin n, φ a ≤ φ c → φ b ≤ φ d → F (a, b) ≤ F (c, d) := by
    intro a b c d hac hbd
    apply hg
    apply mul_le_mul_of_nonneg_left _ hσ
    nlinarith [mul_le_mul_of_nonneg_left hac h0,
      mul_le_mul_of_nonneg_left hbd (by linarith : (0:ℝ) ≤ 1 - p)]
  have hkl' : k ≤ l := hkl.le
  have hD : ∀ j, (p * (tri (l, j) * F (l, j)) + (1 - p) * (tri (j, l) * F (j, l))) -
        (p * (tri (k, j) * F (k, j)) + (1 - p) * (tri (j, k) * F (j, k))) ≤
      (tri (l, j) - tri (k, j)) * (p * F (l, j) - (1 - p) * F (j, k)) := by
    intro j
    have e1 : tri (j, l) = 1 - tri (l, j) := by linarith [tri_swap l j]
    have e2 : tri (j, k) = 1 - tri (k, j) := by linarith [tri_swap k j]
    have a1 : F (l, j) ≤ F (k, j) := hFmono _ _ _ _ (hφ hkl') le_rfl
    have a2 : F (j, l) ≤ F (j, k) := hFmono _ _ _ _ le_rfl (hφ hkl')
    have t1 := tri_nonneg (k, j); have t2 := tri_nonneg (j, l)
    have key : (p * (tri (l, j) * F (l, j)) + (1 - p) * (tri (j, l) * F (j, l))) -
        (p * (tri (k, j) * F (k, j)) + (1 - p) * (tri (j, k) * F (j, k))) -
        (tri (l, j) - tri (k, j)) * (p * F (l, j) - (1 - p) * F (j, k)) =
        p * tri (k, j) * (F (l, j) - F (k, j)) + (1 - p) * tri (j, l) * (F (j, l) - F (j, k)) := by
      rw [e1, e2]; ring
    have b1 : p * tri (k, j) * (F (l, j) - F (k, j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 t1) (by linarith)
    have b2 : (1 - p) * tri (j, l) * (F (j, l) - F (j, k)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) t2) (by linarith)
    linarith
  have hW : ∀ j, (tri (l, j) - tri (k, j)) * (p * F (l, j) - (1 - p) * F (j, k)) ≤
      -((1 - 2 * p) * (tri (l, j) - tri (k, j)) * F (j, k)) := by
    intro j
    rcases tri_gap_cases hkl' j with h | ⟨hkj, hjl⟩
    · rw [h]; ring_nf; exact le_rfl
    · have hw := sub_nonneg.mpr (tri_le_of_le hkl' j)
      have a : F (l, j) ≤ F (j, k) := hFmono _ _ _ _ (hφ hjl) (hφ hkj)
      nlinarith [mul_le_mul_of_nonneg_left a (mul_nonneg hw h0)]
  have hterm : ∀ j, 0 ≤ (1 - 2 * p) * (tri (l, j) - tri (k, j)) * F (j, k) := fun j =>
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (tri_le_of_le hkl' j))) (hF0 _)
  unfold surfMap
  rw [surf_expand, surf_expand]
  have hsum : ∑ j, ((p * (tri (l, j) * F (l, j)) + (1 - p) * (tri (j, l) * F (j, l))) -
        (p * (tri (k, j) * F (k, j)) + (1 - p) * (tri (j, k) * F (j, k)))) ≤
      -((1 - 2 * p) / 2 * F (k, k)) := by
    have h1 : (1 - 2 * p) * (tri (l, k) - tri (k, k)) * F (k, k) ≤
        ∑ j, (1 - 2 * p) * (tri (l, j) - tri (k, j)) * F (j, k) :=
      Finset.single_le_sum (f := fun j => (1 - 2 * p) * (tri (l, j) - tri (k, j)) * F (j, k))
        (fun j _ => hterm j) (Finset.mem_univ k)
    rw [tri_gap_self hkl] at h1
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hD j).trans (hW j)
    rw [Finset.sum_neg_distrib] at h2
    linarith
  rw [Finset.sum_sub_distrib] at hsum
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 1 / n)
  linarith

theorem latA_apply_cast (p : ℝ) (ψ : Fin n → ℝ) (k : Fin n) :
    ∑ l, latA n p k l * ψ l = (1 / n) * ∑ z, tri z * castK p z k * (p * ψ z.1 + (1 - p) * ψ z.2) := by
  unfold latA
  simp_rw [← castK_apply p, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun l _ => by ring

/-- **The lit state's arrivals lie in any class of surface patterns** that is closed under bounded
suprema, preserved by the surface map on non-negative patterns, and contains the positive
multiples of the leading pattern (flat slice, `0 < p < 1`, `σ > 0`). Also:
the arrivals are positive and are a fixed point of the surface map. -/
theorem lit_arrivals_good (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) (Good : (Fin n → ℝ) → Prop)
    (hclos : ∀ S : Set (Fin n → ℝ), S.Nonempty → BddAbove S → (∀ f ∈ S, Good f) → Good (sSup S))
    (hpres : ∀ f, (∀ k, 0 ≤ f k) → Good f → Good (surfMap n p σ g f))
    (hψ : ∀ μ : ℝ, (∀ k, mLine p (mid n k) < μ) → ∀ t : ℝ, 0 < t →
      Good (fun k => t * (1 / (μ - mLine p (mid n k)))))
    (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x) (hne : e ≠ 0)
    (hfix : loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e) :
    Good (arr n p e) ∧ (∀ k, 0 < arr n p e k) ∧ surfMap n p σ g (arr n p e) = arr n p e ∧
      ∀ z, 0 < liftF p σ g (arr n p e) z := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < p * (1 - p) / n := by have : 0 < 1 - p := by linarith
                                      positivity
  obtain ⟨μ, hlo, -, -, heig, hψpos, -, -⟩ := lattice_top hn hp0 hp1
  have hμm : ∀ k, mLine p (mid n k) < μ := fun k => by linarith [hlo k]
  set ψ : Fin n → ℝ := fun k => 1 / (μ - mLine p (mid n k)) with hψdef
  have hμ : 0 < μ := by
    have := hμm ⟨0, hn⟩
    have := mLine_nonneg (p := p) (mid_mem hn ⟨0, hn⟩).1.le (mid_mem hn ⟨0, hn⟩).2.le
    linarith
  have hNe : Nonempty (ConeSwitch.Place n) := ⟨hub hn ⟨0, hn⟩⟩
  have hiff := weighted_switch_iff_w hg (coneK (n := n) p)
    (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) coneA coneA_pos (fun _ => (1:ℝ) / n)
    (fun _ => by positivity) hσ.le ψ (coneK_pos_of hp0.le hp1.le hψpos) μ (cone_heig heig)
  have hsw : 1 < γ * (σ * μ) := hiff.mp ⟨e, he, hne, hfix⟩
  obtain ⟨-, δ, hδ, hsmall⟩ := hg.exists_small (σ * μ) hsw
  set V := ∑ k, ψ k with hV
  have hV0 : 0 < V := by
    have : ψ ⟨0, hn⟩ ≤ V := Finset.single_le_sum (f := ψ) (fun k _ => (hψpos k).le)
      (Finset.mem_univ _)
    linarith [hψpos ⟨0, hn⟩]
  have hψV : ∀ k, ψ k ≤ V := fun k =>
    Finset.single_le_sum (f := ψ) (fun k _ => (hψpos k).le) (Finset.mem_univ k)
  set t := δ / (2 * σ * V) with ht
  have ht0 : 0 < t := by positivity
  set lo : Fin n → ℝ := fun k => t * ψ k with hlodef
  have hlo0 : ∀ k, 0 < lo k := fun k => mul_pos ht0 (hψpos k)
  -- the sub-solution
  have hlo_sub : lo ≤ surfMap n p σ g lo := by
    intro k
    have hstep : ∀ z : Fin n × Fin n, t / μ * (p * ψ z.1 + (1 - p) * ψ z.2) ≤ liftF p σ g lo z := by
      intro z
      set v := p * ψ z.1 + (1 - p) * ψ z.2 with hv
      have hv0 : 0 < v := by
        have h1 := hψpos z.1; have h2 := hψpos z.2
        have := mul_pos hp0 h1; have := mul_nonneg (sub_nonneg.mpr hp1.le) h2.le; linarith
      have hvV : v ≤ V := by
        have h1 := hψV z.1; have h2 := hψV z.2
        nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le,
          mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp1.le)]
      have harg : σ * (p * lo z.1 + (1 - p) * lo z.2) = σ * t * v := by
        simp only [hlodef, hv]; ring
      have hy0 : 0 < σ * t * v := by positivity
      have hyδ : σ * t * v < δ := by
        have : σ * t * v ≤ σ * t * V := mul_le_mul_of_nonneg_left hvV (by positivity)
        have e2 : σ * t * V = δ / 2 := by rw [ht]; field_simp
        linarith
      have h := hsmall _ hy0 hyδ
      unfold liftF; rw [harg]
      rw [show t / μ * v = σ * t * v / (σ * μ) by field_simp, div_le_iff₀ (by positivity)]
      linarith [mul_comm (g (σ * t * v)) (σ * μ)]
    have hsum : lo k = 1 / n * ∑ z, tri z * castK p z k * (t / μ * (p * ψ z.1 + (1 - p) * ψ z.2)) := by
      have e1 : 1 / n * ∑ z, tri z * castK p z k * (t / μ * (p * ψ z.1 + (1 - p) * ψ z.2)) =
          t / μ * (1 / n * ∑ z, tri z * castK p z k * (p * ψ z.1 + (1 - p) * ψ z.2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [e1, ← latA_apply_cast, heig.2 k]
      simp only [hlodef]; field_simp
    rw [hsum]
    unfold surfMap
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (hstep z) (mul_nonneg (tri_nonneg z) (castK_nonneg hp0.le hp1.le z k))
  -- the super-solution
  set G := sSup (Set.range g)
  have hGle : ∀ y, g y ≤ G := fun y => le_csSup hg.bdd ⟨y, rfl⟩
  have hG0 : 0 ≤ G := by have := hGle 0; rw [hg.zero] at this; exact this
  set hi : Fin n → ℝ := fun k => G * ObeliskV1.ArrivalProfile.sharpDensity p (mid n k)
  have hhi : surfMap n p σ g hi ≤ hi := fun k => surfMap_le hn hp0.le hp1.le hGle hi k
  have hle : lo ≤ hi := fun k => (hlo_sub k).trans (surfMap_le hn hp0.le hp1.le hGle lo k)
  obtain ⟨φ', hgood', hlo', -, hfix'⟩ := exists_fixed_good (surfMap n p σ g)
    (surfMap_monotone hp0.le hp1.le hσ.le hg.mono) Good hclos lo hi
    (fun f hf hgf => hpres f (fun k => (hlo0 k).le.trans (hf k)) hgf) (hψ μ hμm t ht0) hlo_sub hhi hle
  have hφ'pos : ∀ k, 0 < φ' k := fun k => lt_of_lt_of_le (hlo0 k) (hlo' k)
  have hlift_pos : ∀ z, 0 < liftF p σ g φ' z := fun z => by
    unfold liftF
    refine hg.pos (mul_pos hσ ?_)
    have := mul_pos hp0 (hφ'pos z.1); have := mul_nonneg (sub_nonneg.mpr hp1.le) (hφ'pos z.2).le
    linarith
  set e' : ConeSwitch.Place n → ℝ := fun x => liftF p σ g φ' x.1
  have he'fix := lift_fixed (p := p) (σ := σ) (g := g) hfix'
  have he'ne : e' ≠ 0 := fun h => by
    have := congrFun h (hub hn ⟨0, hn⟩)
    have := hlift_pos (hub hn ⟨0, hn⟩).1
    simp only [e', Pi.zero_apply] at *; linarith
  have hT : ∀ x y, 0 ≤ placeT (coneK (n := n) p) coneA (1 / n) σ x y := fun x y =>
    mul_nonneg (loopM_nonneg _ (fun z k => by unfold coneK; exact castK_nonneg hp0.le hp1.le z.1 k) _ _
      (fun _ => by positivity) (fun _ => hσ.le) x y) (coneA_pos y).le
  have heq : e = e' := state_unique _ hT 0 (fun _ => le_rfl) hg (cone_irreducible hn hp0 hp1 hσ)
    (fun x => Or.inl ⟨x, self_link_pos hp0 hp1 (fun _ => 1 / n) (fun _ => by positivity) coneA
      coneA_pos hσ x⟩) e e' he (fun x => (hlift_pos x.1).le) hne he'ne hfix he'fix
  have harr : arr n p e = φ' := by
    funext k; rw [heq, arr_lift, hfix']
  rw [harr]
  exact ⟨hgood', hφ'pos, hfix', hlift_pos⟩

theorem surfMap_mono_of {p σ : ℝ} (hp : 1/2 ≤ p) (h1 : p ≤ 1) (hσ : 0 ≤ σ) {g : ℝ → ℝ}
    (hg : Monotone g) (hg0 : ∀ y, 0 ≤ y → 0 ≤ g y) {φ : Fin n → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφ : Monotone φ) : Monotone (surfMap n p σ g φ) := by
  intro k l hkl
  rcases hkl.lt_or_eq with h | h
  · have := surf_gap_mono hp h1 hσ hg hg0 hφ0 hφ h
    have hn' : (0:ℝ) < n := by have := l.isLt; exact_mod_cast (by omega : 0 < n)
    have : 0 ≤ (1 / n) * ((2 * p - 1) / 2 * liftF p σ g φ (k, k)) := by
      have : 0 ≤ liftF p σ g φ (k, k) := hg0 _ (mul_nonneg hσ (by
        have := hφ0 k; have : 0 ≤ 1 - p := by linarith
        positivity))
      have : 0 ≤ 2 * p - 1 := by linarith
      positivity
    linarith
  · rw [h]

theorem surfMap_anti_of {p σ : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 1/2) (hσ : 0 ≤ σ) {g : ℝ → ℝ}
    (hg : Monotone g) (hg0 : ∀ y, 0 ≤ y → 0 ≤ g y) {φ : Fin n → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφ : Antitone φ) : Antitone (surfMap n p σ g φ) := by
  intro k l hkl
  rcases hkl.lt_or_eq with h | h
  · have := surf_gap_anti h0 hp hσ hg hg0 hφ0 hφ h
    have hn' : (0:ℝ) < n := by have := l.isLt; exact_mod_cast (by omega : 0 < n)
    have : 0 ≤ (1 / n) * ((1 - 2 * p) / 2 * liftF p σ g φ (k, k)) := by
      have : 0 ≤ liftF p σ g φ (k, k) := hg0 _ (mul_nonneg hσ (by
        have := hφ0 k; have : 0 ≤ 1 - p := by linarith
        positivity))
      have : 0 ≤ 1 - 2 * p := by linarith
      positivity
    linarith
  · rw [h]

/-- **Statement 5, more going down.** For `1/2 < p < 1`, `σ > 0`, any response in C-044's class,
at every gain above the switch: what the lit state sends to the surface per unit length rises
strictly from A toward the rim. -/
theorem lit_arrivals_mono (hn : 0 < n) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x)
    (hne : e ≠ 0) (hfix : loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e) :
    StrictMono (arr n p e) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hmono, hpos, hfixS, hlift⟩ := lit_arrivals_good hn hp0 hp1 hσ hg Monotone
    (fun S hS hb h => monotone_sSup S hS hb h)
    (fun f hf hm => surfMap_mono_of hp.le hp1.le hσ.le hg.mono (fun _ hy => hg.nonneg hy) hf hm)
    (fun μ hμ t ht => fun a b h => mul_le_mul_of_nonneg_left
      ((lattice_pattern_strictMono hn hp hμ).monotone h) ht.le)
    e he hne hfix
  intro k l hkl
  have h := surf_gap_mono hp.le hp1.le hσ.le hg.mono (fun _ hy => hg.nonneg hy)
    (fun k => (hpos k).le) hmono hkl
  rw [hfixS] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : 0 < (1 / n) * ((2 * p - 1) / 2 * liftF p σ g (arr n p e) (k, k)) := by
    have := hlift (k, k); have : 0 < 2 * p - 1 := by linarith
    positivity
  linarith

/-- **Statement 5, more going across.** For `0 < p < 1/2`: the lit state's arrivals per unit
length rise strictly toward A, at every gain above the switch. -/
theorem lit_arrivals_anti (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp : p < 1/2) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x)
    (hne : e ≠ 0) (hfix : loopMap (placeT (coneK (n := n) p) coneA (1 / n) σ) 0 g e = e) :
    StrictAnti (arr n p e) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨hanti, hpos, hfixS, hlift⟩ := lit_arrivals_good hn hp0 hp1 hσ hg Antitone
    (fun S hS hb h => antitone_sSup S hS hb h)
    (fun f hf hm => surfMap_anti_of hp0.le hp.le hσ.le hg.mono (fun _ hy => hg.nonneg hy) hf hm)
    (fun μ hμ t ht => fun a b h => mul_le_mul_of_nonneg_left
      ((lattice_pattern_strictAnti hn hp hμ).antitone h) ht.le)
    e he hne hfix
  intro k l hkl
  have h := surf_gap_anti hp0.le hp.le hσ.le hg.mono (fun _ hy => hg.nonneg hy)
    (fun k => (hpos k).le) hanti hkl
  rw [hfixS] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : 0 < (1 / n) * ((1 - 2 * p) / 2 * liftF p σ g (arr n p e) (k, k)) := by
    have := hlift (k, k); have : 0 < 1 - 2 * p := by linarith
    positivity
  linarith

end

end ObeliskV1.ConeLitState
