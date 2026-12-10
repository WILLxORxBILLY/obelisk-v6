import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/SurfaceBook.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The book behind a surface rule: what arrives at the cone's surface, what goes back, what goes in

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-11),
**tracker #158** (`records/runs/20261111-surface-rule-change/`). In the build root since 2026-11-13
(imported by `Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build`
builds it, as does `lake build ObeliskV1.SurfaceBook`; axioms in `check/SurfaceBookAxioms.lean`. This module
imports Mathlib only and uses no declaration of any other Obelisk module, so it rests on none of
the bases since ruled out (W-085 to W-087, W-090 to W-092). Nothing here is theory text.

## What is Will's (a statement, not a ruling; ledger `dec-20261111-d4e1903d-l1133`)

[the owner's words; kept in the source repository]

His sentence speaks of the surface only. Everything below that books anything other than the
surface is the agent's.

## What is the agent's (every definition here)

The accounting of the physics session's package `p01-surface-rule` (pinned copy under
`records/runs/20261111-surface-rule-change/input/handover/swarm/p01-surface-rule/`), written as
plain finite sums with no geometry at all:

* `X` is a finite set of places outside the cone, each holding an amount `u x` (a real number).
* `S` is a finite set of patches of the cone's surface, each with a store `σ s` beneath it (a real
  number). The store is the agent's stand-in for [the owner's words; kept in the source repository] under a patch: one
  number, booked in the same unit as what arrives. No measure of the inside's structure is
  approved; this is a bookkeeping device only, and it says nothing about what the inside holds.
* At one moment (`Book`): `cast x` leaves place `x`; a share `inShare x s` of it arrives at patch
  `s`; at the patch an amount `back s` is sent back and an amount `taken s` is taken in; the inside
  sends out `own s` of its own through the patch, paid from the store; a share `outShare s x` of
  what leaves the patch reaches place `x`; `supply x` comes in from outside the whole book;
  `lossPlace x` and `lossStore s` are dissipated.
* The rates: place `x` changes by `supply − cast + returned − lossPlace`; the store at `s` changes
  by `taken − own − lossStore`.

The surface line is `back s + taken s = arriving s` at every patch (`SurfaceLine`). The share form
[the owner's words; kept in the source repository] is another assistant's form, not Will's; here it is one case of the
surface line (`surfaceLine_of_share`), never assumed.

## Results (plain words)

1. **What is taken in is what changes the store** (`store_changes_by_taken`): at a patch where
   the inside sends nothing out and nothing is dissipated, the store changes at exactly what
   arrives minus what is sent back.
2. **The book balances exactly** (`book_balance`): if the surface line holds at every patch, the
   rate of change of everything held (places and stores together) is the supply minus the losses.
   No budget is used for this identity; the budgets only make the losses non-negative.
3. **The losses are non-negative** (`losses_nonneg`) when the medium delivers no more than was
   cast **in both directions** (inward: the shares from each place sum to at most one; outward:
   the shares from each patch sum to at most one), casts, dissipations and what leaves each patch
   are non-negative. So the rate is at most the supply (`rate_le_supply`).
4. **Over time** (`Run`): a closed run never gains (`closed_never_gains`), and each place and each
   store stays at or below the starting total when every amount is non-negative
   (`closed_each_le_start`); a supplied run grows at most by its supply
   (`supplied_le_start_add`); a bound for all time follows if the losses keep up with the supply
   whenever the total is at or above some level (`bound_for_all_time`), and in particular if the
   losses are at least a fixed fraction of the total (`bound_for_all_time_of_fraction`). A
   concrete sufficient form, the physics session's, is `loss_ge_fraction`.
5. **The surface line alone bounds nothing** (`surface_line_alone_bounds_nothing`): an explicit run
   with one place and one patch obeys the surface line (99 parts in 100 sent back), has no supply,
   keeps every amount non-negative, and grows without bound, because its medium delivers one and a
   half times what is cast.

Non-negativity of the amounts along a run is a **hypothesis** here wherever it is used; the
physics session cites from memory a standard result that gives it; that result is not proved here.

## Note after review (comment only, 2026-11-11, tracker #158; `review.md` finding 6)

The accounting is conservative **by construction**: `lostIn` and `lostOut` are defined as exactly
what the medium does not deliver, and the rates debit the cast from the place and the inside's
output from the store, so `book_balance` is these definitions summed together with the surface
line; `closed_never_gains` follows from hypotheses (`MediumBudget`, `FlowsNonneg`, `SurfaceLine`)
that jointly say no part of the book creates energy, and its remaining content is the derivative
argument. Will's sentence supplies only the surface clause. Encoding choices his sentence does not
make, each the agents':
* one store per patch, so a change of [the owner's words; kept in the source repository] is booked locally under a patch;
* no exchange between patches inside the cone;
* nothing passes through the surface and nothing is lost at the surface itself;
* the inside has an output of its own (`own`), and it leaves only through the surface patches;
* the shares `inShare`, `outShare` are not constrained to be non-negative (only their sums are
  bounded), and `FlowsNonneg` constrains `back s + own s`, not `back` or `taken` separately, so a
  negative `taken` is not excluded. No theorem here needs these constraints; the field
  descriptions above ([the owner's words; kept in the source repository]) should not be read as saying shares lie between 0 and 1.
-/

namespace ObeliskV1.SurfaceBook

open Finset

noncomputable section

/-- ADDED candidate encoding, adopts nothing. One moment's book: places `X`, patches `S`.
Hypothesis it serves: the account of Will's surface sentence closes into one whole-system book.
Test: in a run whose supply is metered, the total never exceeds the start plus the supply
(`supplied_le_start_add`). -/
structure Book (X S : Type*) where
  /-- Share of place `x`'s cast that arrives at patch `s`. -/
  inShare : X → S → ℝ
  /-- Share of what leaves patch `s` that reaches place `x`. -/
  outShare : S → X → ℝ
  /-- What place `x` casts. -/
  cast : X → ℝ
  /-- What patch `s` sends back. -/
  back : S → ℝ
  /-- What patch `s` takes in. -/
  taken : S → ℝ
  /-- What the inside sends out of its own through patch `s`, paid from the store there. -/
  own : S → ℝ
  /-- What comes in to place `x` from outside the whole book. -/
  supply : X → ℝ
  /-- What is dissipated at place `x`. -/
  lossPlace : X → ℝ
  /-- What is dissipated from the store under patch `s`. -/
  lossStore : S → ℝ

namespace Book

variable {X S : Type*} [Fintype X] [Fintype S] (B : Book X S)

/-- What arrives at patch `s`. -/
def arriving (s : S) : ℝ := ∑ x, B.inShare x s * B.cast x

/-- What reaches place `x` back from the surface (sent back plus the inside's own output). -/
def returned (x : X) : ℝ := ∑ s, B.outShare s x * (B.back s + B.own s)

/-- Rate of change of what place `x` holds: casting is debited from the place. -/
def placeRate (x : X) : ℝ := B.supply x - B.cast x + B.returned x - B.lossPlace x

/-- Rate of change of the store under patch `s`: the inside's own output is paid from it. -/
def storeRate (s : S) : ℝ := B.taken s - B.own s - B.lossStore s

/-- Lost in the medium on the way in. -/
def lostIn : ℝ := ∑ x, (1 - ∑ s, B.inShare x s) * B.cast x

/-- Lost in the medium on the way out. -/
def lostOut : ℝ := ∑ s, (1 - ∑ x, B.outShare s x) * (B.back s + B.own s)

/-- All losses: the medium both ways and dissipation at places and stores. -/
def losses : ℝ := B.lostIn + B.lostOut + ∑ x, B.lossPlace x + ∑ s, B.lossStore s

/-- All supply. -/
def totalSupply : ℝ := ∑ x, B.supply x

/-- The rate of change of everything held. -/
def totalRate : ℝ := ∑ x, B.placeRate x + ∑ s, B.storeRate s

/-- The surface line: at every patch, what is sent back plus what is taken in is what arrives. -/
def SurfaceLine : Prop := ∀ s, B.back s + B.taken s = B.arriving s

/-- The medium delivers no more than was cast, in both directions. -/
def MediumBudget : Prop :=
  (∀ x, ∑ s, B.inShare x s ≤ 1) ∧ (∀ s, ∑ x, B.outShare s x ≤ 1)

/-- Casts, what leaves each patch, and dissipations are non-negative. -/
def FlowsNonneg : Prop :=
  (∀ x, 0 ≤ B.cast x) ∧ (∀ s, 0 ≤ B.back s + B.own s) ∧ (∀ x, 0 ≤ B.lossPlace x) ∧
    (∀ s, 0 ≤ B.lossStore s)

omit [Fintype X] [Fintype S] in
/-- The share form (another assistant's, not Will's) is one case of the surface line: with a
share `ρ` between 0 and 1 sent back, the rest is taken in, and both parts are non-negative. -/
theorem surfaceLine_of_share (ρ I : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hI : 0 ≤ I) :
    ρ * I + (1 - ρ) * I = I ∧ 0 ≤ ρ * I ∧ 0 ≤ (1 - ρ) * I :=
  ⟨by ring, mul_nonneg h0 hI, mul_nonneg (by linarith) hI⟩

theorem lostIn_eq : B.lostIn = ∑ x, B.cast x - ∑ s, B.arriving s := by
  unfold lostIn arriving
  rw [Finset.sum_comm (f := fun s x => B.inShare x s * B.cast x)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_mul, one_mul, Finset.sum_mul]

theorem lostOut_eq :
    B.lostOut = ∑ s, (B.back s + B.own s) - ∑ x, B.returned x := by
  unfold lostOut returned
  rw [Finset.sum_comm (f := fun x s => B.outShare s x * (B.back s + B.own s))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sub_mul, one_mul, Finset.sum_mul]

/-- **The book balances.** If the surface line holds at every patch, the rate of change of
everything held is exactly the supply minus the losses. No budget is needed for the identity. -/
theorem book_balance (h : B.SurfaceLine) : B.totalRate = B.totalSupply - B.losses := by
  have hA : ∑ s, B.taken s = ∑ s, B.arriving s - ∑ s, B.back s := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [add_comm]; exact h s
  have hRO : ∑ s, (B.back s + B.own s) = ∑ s, B.back s + ∑ s, B.own s :=
    Finset.sum_add_distrib
  unfold totalRate totalSupply losses placeRate storeRate
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [B.lostIn_eq, B.lostOut_eq, hA, hRO]
  ring

omit [Fintype S] in
/-- **What is taken in is what changes the store.** Under the surface line, at a patch where the
inside sends nothing out of its own and nothing is dissipated from the store, the store changes at
exactly the rate of what arrives minus what is sent back. -/
theorem store_changes_by_taken (h : B.SurfaceLine) (s : S) (hown : B.own s = 0)
    (hloss : B.lossStore s = 0) : B.storeRate s = B.arriving s - B.back s := by
  unfold storeRate
  rw [hown, hloss, ← h s]
  ring

/-- **The losses are non-negative** under the medium budget both ways and non-negative flows. -/
theorem losses_nonneg (hM : B.MediumBudget) (hF : B.FlowsNonneg) : 0 ≤ B.losses := by
  obtain ⟨hin, hout⟩ := hM
  obtain ⟨hc, hro, hlp, hls⟩ := hF
  unfold losses lostIn lostOut
  have h1 : 0 ≤ ∑ x, (1 - ∑ s, B.inShare x s) * B.cast x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by linarith [hin x]) (hc x)
  have h2 : 0 ≤ ∑ s, (1 - ∑ x, B.outShare s x) * (B.back s + B.own s) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (by linarith [hout s]) (hro s)
  have h3 : 0 ≤ ∑ x, B.lossPlace x := Finset.sum_nonneg fun x _ => hlp x
  have h4 : 0 ≤ ∑ s, B.lossStore s := Finset.sum_nonneg fun s _ => hls s
  linarith

/-- Under the surface line, the budget and non-negative flows, the rate is at most the supply. -/
theorem rate_le_supply (h : B.SurfaceLine) (hM : B.MediumBudget) (hF : B.FlowsNonneg) :
    B.totalRate ≤ B.totalSupply := by
  rw [B.book_balance h]
  linarith [B.losses_nonneg hM hF]

/-- **A concrete sufficient form (the physics session's).** If every crossing of the medium loses
at least a fraction `λ` of what crosses (`Σ inShare ≤ 1 − λ`, `Σ outShare ≤ 1 − λ`), each place
casts at least `κ` times what it holds, the inside's output at each patch is at least `φ` times its
store, what is sent back is non-negative, and every amount and dissipation is non-negative, then
the losses are at least `λ · min κ φ` times everything held. -/
theorem loss_ge_fraction (u : X → ℝ) (σ : S → ℝ) (lam κ φ : ℝ) (hlam : 0 ≤ lam)
    (hκ : 0 ≤ κ) (hφ : 0 ≤ φ)
    (hin : ∀ x, ∑ s, B.inShare x s ≤ 1 - lam) (hout : ∀ s, ∑ x, B.outShare s x ≤ 1 - lam)
    (hcast : ∀ x, κ * u x ≤ B.cast x) (hown : ∀ s, φ * σ s ≤ B.own s)
    (hback : ∀ s, 0 ≤ B.back s) (hu : ∀ x, 0 ≤ u x) (hσ : ∀ s, 0 ≤ σ s)
    (hlp : ∀ x, 0 ≤ B.lossPlace x) (hls : ∀ s, 0 ≤ B.lossStore s) :
    lam * min κ φ * (∑ x, u x + ∑ s, σ s) ≤ B.losses := by
  have hcast0 : ∀ x, 0 ≤ B.cast x := fun x => le_trans (mul_nonneg hκ (hu x)) (hcast x)
  have hown0 : ∀ s, 0 ≤ B.own s := fun s => le_trans (mul_nonneg hφ (hσ s)) (hown s)
  have h1 : lam * κ * ∑ x, u x ≤ B.lostIn := by
    unfold lostIn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have : lam ≤ 1 - ∑ s, B.inShare x s := by linarith [hin x]
    calc lam * κ * u x = lam * (κ * u x) := by ring
      _ ≤ lam * B.cast x := mul_le_mul_of_nonneg_left (hcast x) hlam
      _ ≤ (1 - ∑ s, B.inShare x s) * B.cast x := mul_le_mul_of_nonneg_right this (hcast0 x)
  have h2 : lam * φ * ∑ s, σ s ≤ B.lostOut := by
    unfold lostOut
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have : lam ≤ 1 - ∑ x, B.outShare s x := by linarith [hout s]
    calc lam * φ * σ s = lam * (φ * σ s) := by ring
      _ ≤ lam * (B.back s + B.own s) :=
          mul_le_mul_of_nonneg_left (by linarith [hown s, hback s]) hlam
      _ ≤ (1 - ∑ x, B.outShare s x) * (B.back s + B.own s) :=
          mul_le_mul_of_nonneg_right this (by linarith [hown0 s, hback s])
  have h3 : 0 ≤ ∑ x, B.lossPlace x := Finset.sum_nonneg fun x _ => hlp x
  have h4 : 0 ≤ ∑ s, B.lossStore s := Finset.sum_nonneg fun s _ => hls s
  have hU : 0 ≤ ∑ x, u x := Finset.sum_nonneg fun x _ => hu x
  have hS : 0 ≤ ∑ s, σ s := Finset.sum_nonneg fun s _ => hσ s
  have hm1 : lam * min κ φ * ∑ x, u x ≤ lam * κ * ∑ x, u x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hlam) hU
  have hm2 : lam * min κ φ * ∑ s, σ s ≤ lam * φ * ∑ s, σ s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam) hS
  unfold losses
  nlinarith

end Book

/-- ADDED candidate encoding, adopts nothing. A run: a book at every time `t`, the amounts held at
places and in stores, and the statement that each amount changes at the rate its book gives.
Hypothesis and test as for `Book`. -/
structure Run (X S : Type*) [Fintype X] [Fintype S] where
  book : ℝ → Book X S
  u : ℝ → X → ℝ
  σ : ℝ → S → ℝ
  hu : ∀ t x, HasDerivAt (fun τ => u τ x) ((book t).placeRate x) t
  hσ : ∀ t s, HasDerivAt (fun τ => σ τ s) ((book t).storeRate s) t

namespace Run

variable {X S : Type*} [Fintype X] [Fintype S] (r : Run X S)

/-- Everything held at time `t`: all places and all stores. -/
def total (t : ℝ) : ℝ := ∑ x, r.u t x + ∑ s, r.σ t s

theorem hasDerivAt_total (t : ℝ) : HasDerivAt r.total (r.book t).totalRate t := by
  have h1 : HasDerivAt (fun τ => ∑ x, r.u τ x) (∑ x, (r.book t).placeRate x) t :=
    HasDerivAt.fun_sum fun x _ => r.hu t x
  have h2 : HasDerivAt (fun τ => ∑ s, r.σ τ s) (∑ s, (r.book t).storeRate s) t :=
    HasDerivAt.fun_sum fun s _ => r.hσ t s
  exact h1.add h2

/-- Under the surface line at all times, the total changes at exactly supply minus losses. -/
theorem total_rate (hS : ∀ t, (r.book t).SurfaceLine) (t : ℝ) :
    HasDerivAt r.total ((r.book t).totalSupply - (r.book t).losses) t := by
  rw [← (r.book t).book_balance (hS t)]
  exact r.hasDerivAt_total t

theorem differentiable_total : Differentiable ℝ r.total :=
  fun t => (r.hasDerivAt_total t).differentiableAt

/-- **A closed run never gains**: with no supply, the surface line, the medium budget and
non-negative flows at all times, the total never rises. -/
theorem closed_never_gains (hS : ∀ t, (r.book t).SurfaceLine)
    (hM : ∀ t, (r.book t).MediumBudget) (hF : ∀ t, (r.book t).FlowsNonneg)
    (hP : ∀ t, (r.book t).totalSupply = 0) : Antitone r.total := by
  refine antitone_of_deriv_nonpos r.differentiable_total fun t => ?_
  rw [(r.total_rate hS t).deriv, hP t]
  linarith [(r.book t).losses_nonneg (hM t) (hF t)]

/-- In a closed run with every amount non-negative (a hypothesis here), each place and each store
holds at most the starting total at every later time. -/
theorem closed_each_le_start (hS : ∀ t, (r.book t).SurfaceLine)
    (hM : ∀ t, (r.book t).MediumBudget) (hF : ∀ t, (r.book t).FlowsNonneg)
    (hP : ∀ t, (r.book t).totalSupply = 0) (hu0 : ∀ t x, 0 ≤ r.u t x)
    (hσ0 : ∀ t s, 0 ≤ r.σ t s) (t : ℝ) (ht : 0 ≤ t) :
    (∀ x, r.u t x ≤ r.total 0) ∧ (∀ s, r.σ t s ≤ r.total 0) := by
  have hmono := r.closed_never_gains hS hM hF hP ht
  have hU : 0 ≤ ∑ x, r.u t x := Finset.sum_nonneg fun x _ => hu0 t x
  have hSg : 0 ≤ ∑ s, r.σ t s := Finset.sum_nonneg fun s _ => hσ0 t s
  refine ⟨fun x => ?_, fun s => ?_⟩
  · have : r.u t x ≤ ∑ y, r.u t y :=
      Finset.single_le_sum (fun y _ => hu0 t y) (Finset.mem_univ x)
    unfold total at hmono ⊢
    linarith
  · have : r.σ t s ≤ ∑ q, r.σ t q :=
      Finset.single_le_sum (fun q _ => hσ0 t q) (Finset.mem_univ s)
    unfold total at hmono ⊢
    linarith

/-- **A supplied run grows at most by its supply**: if the supply never exceeds `Pbar`, then at
every time `t ≥ 0` the total is at most the start plus `Pbar · t`. -/
theorem supplied_le_start_add (hS : ∀ t, (r.book t).SurfaceLine)
    (hM : ∀ t, (r.book t).MediumBudget) (hF : ∀ t, (r.book t).FlowsNonneg) (Pbar : ℝ)
    (hP : ∀ t, (r.book t).totalSupply ≤ Pbar) (t : ℝ) (ht : 0 ≤ t) :
    r.total t ≤ r.total 0 + Pbar * t := by
  have hg : ∀ τ, HasDerivAt (fun τ => r.total τ - Pbar * τ)
      ((r.book τ).totalSupply - (r.book τ).losses - Pbar) τ := by
    intro τ
    have h := (r.total_rate hS τ).sub ((hasDerivAt_id τ).const_mul Pbar)
    simp only [mul_one] at h
    exact h
  have hanti : Antitone (fun τ => r.total τ - Pbar * τ) := by
    refine antitone_of_deriv_nonpos (fun τ => (hg τ).differentiableAt) fun τ => ?_
    rw [(hg τ).deriv]
    linarith [(r.book τ).losses_nonneg (hM τ) (hF τ), hP τ]
  have := hanti ht
  simp only [mul_zero, sub_zero] at this
  linarith

/-- **A bound for all time.** If, whenever the total is at or above a level `E₁`, the losses at
least match the supply, then the total never exceeds the larger of its start and `E₁`, at every
time `t ≥ 0`. (This is the physics session's checker's weaker form; it is sufficient, not shown
necessary.) -/
theorem bound_for_all_time (hS : ∀ t, (r.book t).SurfaceLine) (E₁ : ℝ)
    (hkeep : ∀ t, E₁ ≤ r.total t → (r.book t).totalSupply ≤ (r.book t).losses)
    (t : ℝ) (ht : 0 ≤ t) : r.total t ≤ max (r.total 0) E₁ := by
  set M := max (r.total 0) E₁
  -- for every ε > 0, the total stays below M + ε (1 + τ) on [0, t]
  have key : ∀ ε > 0, r.total t ≤ M + ε * (1 + t) := by
    intro ε hε
    have hfence := image_le_of_deriv_right_lt_deriv_boundary
      (f := r.total) (f' := fun τ => (r.book τ).totalSupply - (r.book τ).losses)
      (a := 0) (b := t) (B := fun τ => M + ε * (1 + τ)) (B' := fun _ => ε)
      (r.differentiable_total.continuous.continuousOn)
      (fun τ _ => (r.total_rate hS τ).hasDerivWithinAt)
      (by simp only [add_zero, mul_one]; linarith [le_max_left (r.total 0) E₁])
      (fun τ => by
        have := ((hasDerivAt_id τ).const_add 1).const_mul ε
        simpa using this.const_add M)
      (fun τ hτ heq => by
        have hτ0 : 0 ≤ τ := hτ.1
        have hpos : 0 < ε * (1 + τ) := mul_pos hε (by linarith)
        have hge : E₁ ≤ r.total τ := by
          rw [heq]; linarith [le_max_right (r.total 0) E₁]
        have := hkeep τ hge
        show (r.book τ).totalSupply - (r.book τ).losses < ε
        linarith)
    exact hfence ⟨ht, le_rfl⟩
  by_contra hlt
  push Not at hlt
  have hpos : 0 < r.total t - M := by linarith
  have h1t : 0 < 1 + t := by linarith
  have := key ((r.total t - M) / (2 * (1 + t))) (by positivity)
  have hcalc : (r.total t - M) / (2 * (1 + t)) * (1 + t) = (r.total t - M) / 2 := by
    field_simp
  rw [hcalc] at this
  linarith

/-- **A bound for all time, fraction form.** If the supply never exceeds `Pbar` and the losses
are always at least `δ > 0` times the total, the total never exceeds the larger of its start and
`Pbar / δ`. -/
theorem bound_for_all_time_of_fraction (hS : ∀ t, (r.book t).SurfaceLine) (Pbar δ : ℝ)
    (hδ : 0 < δ) (hP : ∀ t, (r.book t).totalSupply ≤ Pbar)
    (hL : ∀ t, δ * r.total t ≤ (r.book t).losses) (t : ℝ) (ht : 0 ≤ t) :
    r.total t ≤ max (r.total 0) (Pbar / δ) := by
  refine r.bound_for_all_time hS (Pbar / δ) (fun τ hτ => ?_) t ht
  have h1 : Pbar ≤ δ * r.total τ := by
    rw [div_le_iff₀ hδ] at hτ; linarith
  linarith [hP τ, hL τ]

end Run

/-! ## The surface line alone bounds nothing -/

/-- The witness book: one place, one patch; the medium carries one and a half times what is cast
to the patch; 99 parts in 100 are sent back, 1 in 100 taken in; all of what leaves the patch
returns; nothing is supplied, dissipated, or sent out by the inside. -/
def witnessBook (v : ℝ) : Book Unit Unit where
  inShare := fun _ _ => 3 / 2
  outShare := fun _ _ => 1
  cast := fun _ => v
  back := fun _ => 99 / 100 * (3 / 2 * v)
  taken := fun _ => 1 / 100 * (3 / 2 * v)
  own := fun _ => 0
  supply := fun _ => 0
  lossPlace := fun _ => 0
  lossStore := fun _ => 0

/-- The witness growth rate: `3/2 · 99/100 − 1 = 97/200`. -/
def witnessRate : ℝ := 97 / 200

/-- The witness run: the place holds `exp (97/200 · t)`, the store `3/97 · exp (97/200 · t)`. -/
def witnessRun : Run Unit Unit where
  book := fun t => witnessBook (Real.exp (witnessRate * t))
  u := fun t _ => Real.exp (witnessRate * t)
  σ := fun t _ => 3 / 97 * Real.exp (witnessRate * t)
  hu := by
    intro t x
    have h := ((hasDerivAt_id t).const_mul witnessRate).exp
    refine h.congr_deriv ?_
    simp only [witnessBook, Book.placeRate, Book.returned, Finset.univ_unique,
      Finset.sum_singleton, id, mul_one]
    rw [show witnessRate = 97 / 200 from rfl]
    ring
  hσ := by
    intro t s
    have h := ((hasDerivAt_id t).const_mul witnessRate).exp.const_mul (3 / 97)
    refine h.congr_deriv ?_
    simp only [witnessBook, Book.storeRate, id, mul_one]
    rw [show witnessRate = 97 / 200 from rfl]
    ring

/-- **The surface line alone bounds nothing.** There is a run in which, at every time, the surface
line holds with a share between 0 and 1 sent back (99 in 100), nothing is supplied, the casts,
what leaves the patch and the dissipations are non-negative, every amount is non-negative, and
yet the total exceeds every bound. What fails is the medium budget: the medium delivers one and a
half times what is cast. -/
theorem surface_line_alone_bounds_nothing :
    ∃ r : Run Unit Unit,
      (∀ t, (r.book t).SurfaceLine) ∧
      (∀ t s, (r.book t).back s = 99 / 100 * (r.book t).arriving s ∧
        (r.book t).taken s = (1 - 99 / 100) * (r.book t).arriving s) ∧
      (∀ t, (r.book t).totalSupply = 0) ∧
      (∀ t, (r.book t).FlowsNonneg) ∧
      (∀ t x, 0 ≤ r.u t x) ∧ (∀ t s, 0 ≤ r.σ t s) ∧
      (∀ t, ¬ (r.book t).MediumBudget) ∧
      (∀ M : ℝ, ∃ t, 0 ≤ t ∧ M < r.total t) := by
  refine ⟨witnessRun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s
    simp only [witnessRun, witnessBook, Book.arriving, Finset.univ_unique, Finset.sum_singleton]
    ring
  · intro t s
    simp only [witnessRun, witnessBook, Book.arriving, Finset.univ_unique, Finset.sum_singleton]
    refine ⟨?_, ?_⟩
    · trivial
    · ring
  · intro t
    simp [witnessRun, witnessBook, Book.totalSupply]
  · intro t
    refine ⟨fun _ => (Real.exp_pos _).le, fun _ => ?_, fun _ => le_rfl, fun _ => le_rfl⟩
    simp only [witnessRun, witnessBook]
    have := Real.exp_pos (witnessRate * t)
    positivity
  · intro t x
    exact (Real.exp_pos _).le
  · intro t s
    simp only [witnessRun]
    have := Real.exp_pos (witnessRate * t)
    positivity
  · intro t ⟨hin, _⟩
    have := hin ()
    simp [witnessRun, witnessBook] at this
    norm_num at this
  · intro M
    refine ⟨200 / 97 * |M|, by positivity, ?_⟩
    have hexp := Real.add_one_le_exp (witnessRate * (200 / 97 * |M|))
    have hrate : witnessRate * (200 / 97 * |M|) = |M| := by
      unfold witnessRate; ring
    rw [hrate] at hexp
    have hσ : 0 ≤ 3 / 97 * Real.exp |M| := by positivity
    have hM : M ≤ |M| := le_abs_self M
    simp only [Run.total, witnessRun, Finset.univ_unique, Finset.sum_singleton, hrate]
    linarith

end

end ObeliskV1.SurfaceBook
