import Mathlib
import ObeliskV6.Analysis.V1.ReplyCount

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ReplyConservation.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Which reply conserves what the cone reflects, and the threshold under it
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the head session `b7231f99`, 2026-11-13),
**tracker #211**, workstream R. Brief and results: `records/runs/20261113-reply-conservation/brief.md`,
`records/runs/20261113-reply-conservation/RESULTS.md`. Written outside the build root; in it since
2026-11-13 (brought in by `Obelisk.lean` as a module the trunk uses, tracker #211, workstream P4):
`lake build` builds it, as does `lake build ObeliskV1.ReplyConservation`; axioms in
`check/ReplyConservationAxioms.lean`. It uses `Obelisk.ReplyCount`
(C-070: `sharedT`, `K_zero_of_feed`, `reach_nonneg`, `sharedT_right`, `sharedT_nonneg`,
`shared_no_switch_of`, `le_sum_rho`) and, through it, `Obelisk.AnyMedium` (C-067: `reach`,
`Lossless`, `coneK_lossless`, `coneK_nonneg`), `Obelisk.SurfaceLoop` (C-044: `loopM`, `loopMap`,
`Response`), `Obelisk.ConeSwitch` (C-057: `Place`, `tri`, `castK`, `coneK`, `mid`, `row_sum`,
`sum_place`), `Obelisk.RoundTheAxis` (C-059: `vol`, `volP`, `area`, `wA`, `axisT`, `hq`,
`col_mid`, `lastCell`), `Obelisk.WholeSystem` (C-052: `System`, `Patch`, `gfpBox_spec`),
`Obelisk.WholeSystemRuns` (`famPatch`, `famPatch_restStore`, `answer_mono`), `Obelisk.CoupledMemory`
(`answer`) and `Obelisk.RecordSharpenings` (`answer_response`). It changes none of them.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding and
every theorem a research consequence with proof status only. The brief reads Will's open
conjecture of the surface (W-095, [the owner's words; kept in the source repository]) as a
bookkeeping requirement on the reply: what the places hear back, weighted as the places are
weighted, adds up to what the patches send back. That reading is the brief's, not Will's, and
nothing here integrates the conjecture into the theory. Nothing here is read as, or measures,
activation. No meaning is proposed for any held item (the 45° angle, A, the density line,
[the owner's words; kept in the source repository], the room left around the cone). No law is chosen; the store law
(C-045's family) and the answer law (C-049's `γ b / (1 + b)`) are unapproved laws used as
hypotheses. No definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **Conservation identity, any finite medium** (`arrive`, `heard`, `hearing`, `total_heard`). If cell `k` sends back `R k` and
  place `x` hears `K x k · w k · R k` of it, the place-weighted total heard is
  `Σ_k (w k · feed k) · R k`, where the feed of `k` is `Σ_x a x · K x k`. Nothing is assumed.
* **Among replies split in proportion to each place's link, one weight per band, the shared-out reply is the only one that conserves** (`conserves_iff`, `arrive_zero_of_feed`,
  `conserves_fed_iff`, `replyOf`, `onePlace`, `arrive_onePlace`, `conserves_of_fed`,
  `conserves_sent_iff`, `sharedW`, `shared_hearing`, `shared_conserves`, `shared_only`; the round
  trips in these terms: `replyT`, `sharedT_eq_replyT`, `replyT_apply`, `replyT_total`). The total heard equals the total sent
  back for every reply exactly when `w k · feed k = 1` at every cell; for every reply that is zero
  at the cells nobody feeds, and equally for every reply produced by a sending from one place with
  any share profile, exactly when `w k = 1 / feed k` at every fed cell: the shared-out weight.
* **The bookkeeping** (`sent_eq_arrive`, `balance`, `balance_shared`). With a lossless medium what
  the places send equals what reaches the cells; that splits into what the places hear, what the
  cells keep (`(1 − share) ·` arrival), and an imbalance `Σ_k (1 − w k · feed k) · share · arrival`
  that is zero for every sending under the shared-out reply.
* **Round the axis** (`reach_axis`, `reachE_pos`, `axis_fed`, `surf_hearing`, `surf_hearing_half`,
  `surf_hearing_A`, `surf_hearing_rim`, `surf_hearing_rim_lt`, `surf_hearing_anti`,
  `surf_hearing_ge_half`, `surf_hearing_ge`, `surf_not_const`, `surf_const_two`, `full_hearing`,
  `full_hearing_lt`, `full_level_iff`). On C-059's lattice every cell is fed, and the feed of cell
  `k` is `(p q² + (1 − p)(n² − q² − 1/4)/2)/n³` with `q = k + 1/2`. Per unit of surface the factor
  by which a cell's reply is heard is that over `q/n²`: at an even split `(q² + n² − 1/4)/(4 n q)`,
  exactly `n/2` at the cell nearest A and `1/2` at the rim, strictly falling between, never below
  `1/2`; at every split at least `min(p, 1 − p)/2`, the cell nearest A at
  `(1 − p) n + (2p − 1)/(2n)`, and the rim cell at `p + (1 − 2p)/(2n) ≤ 1 − 1/(2n) < 1`; at every
  split the factor is not the same at every cell once there are three cells (with two cells it is
  the same, `5/8`, exactly at `p = 3/4`). Heard in full the factor is the feed itself,
  `((3p − 1) q² + (1 − p)(n² − 1/4))/(2n³)`, less than `1/n`, the same at every cell exactly when
  `p = 1/3`.
* **The head's test round the axis** (`diag`, `coneK_diag`, `one_place_heard`,
  `axis_conserves_iff`, `axis_shared_conserves`, `axis_surface_fails`, `axis_full_fails`,
  `axisT_eq_replyT`). A sending of one unit from one place, every share one, is heard at the
  mixture `Σ_k coneK p y k · factor k` of what it sends; every such sending is heard in full measure
  exactly when every cell's factor is one. Shared out passes on every lattice at every split; per
  unit of surface (C-059's `axisT`) and heard in full fail on every lattice at every split.
* **Threshold at least one under the shared-out reply, any store** (`shared_rest_silent`,
  `countSys`, `countSys_arrivals`, `countSys_sendMap`, `countSys_fixed_nonneg`, `count_no_lit`,
  `axis_count_no_lit`). With the reply shared out, any resting share profile between zero and one
  (any C-052 patch at each cell, any positive way of counting what arrives) and any answer of
  C-044's class with slope at most one, the only resting state is silence: on any lossless medium,
  and round the axis on every lattice at every split.
* **An upper bound for the store counting per unit of surface** (`densSys`, `famPatch_restShare`,
  `dens_arrivals_level`, `dens_level_up`, `dens_lit`, `dens_lit_atRest`, `dens_lit_half`,
  `dens_lit_any`, `surf_hearing_one`, `dens_one_sharp`). With the family patch counting arrivals per
  unit of surface and the reply shared out, if every cell's factor is at least `m > 0` then for
  every gain `γ ≥ 1 + 2√(λ/(κ m))` there is a resting state of the whole system (stores included) in
  which every place sends at least `√(λ/(κ m))`. At an even split `m = 1/2` on every lattice, so
  `γ ≥ 1 + 2√(2λ/κ)` suffices on every lattice; at any split `0 < p < 1`, `m = min(p, 1 − p)/2`.
  The even-split bound cannot be lowered for every lattice at once: on the one-cell lattice, at
  every split, silence is the only resting state below it.
* **A lower bound on each lattice for the same store** (`surf_hearing_le_half`, `dens_no_lit`,
  `dens_no_lit_half`). If every cell's factor is at most `M`, silence is the only resting state
  while `γ < 1 + 2√(λ/(κ M))`; at an even split `M = n/2`, so on `n` cells the least gain with a lit
  resting state lies between `1 + 2√(2λ/(κ n))` and `1 + 2√(2λ/κ)`. The lower end tends to one as
  the lattice is refined; where the least gain itself goes is not proved.
* **The store counting per unit of feed, any shape** (`feed_no_lit`). On any lossless medium, with
  C-070's per-unit-of-feed store and shared-out reply, silence is the only resting state of any
  shape while `γ < 1 + 2√(λ/κ)` (C-070 proved it for level resting states, and a lit level state
  at and above that gain): the least gain is exactly `1 + 2√(λ/κ)` on every medium.
-/

namespace ObeliskV1.ReplyConservation

set_option linter.unusedSectionVars false

noncomputable section
open Finset ObeliskV1.SurfaceLoop ObeliskV1.ConeSwitch ObeliskV1.RoundTheAxis ObeliskV1.AnyMedium
  ObeliskV1.ReplyCount

/-! ## 1. Any finite medium: the conservation identity -/

section general
variable {X S : Type*} [Fintype X] [Fintype S]

/-- ADDED candidate encoding, adopts nothing. **What a sending brings to a cell**, weighted as the
places are weighted: `Σ_x a x · K x k · e x`. -/
def arrive (K : X → S → ℝ) (a e : X → ℝ) (k : S) : ℝ := ∑ x, a x * K x k * e x

/-- ADDED candidate encoding, adopts nothing. **What place `x` hears** when cell `k` sends back
`R k` and the reply reaches `x` with weight `K x k · w k`. -/
def heard (K : X → S → ℝ) (w R : S → ℝ) (x : X) : ℝ := ∑ k, K x k * w k * R k

/-- ADDED candidate encoding, adopts nothing. **The factor by which cell `k`'s reply is heard**,
summed over the places that fed it: `w k · feed k`. -/
def hearing (K : X → S → ℝ) (a : X → ℝ) (w : S → ℝ) (k : S) : ℝ := w k * reach K a k

/-- **The conservation identity.** The place-weighted total heard is
`Σ_k (w k · feed k) · R k`, for any weights and any reply. -/
theorem total_heard (K : X → S → ℝ) (a : X → ℝ) (w R : S → ℝ) :
    ∑ x, a x * heard K w R x = ∑ k, hearing K a w k * R k := by
  unfold heard hearing reach
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **For every reply, the total heard is the total sent back exactly when every cell is heard at
factor one.** -/
theorem conserves_iff [DecidableEq S] (K : X → S → ℝ) (a : X → ℝ) (w : S → ℝ) :
    (∀ R : S → ℝ, ∑ x, a x * heard K w R x = ∑ k, R k) ↔ ∀ k, hearing K a w k = 1 := by
  constructor
  · intro h k
    have := h (fun l => if l = k then 1 else 0)
    rw [total_heard] at this
    simpa using this
  · intro h R
    rw [total_heard]
    exact Finset.sum_congr rfl fun k _ => by rw [h k, one_mul]

/-- A sending brings nothing to a cell that nobody feeds. -/
theorem arrive_zero_of_feed {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) {k : S} (h : reach K a k = 0) (e : X → ℝ) : arrive K a e k = 0 := by
  unfold arrive
  exact Finset.sum_eq_zero fun x _ => by rw [K_zero_of_feed hK ha h x]; ring

/-- **For every reply that is zero at the cells nobody feeds, the total heard is the total sent
back exactly when every fed cell is heard at factor one.** -/
theorem conserves_fed_iff [DecidableEq S] (K : X → S → ℝ) (a : X → ℝ) (w : S → ℝ) :
    (∀ R : S → ℝ, (∀ k, reach K a k = 0 → R k = 0) →
        ∑ x, a x * heard K w R x = ∑ k, R k) ↔
      ∀ k, reach K a k ≠ 0 → hearing K a w k = 1 := by
  constructor
  · intro h k hk
    have := h (fun l => if l = k then 1 else 0) (fun l hl => by
      have : l ≠ k := fun e => hk (e ▸ hl)
      simp [this])
    rw [total_heard] at this
    simpa using this
  · intro h R hR
    rw [total_heard]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : reach K a k = 0
    · rw [hR k hk, mul_zero]
    · rw [h k hk, one_mul]

/-- The reply that a sending `e` produces when cell `k` sends back the share `ρ k` of what reaches
it. -/
def replyOf (K : X → S → ℝ) (a : X → ℝ) (ρ : S → ℝ) (e : X → ℝ) (k : S) : ℝ :=
  ρ k * arrive K a e k

/-- The sending of one unit from place `y` alone. -/
def onePlace [DecidableEq X] (y : X) : X → ℝ := fun x => if x = y then 1 else 0

theorem arrive_onePlace [DecidableEq X] (K : X → S → ℝ) (a : X → ℝ) (y : X) (k : S) :
    arrive K a (onePlace y) k = a y * K y k := by
  unfold arrive onePlace
  simp

/-- **If every fed cell is heard at factor one, every reply produced by a sending is conserved**,
for every sending and every share profile. -/
theorem conserves_of_fed {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) {w : S → ℝ} (h : ∀ k, reach K a k ≠ 0 → hearing K a w k = 1)
    (ρ : S → ℝ) (e : X → ℝ) :
    ∑ x, a x * heard K w (replyOf K a ρ e) x = ∑ k, replyOf K a ρ e k := by
  rw [total_heard]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : reach K a k = 0
  · unfold replyOf; rw [arrive_zero_of_feed hK ha hk e]; ring
  · rw [h k hk, one_mul]

/-- **For the replies produced by one-place sendings with any share profile, the total heard is the
total sent back exactly when every fed cell is heard at factor one**; and then the same holds for
every sending. -/
theorem conserves_sent_iff [DecidableEq X] [DecidableEq S] {K : X → S → ℝ}
    (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ} (ha : ∀ x, 0 < a x) (w : S → ℝ) :
    (∀ (y : X) (ρ : S → ℝ),
        ∑ x, a x * heard K w (replyOf K a ρ (onePlace y)) x =
          ∑ k, replyOf K a ρ (onePlace y) k) ↔
      ∀ k, reach K a k ≠ 0 → hearing K a w k = 1 := by
  refine ⟨fun h k hk => ?_, fun h y ρ => conserves_of_fed hK ha h ρ _⟩
  obtain ⟨y, hy⟩ : ∃ y, K y k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hk (Finset.sum_eq_zero fun x _ => by rw [hc x]; ring)
  have := h y (fun l => if l = k then 1 else 0)
  rw [total_heard] at this
  simp only [replyOf, arrive_onePlace, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  have hay : a y * K y k ≠ 0 := mul_ne_zero (ha y).ne' hy
  have h2 : (hearing K a w k - 1) * (a y * K y k) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 hay

/-- ADDED candidate encoding, adopts nothing. **The shared-out weight**: one over the cell's feed. -/
def sharedW (K : X → S → ℝ) (a : X → ℝ) (k : S) : ℝ := 1 / reach K a k

theorem shared_hearing {K : X → S → ℝ} {a : X → ℝ} {k : S} (hk : reach K a k ≠ 0) :
    hearing K a (sharedW K a) k = 1 := by
  unfold hearing sharedW; field_simp

/-- **The shared-out reply conserves**: for every sending and every share profile, the
place-weighted total heard is the total the cells send back. -/
theorem shared_conserves {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) (ρ : S → ℝ) (e : X → ℝ) :
    ∑ x, a x * heard K (sharedW K a) (replyOf K a ρ e) x = ∑ k, replyOf K a ρ e k :=
  conserves_of_fed hK ha (fun _ hk => shared_hearing hk) ρ e

/-- **Among replies split in proportion to each place's link, one weight per band, the shared-out reply is the only one that conserves**: a weight under which every reply
produced by a one-place sending (any share profile) is conserved is one over the feed at every fed
cell. -/
theorem shared_only [DecidableEq X] [DecidableEq S] {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) {w : S → ℝ}
    (h : ∀ (y : X) (ρ : S → ℝ), ∑ x, a x * heard K w (replyOf K a ρ (onePlace y)) x =
      ∑ k, replyOf K a ρ (onePlace y) k) :
    ∀ k, reach K a k ≠ 0 → w k = sharedW K a k := by
  intro k hk
  have := (conserves_sent_iff hK ha w).1 h k hk
  unfold hearing at this
  unfold sharedW
  field_simp
  linarith

/-! ### The round trips of C-059 and C-070 in these terms -/

/-- ADDED candidate encoding, adopts nothing. **The round trip with reply weight `w`**: C-044's
`loopM` with patch weight `w` and shares `ρ`, weighted by the sending place's weight. -/
def replyT (K : X → S → ℝ) (a : X → ℝ) (w ρ : S → ℝ) (x y : X) : ℝ := loopM K w ρ x y * a y

/-- C-070's shared-out round trip is the round trip with the shared-out weight. -/
theorem sharedT_eq_replyT (K : X → S → ℝ) (a : X → ℝ) (ρ : S → ℝ) :
    sharedT K a ρ = replyT K a (sharedW K a) ρ := rfl

/-- What the round trip returns to place `x` is what `x` hears of the reply the sending produces. -/
theorem replyT_apply (K : X → S → ℝ) (a : X → ℝ) (w ρ : S → ℝ) (e : X → ℝ) (x : X) :
    ∑ y, replyT K a w ρ x y * e y = heard K w (replyOf K a ρ e) x := by
  unfold replyT loopM heard replyOf arrive
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring

/-- **The round trip's total heard**, for any reply weight. -/
theorem replyT_total (K : X → S → ℝ) (a : X → ℝ) (w ρ : S → ℝ) (e : X → ℝ) :
    ∑ x, a x * ∑ y, replyT K a w ρ x y * e y =
      ∑ k, hearing K a w k * replyOf K a ρ e k := by
  simp_rw [replyT_apply]; exact total_heard K a w _

/-! ### The bookkeeping: sent, heard, kept, and the imbalance -/

/-- With a lossless medium, what the places send (weighted) is what reaches the cells. -/
theorem sent_eq_arrive {K : X → S → ℝ} (hL : Lossless K) (a e : X → ℝ) :
    ∑ x, a x * e x = ∑ k, arrive K a e k := by
  unfold arrive
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show ∑ k, a x * K x k * e x = (∑ k, K x k) * (a x * e x) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring, hL x, one_mul]

/-- **The bookkeeping, any reply weight.** What the places send equals what they hear, plus what
the cells keep (`(1 − ρ k)` of what reaches them), plus the imbalance
`Σ_k (1 − w k · feed k) · ρ k · arrival k`. -/
theorem balance {K : X → S → ℝ} (hL : Lossless K) (a : X → ℝ) (w ρ : S → ℝ) (e : X → ℝ) :
    ∑ x, a x * e x = ∑ x, a x * heard K w (replyOf K a ρ e) x +
      ∑ k, (1 - ρ k) * arrive K a e k +
      ∑ k, (1 - hearing K a w k) * replyOf K a ρ e k := by
  rw [sent_eq_arrive hL, total_heard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by unfold replyOf; ring

/-- **The bookkeeping, shared out**: what the places send is exactly what they hear plus what the
cells keep, for every sending and every share profile. -/
theorem balance_shared {K : X → S → ℝ} (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) (ρ : S → ℝ) (e : X → ℝ) :
    ∑ x, a x * e x = ∑ x, a x * heard K (sharedW K a) (replyOf K a ρ e) x +
      ∑ k, (1 - ρ k) * arrive K a e k := by
  rw [balance hL a (sharedW K a) ρ e]
  have : ∑ k, (1 - hearing K a (sharedW K a) k) * replyOf K a ρ e k = 0 :=
    Finset.sum_eq_zero fun k _ => by
      by_cases hk : reach K a k = 0
      · unfold replyOf; rw [arrive_zero_of_feed hK ha hk e]; ring
      · rw [shared_hearing hk]; ring
  rw [this, add_zero]

end general

/-! ## 2. Round the axis: the feed, and the factor each reply rule hears -/

section axis
variable {n : ℕ}

/-- The numerator of the feed of cell `k` round the axis: with `q = k + 1/2`,
`p q² + (1 − p)(n² − q² − 1/4)/2`. -/
def reachE (n : ℕ) (p : ℝ) (k : Fin n) : ℝ :=
  p * hq k ^ 2 + (1 - p) * ((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / 2

/-- Sharp casting weighted by a function of the down cell. -/
theorem wcast (p : ℝ) (ω : Fin n → ℝ) (k : Fin n) :
    ∑ z, tri z * ω z.1 * castK p z k = p * ω k * hq k + (1 - p) * ∑ i, tri (i, k) * ω i := by
  rw [Fintype.sum_prod_type]
  simp only [castK, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [show (∑ x, tri (k, x) * ω k * p) = (∑ x, tri (k, x)) * (ω k * p) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring,
    show (∑ x, tri (x, k) * ω x * (1 - p)) = (∑ x, tri (x, k) * ω x) * (1 - p) by
      rw [Finset.sum_mul], row_sum]
  unfold hq; ring

/-- **The feed of a cell round the axis**: `reach (coneK p) volP k = reachE / n³`. -/
theorem reach_axis (p : ℝ) (k : Fin n) :
    reach (coneK (n := n) p) volP k = reachE n p k / (n:ℝ) ^ 3 := by
  have hn' : (n:ℝ) ≠ 0 := (n_pos_of k).ne'
  have e1 : reach (coneK (n := n) p) volP k = ∑ z, vol n z * castK p z k := by
    unfold reach volP coneK
    exact sum_place (fun z => vol n z * castK p z k) fun z h => by rw [vol_out z h]; ring
  have e2 : ∑ z, vol n z * castK p z k = (∑ z, tri z * mid n z.1 * castK p z k) / (n:ℝ) ^ 2 := by
    unfold vol; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [e1, e2, wcast, col_mid]
  unfold reachE; rw [mid_eq]
  field_simp

theorem reachE_pos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin n) : 0 < reachE n p k := by
  have hq0 := hq_pos k
  have hql := hq_le k
  have hn := n_pos_of k
  unfold reachE
  have : 0 < (n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4 := by nlinarith
  rcases eq_or_lt_of_le h1 with h | h
  · subst h; nlinarith
  · have : 0 < 1 - p := by linarith
    nlinarith [mul_nonneg h0 (sq_nonneg (hq k))]

/-- **Every cell round the axis is fed** (any split). -/
theorem axis_fed {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin n) :
    0 < reach (coneK (n := n) p) volP k := by
  rw [reach_axis]; have := n_pos_of k; have := reachE_pos h0 h1 k; positivity

/-- **Per unit of surface, the factor by which cell `k`'s reply is heard**: `reachE / (n q)`. -/
theorem surf_hearing (p : ℝ) (k : Fin n) :
    hearing (coneK (n := n) p) volP (wA n) k = reachE n p k / (n * hq k) := by
  have hn' : (n:ℝ) ≠ 0 := (n_pos_of k).ne'
  have := (hq_pos k).ne'
  unfold hearing wA area
  rw [reach_axis, mid_eq]
  field_simp

/-- **At an even split**, per unit of surface: `(q² + n² − 1/4)/(4 n q)`. -/
theorem surf_hearing_half (k : Fin n) :
    hearing (coneK (n := n) (1 / 2)) volP (wA n) k =
      (hq k ^ 2 + (n:ℝ) ^ 2 - 1 / 4) / (4 * n * hq k) := by
  have hn' : (n:ℝ) ≠ 0 := (n_pos_of k).ne'
  have := (hq_pos k).ne'
  rw [surf_hearing]; unfold reachE; field_simp; ring

/-- **At the cell nearest A**, per unit of surface: `(1 − p) n + (2p − 1)/(2n)`; at an even split,
`n/2`. -/
theorem surf_hearing_A (hn : 0 < n) (p : ℝ) :
    hearing (coneK (n := n) p) volP (wA n) ⟨0, hn⟩ = (1 - p) * n + (2 * p - 1) / (2 * n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [surf_hearing]; unfold reachE hq; simp; field_simp; ring

/-- **At the rim**, per unit of surface: `p + (1 − 2p)/(2n)`; at an even split, `1/2`. -/
theorem surf_hearing_rim (hn : 0 < n) (p : ℝ) :
    hearing (coneK (n := n) p) volP (wA n) (lastCell hn) = p + (1 - 2 * p) / (2 * n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq1 : hq (lastCell hn) = (n:ℝ) - 1 / 2 := by
    unfold hq lastCell; simp only; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : (2 * (n:ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [surf_hearing]; unfold reachE; rw [hq1]
  rw [div_eq_iff (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    have : (0:ℝ) < (n:ℝ) - 1 / 2 := by linarith
    positivity)]
  field_simp
  ring

/-- **At every split the rim cell's reply is heard at less than one**, per unit of surface: at most
`1 − 1/(2n)` (any `p ≤ 1`). -/
theorem surf_hearing_rim_lt (hn : 0 < n) {p : ℝ} (h1 : p ≤ 1) :
    hearing (coneK (n := n) p) volP (wA n) (lastCell hn) ≤ 1 - 1 / (2 * n) ∧
      hearing (coneK (n := n) p) volP (wA n) (lastCell hn) < 1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [surf_hearing_rim hn]
  have e : p + (1 - 2 * p) / (2 * n) = 1 - 1 / (2 * n) - (1 - p) * (1 - 1 / n) := by
    field_simp; ring
  have h3 : 0 ≤ (1 - p) * (1 - 1 / (n:ℝ)) := by
    apply mul_nonneg (by linarith)
    rw [sub_nonneg, div_le_one (by linarith)]; exact hn1
  have h4 : 0 < 1 / (2 * (n:ℝ)) := by positivity
  constructor <;> rw [e] <;> linarith

/-- **At an even split, per unit of surface, the factor falls strictly from A to the rim.** -/
theorem surf_hearing_anti {k l : Fin n} (h : k < l) :
    hearing (coneK (n := n) (1 / 2)) volP (wA n) l <
      hearing (coneK (n := n) (1 / 2)) volP (wA n) k := by
  rw [surf_hearing_half, surf_hearing_half]
  have hn := n_pos_of k
  have hk := hq_pos k
  have hlq := hq_le l
  have hl0 := hq_pos l
  have hkl : hq k < hq l := by
    unfold hq; have : (k:ℝ) < l := by exact_mod_cast h
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  -- (q_l² + c) q_k < (q_k² + c) q_l  ⟺  (q_l − q_k)(q_k q_l − c) < 0, with c = n² − 1/4
  have hc : hq k * hq l < (n:ℝ) ^ 2 - 1 / 4 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hkl) (sub_pos.2 hc), mul_pos hn (sub_pos.2 hkl)]

/-- **At an even split, per unit of surface, every cell is heard at a factor of at least `1/2`**
(the rim value), on every lattice. -/
theorem surf_hearing_ge_half (k : Fin n) :
    1 / 2 ≤ hearing (coneK (n := n) (1 / 2)) volP (wA n) k := by
  rw [surf_hearing_half]
  have hn := n_pos_of k
  have hk := hq_pos k
  have hl := hq_le k
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((n:ℝ) - hq k)]

/-- **At every split, per unit of surface, every cell is heard at a factor of at least
`min(p, 1 − p)/2`**, on every lattice. -/
theorem surf_hearing_ge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin n) :
    min p (1 - p) / 2 ≤ hearing (coneK (n := n) p) volP (wA n) k := by
  rw [surf_hearing]
  have hn := n_pos_of k
  have hk := hq_pos k
  have hl := hq_le k
  have hn1 : (1:ℝ) ≤ n := by
    have : 0 < n := by have := k.isLt; omega
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  unfold reachE
  have hm0 : min p (1 - p) ≤ p := min_le_left _ _
  have hm1 : min p (1 - p) ≤ 1 - p := min_le_right _ _
  have hmn : 0 ≤ min p (1 - p) := le_min h0 (by linarith)
  have hA : 0 ≤ (1 - p) * ((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / 2 := by
    apply div_nonneg _ (by norm_num); apply mul_nonneg (by linarith); nlinarith
  have hB : 0 ≤ p * hq k ^ 2 := by positivity
  rcases le_total (2 * hq k) n with h | h
  · -- near A: the term cast across carries it, `n² − q² − 1/4 ≥ n²/2`
    have hq2 : (n:ℝ) ^ 2 / 2 ≤ (n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4 := by nlinarith
    have : min p (1 - p) / 2 * (n * hq k) ≤ (1 - p) * ((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / 2 := by
      have e1 : min p (1 - p) / 2 * (n * hq k) ≤ (1 - p) / 2 * (n * (n / 2)) := by
        apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)
      have e2 : (1 - p) / 2 * (n * (n / 2)) ≤ (1 - p) * ((n:ℝ) ^ 2 - hq k ^ 2 - 1 / 4) / 2 := by
        have : 0 ≤ 1 - p := by linarith
        nlinarith
      linarith
    linarith
  · -- near the rim: the term cast down carries it, `q ≥ n/2`
    have : min p (1 - p) / 2 * (n * hq k) ≤ p * hq k ^ 2 := by
      have : min p (1 - p) / 2 * (n * hq k) ≤ p * (n / 2) * hq k := by
        have : min p (1 - p) / 2 * n ≤ p * (n / 2) := by nlinarith
        nlinarith
      have : p * (n / 2) * hq k ≤ p * hq k * hq k := by
        have := mul_nonneg h0 hk.le
        nlinarith
      nlinarith
    linarith

/-- **Per unit of surface, the factor is not the same at every cell once there are three cells**,
at every split. -/
theorem surf_not_const (hn : 3 ≤ n) (p : ℝ) :
    ¬ ∀ k l : Fin n, hearing (coneK (n := n) p) volP (wA n) k =
      hearing (coneK (n := n) p) volP (wA n) l := by
  intro h
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩
  have h12 := h ⟨1, by omega⟩ ⟨2, by omega⟩
  simp only [surf_hearing, reachE, hq] at h01 h12
  norm_num at h01 h12
  rw [div_eq_div_iff (by positivity) (by positivity)] at h01 h12
  -- with `α = (3p − 1)/2`, `β = (1 − p)(n² − 1/4)/2` the numerator is `α q² + β`; three cells force
  -- `α = β = 0`, i.e. `p = 1/3` and `p = 1`
  have e1 : (1 - p) * ((n:ℝ) ^ 2 - 1 / 4) = 3 * (3 * p - 1) / 2 := by nlinarith
  have e2 : (1 - p) * ((n:ℝ) ^ 2 - 1 / 4) = 15 * (3 * p - 1) / 2 := by nlinarith
  have hp : p = 1 / 3 := by linarith
  subst hp
  nlinarith

/-- **With two cells and `p = 3/4`, per unit of surface, both cells are heard at `5/8`**: the only
lattice and split on which the factor is level (still not one). -/
theorem surf_const_two (k : Fin 2) : hearing (coneK (n := 2) (3 / 4)) volP (wA 2) k = 5 / 8 := by
  rw [surf_hearing]
  fin_cases k <;> simp [reachE, hq] <;> norm_num

/-- **Heard in full** (reply weight one, places weighted by volume) **the factor is the feed**:
`((3p − 1) q² + (1 − p)(n² − 1/4))/(2 n³)`. -/
theorem full_hearing (p : ℝ) (k : Fin n) :
    hearing (coneK (n := n) p) volP (fun _ => 1) k =
      ((3 * p - 1) * hq k ^ 2 + (1 - p) * ((n:ℝ) ^ 2 - 1 / 4)) / (2 * (n:ℝ) ^ 3) := by
  have hn' : (n:ℝ) ≠ 0 := (n_pos_of k).ne'
  unfold hearing; rw [one_mul, reach_axis]; unfold reachE; field_simp; ring

/-- **Heard in full, every cell's reply is heard at less than `1/n`** (any split). -/
theorem full_hearing_lt {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin n) :
    hearing (coneK (n := n) p) volP (fun _ => 1) k < 1 / n := by
  have hn := n_pos_of k
  have hk := hq_pos k
  have hl := hq_le k
  unfold hearing; rw [one_mul, reach_axis]
  rw [div_lt_div_iff₀ (by positivity) hn]
  have hn1 : (1:ℝ) ≤ n := by
    have : 0 < n := by have := k.isLt; omega
    exact_mod_cast this
  -- `reachE = n² − D` with `D = p (n² − q²) + (1 − p)(n² + q² + 1/4)/2 ≥ 3/4`
  have hd1 : 3 / 4 ≤ (n:ℝ) ^ 2 - hq k ^ 2 := by nlinarith
  have hd2 : 3 / 4 ≤ ((n:ℝ) ^ 2 + hq k ^ 2 + 1 / 4) / 2 := by
    have := hq_ge k
    nlinarith
  have hD : 3 / 4 ≤ p * ((n:ℝ) ^ 2 - hq k ^ 2) + (1 - p) * (((n:ℝ) ^ 2 + hq k ^ 2 + 1 / 4) / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hd1 h0, mul_le_mul_of_nonneg_left hd2 (by linarith : (0:ℝ) ≤ 1 - p)]
  have he : reachE n p k = (n:ℝ) ^ 2 -
      (p * ((n:ℝ) ^ 2 - hq k ^ 2) + (1 - p) * (((n:ℝ) ^ 2 + hq k ^ 2 + 1 / 4) / 2)) := by
    unfold reachE; ring
  rw [he]
  nlinarith

/-- **Heard in full, the factor is the same at every cell exactly when `p = 1/3`** (two cells or
more). -/
theorem full_level_iff (hn : 2 ≤ n) (p : ℝ) :
    (∀ k l : Fin n, hearing (coneK (n := n) p) volP (fun _ => 1) k =
      hearing (coneK (n := n) p) volP (fun _ => 1) l) ↔ p = 1 / 3 := by
  constructor
  · intro h
    have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩
    simp only [full_hearing, hq] at h01
    have hn0 : (0:ℝ) < 2 * (n:ℝ) ^ 3 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      positivity
    rw [div_left_inj' hn0.ne'] at h01
    norm_num at h01
    linarith
  · rintro rfl k l
    simp only [full_hearing]; ring

/-! ### The head's test on this lattice: every one-place sending, every share one -/

/-- The place on the diagonal of cell `k`: both arms land on `k`. -/
def diag (k : Fin n) : ConeSwitch.Place n := ⟨(k, k), le_rfl⟩

theorem coneK_diag (p : ℝ) (k l : Fin n) : coneK p (diag k) l = if k = l then 1 else 0 := by
  unfold coneK diag castK; simp only; split_ifs <;> ring

/-- **The ratio for a one-place sending** (share one): it sends `volP y`, and the places hear
`volP y · Σ_k coneK p y k · hearing k`, a mixture of the two cells it casts onto. -/
theorem one_place_heard (p : ℝ) (w : Fin n → ℝ) (y : ConeSwitch.Place n) :
    ∑ x, volP x * heard (coneK p) w (replyOf (coneK p) volP (fun _ => 1) (onePlace y)) x =
      volP y * ∑ k, coneK p y k * hearing (coneK (n := n) p) volP w k ∧
    ∑ k, replyOf (coneK p) volP (fun _ => 1) (onePlace y) k = volP y := by
  constructor
  · rw [total_heard, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [replyOf, arrive_onePlace]; ring
  · simp only [replyOf, arrive_onePlace, one_mul]
    rw [← Finset.mul_sum, coneK_lossless p y, mul_one]

/-- **The head's test round the axis.** For any reply weight `w`, every one-place sending with
every share one is heard in full measure (total heard = total sent back) exactly when every cell is
heard at factor one. -/
theorem axis_conserves_iff (p : ℝ) (w : Fin n → ℝ) :
    (∀ y : ConeSwitch.Place n,
        ∑ x, volP x * heard (coneK p) w (replyOf (coneK p) volP (fun _ => 1) (onePlace y)) x =
          ∑ k, replyOf (coneK p) volP (fun _ => 1) (onePlace y) k) ↔
      ∀ k, hearing (coneK (n := n) p) volP w k = 1 := by
  constructor
  · intro h k
    have := h (diag k)
    rw [(one_place_heard p w (diag k)).1, (one_place_heard p w (diag k)).2] at this
    simp only [coneK_diag, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at this
    have hv := volP_pos (diag k)
    have : volP (diag k) * (hearing (coneK p) volP w k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · linarith
    · linarith
  · intro h y
    exact (conserves_iff _ _ _).2 h _
  
/-- **Shared out passes the head's test round the axis**, on every lattice at every split. -/
theorem axis_shared_conserves {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (y : ConeSwitch.Place n) :
    ∑ x, volP x * heard (coneK p) (sharedW (coneK p) volP)
        (replyOf (coneK p) volP (fun _ => 1) (onePlace y)) x =
      ∑ k, replyOf (coneK p) volP (fun _ => 1) (onePlace y) k :=
  (axis_conserves_iff p _).2 (fun k => shared_hearing (axis_fed h0 h1 k).ne') y

/-- **Per unit of surface fails the head's test round the axis**, on every lattice at every split:
the one-place sending from the rim's diagonal place is heard at less than what is sent back. -/
theorem axis_surface_fails (hn : 0 < n) {p : ℝ} (h1 : p ≤ 1) :
    ¬ ∀ y : ConeSwitch.Place n,
        ∑ x, volP x * heard (coneK p) (wA n) (replyOf (coneK p) volP (fun _ => 1) (onePlace y)) x =
          ∑ k, replyOf (coneK p) volP (fun _ => 1) (onePlace y) k := by
  intro h
  have := (axis_conserves_iff p (wA n)).1 h (lastCell hn)
  have := (surf_hearing_rim_lt hn h1).2
  linarith

/-- **Heard in full fails the head's test round the axis**, on every lattice at every split. -/
theorem axis_full_fails {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin n) :
    ¬ ∀ y : ConeSwitch.Place n,
        ∑ x, volP x * heard (coneK p) (fun _ => 1)
            (replyOf (coneK p) volP (fun _ => 1) (onePlace y)) x =
          ∑ k, replyOf (coneK p) volP (fun _ => 1) (onePlace y) k := by
  intro h
  have h2 := (axis_conserves_iff p (fun _ => 1)).1 h k
  have h3 := full_hearing_lt h0 h1 k
  have hn1 : (1:ℝ) ≤ n := by
    have : 0 < n := by have := k.isLt; omega
    exact_mod_cast this
  have : 1 / (n:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
  linarith

/-- C-059's per-unit-of-surface round trip is the round trip with weight `wA`. -/
theorem axisT_eq_replyT (p σ : ℝ) :
    axisT n p σ = replyT (coneK p) volP (wA n) (fun _ => σ) := rfl

end axis

/-! ## 3. Shared out, any store: silence only while the gain is at most one -/

section stores
open ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.InteriorStore ObeliskV1.CoupledMemory
variable {X S : Type*} [Fintype X] [Fintype S] {g : ℝ → ℝ} {γ : ℝ}

/-- **Any share profile between zero and one, shared out, gain at most one: silence only.** With
the reply shared out, a sending that is nowhere negative and rests under any share profile
`0 ≤ ρ ≤ 1` (the shares may be those the resting state itself sets) is silence, for a response in
C-044's class with slope `γ ≤ 1`, on any lossless medium with positive place weights. -/
theorem shared_rest_silent (hg : Response g γ) (hγ : γ ≤ 1) {K : X → S → ℝ}
    (hK : ∀ x k, 0 ≤ K x k) (hL : Lossless K) {a : X → ℝ} (ha : ∀ x, 0 < a x) {ρ : S → ℝ}
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : ∀ k, ρ k ≤ 1) (e : X → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap (sharedT K a ρ) 0 g e = e) : e = 0 :=
  shared_no_switch_of hg hK hL ha hρ0 hρ1 (by rw [mul_one]; exact hγ) e he hfix

/-- ADDED candidate encoding, adopts nothing. **The cone with stores, any way of counting, reply
shared out** (C-052's `System`). What place `x` sends counts at the store of cell `k` with weight
`a x · M x k / ω k` (the arrival per unit of `ω k`: `ω` the cell's surface is "per unit of
surface", `ω` the cell's feed is C-070's `sharedSys`); the patch's reply, `share · (counted
arrival) · ω k` in the units of what arrived, reaches place `x` in proportion to its share
`a x · M x k / feed k` of the feed, per unit of the place's weight. Patch `P k` at cell `k`, every
place answers `g`, no drive. -/
def countSys (M : X → S → ℝ) (a : X → ℝ) (ω : S → ℝ) (P : S → Patch) (g : ℝ → ℝ) :
    System X S where
  K x k := a x * M x k / ω k
  R k x := M x k * ω k / reach M a k
  P := P
  g _ := g
  f _ := 0

theorem countSys_arrivals (M : X → S → ℝ) (a : X → ℝ) (ω : S → ℝ) (P : S → Patch) (g : ℝ → ℝ)
    (e : X → ℝ) (k : S) : (countSys M a ω P g).arrivals e k = arrive M a e k / ω k := by
  unfold System.arrivals arrive countSys
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem arrive_nonneg {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) {a : X → ℝ} (ha : ∀ x, 0 < a x)
    {e : X → ℝ} (he : ∀ x, 0 ≤ e x) (k : S) : 0 ≤ arrive M a e k :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (ha x).le (hM x k)) (he x)

theorem countSys_K_nonneg {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) {ω : S → ℝ} (hω : ∀ k, 0 < ω k) (P : S → Patch) (g : ℝ → ℝ) (x : X)
    (k : S) : 0 ≤ (countSys M a ω P g).K x k :=
  div_nonneg (mul_nonneg (ha x).le (hM x k)) (hω k).le

theorem countSys_R_nonneg {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) {ω : S → ℝ} (hω : ∀ k, 0 < ω k) (P : S → Patch) (g : ℝ → ℝ) (k : S)
    (x : X) : 0 ≤ (countSys M a ω P g).R k x :=
  div_nonneg (mul_nonneg (hM x k) (hω k).le) (reach_nonneg hM ha k)

/-- **The whole system's map is the shared-out round trip with the resting shares**: for a
sending that is nowhere negative, `sendMap e` is C-044's loop on `sharedT` with the share profile
`ρ k = (P k).restShare (arrival counted at k)`, whatever the patches and the way of counting. -/
theorem countSys_sendMap {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) {ω : S → ℝ} (hω : ∀ k, 0 < ω k) (P : S → Patch) (g : ℝ → ℝ)
    {e : X → ℝ} (he : ∀ x, 0 ≤ e x) :
    (countSys M a ω P g).sendMap e =
      loopMap (sharedT M a (fun k => (P k).restShare ((countSys M a ω P g).arrivals e k))) 0 g e := by
  funext x
  show g ((countSys M a ω P g).returnAt e x + 0) = g (∑ y, sharedT M a _ x y * e y + 0)
  congr 2
  rw [sharedT_eq_replyT, replyT_apply]
  unfold System.returnAt heard replyOf sharedW
  dsimp only
  refine Finset.sum_congr rfl fun k _ => ?_
  have hI : 0 ≤ (countSys M a ω P g).arrivals e k := by
    rw [countSys_arrivals]; exact div_nonneg (arrive_nonneg hM ha he k) (hω k).le
  unfold Patch.sentBack
  rw [max_eq_left hI, countSys_arrivals]
  have hωk := (hω k).ne'
  show M x k * ω k / reach M a k * ((P k).restShare _ * (arrive M a e k / ω k)) =
    M x k * (1 / reach M a k) * ((P k).restShare _ * arrive M a e k)
  by_cases hr : reach M a k = 0
  · simp [hr]
  · field_simp

/-- **Every resting state of the system is nowhere negative** (any patches, any counting). -/
theorem countSys_fixed_nonneg {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) {ω : S → ℝ} (hω : ∀ k, 0 < ω k) (P : S → Patch) (hg : Response g γ)
    {e : X → ℝ} (hfix : (countSys M a ω P g).sendMap e = e) (x : X) : 0 ≤ e x := by
  rw [← hfix]
  show 0 ≤ g ((countSys M a ω P g).returnAt e x + 0)
  apply hg.nonneg
  rw [add_zero]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (countSys_R_nonneg hM ha hω P g k x) ((P k).sentBack_nonneg _)

/-- **Statement (3). Shared out, any store, gain at most one: the only resting state is
silence.** For any lossless medium with positive place weights, any positive way of counting what
arrives, any C-052 patch at each cell (any store law whose share lies in `[0, 1]`) and any answer
in C-044's class with slope `γ ≤ 1`. -/
theorem count_no_lit {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) (hL : Lossless M) {a : X → ℝ}
    (ha : ∀ x, 0 < a x) {ω : S → ℝ} (hω : ∀ k, 0 < ω k) (P : S → Patch) (hg : Response g γ)
    (hγ : γ ≤ 1) {e : X → ℝ} (hfix : (countSys M a ω P g).sendMap e = e) : e = 0 := by
  have he := countSys_fixed_nonneg hM ha hω P hg hfix
  rw [countSys_sendMap hM ha hω P g he] at hfix
  exact shared_rest_silent hg hγ hM hL ha (fun k => ((P k).h01 _).1) (fun k => ((P k).h01 _).2)
    e he hfix

/-- **Round the axis, on every lattice and at every split**: with the reply shared out, any
positive way of counting (per unit of surface `ω = area n` included), any patches and any answer of
slope at most one, the only resting state is silence. -/
theorem axis_count_no_lit {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {ω : Fin n → ℝ}
    (hω : ∀ k, 0 < ω k) (P : Fin n → Patch) (hg : Response g γ) (hγ : γ ≤ 1)
    {e : ConeSwitch.Place n → ℝ} (hfix : (countSys (coneK p) volP ω P g).sendMap e = e) : e = 0 :=
  count_no_lit (coneK_nonneg h0 h1) (coneK_lossless p) volP_pos hω P hg hγ hfix

end stores

/-! ## 4. The store counting per unit of surface: a lit resting state above an explicit gain -/

section dens
open ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.InteriorStore ObeliskV1.CoupledMemory
variable {n : ℕ} {κ lam γ : ℝ}

/-- ADDED candidate encoding, adopts nothing. **The family's hardening store counting arrivals per
unit of surface, reply shared out, round the axis**: `countSys` with `M = coneK p`, places weighted
by volume, `ω = area n`, C-049's family patch (uptake `κ`, loss `λ`, share `κ I / (κ I + λ)` at
rest for the counted arrival `I`) at every cell, every place answering `γ b / (1 + b)`. -/
def densSys (n : ℕ) (p : ℝ) (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) :
    System (ConeSwitch.Place n) (Fin n) :=
  countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)

theorem famPatch_restShare (hκ : 0 < κ) (hl : 0 < lam) {I : ℝ} (hI : 0 ≤ I) :
    (famPatch hκ hl).restShare I = κ * I / (κ * I + lam) := by
  unfold Patch.restShare
  rw [famPatch_restStore hκ hl hI]
  obtain ⟨h0, h1⟩ := plainRest_mem' hκ hl hI
  show clamp01 (plainRest κ I lam) = _
  rw [clamp01_of_mem h0 h1]; rfl

/-- A level sending `u ≥ 0` is counted at cell `k` as `u` times the per-unit-of-surface factor. -/
theorem dens_arrivals_level (p : ℝ) (hκ : 0 < κ) (hl : 0 < lam) (γ u : ℝ) (k : Fin n) :
    (densSys n p hκ hl γ).arrivals (fun _ => u) k =
      u * hearing (coneK (n := n) p) volP (wA n) k := by
  unfold densSys
  rw [countSys_arrivals]
  unfold arrive hearing wA reach
  have := (area_pos k).ne'
  rw [show ∑ x, volP x * coneK p x k * u = u * ∑ x, volP x * coneK p x k by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
  field_simp

/-- **A level sending pushed up.** If every cell's per-unit-of-surface factor is at least `m > 0`,
`q > 0` with `κ m q² = λ`, and `γ ≥ 1 + 2q`, the level sending `q` is sent to at least `q` at every
place. -/
theorem dens_level_up {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hκ : 0 < κ) (hl : 0 < lam) {m q : ℝ}
    (hm : 0 < m) (hc : ∀ k, m ≤ hearing (coneK (n := n) p) volP (wA n) k) (hq : 0 < q)
    (hmq : κ * m * q ^ 2 = lam) (hγ : 1 + 2 * q ≤ γ) :
    (fun _ => q) ≤ (densSys n p hκ hl γ).sendMap (fun _ => q) := by
  intro x
  have hγ0 : 0 < γ := by linarith
  unfold densSys
  rw [countSys_sendMap (coneK_nonneg h0 h1) volP_pos area_pos _ _ (fun _ => hq.le)]
  show q ≤ answer γ (∑ y, sharedT (coneK p) volP _ x y * q + 0)
  rw [add_zero, ← Finset.sum_mul, sharedT_right (coneK_nonneg h0 h1) volP_pos]
  -- every resting share is at least `1/(1 + q)`
  have hρ : ∀ k, 1 / (1 + q) ≤ (famPatch hκ hl).restShare
      ((countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals
        (fun _ => q) k) := by
    intro k
    have hck := hc k
    have harr := dens_arrivals_level p hκ hl γ q k
    unfold densSys at harr
    rw [harr, famPatch_restShare hκ hl (by have := hm.trans_le hck; positivity)]
    set c := hearing (coneK (n := n) p) volP (wA n) k
    have hc0 : 0 < c := hm.trans_le hck
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- `κ q c + λ ≤ κ q c (1 + q)`, i.e. `λ = κ m q² ≤ κ c q²`
    have : κ * m * q ^ 2 ≤ κ * c * q ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg q)
      exact mul_le_mul_of_nonneg_left hck hκ.le
    nlinarith
  have hsum : 1 / (1 + q) ≤ ∑ k, coneK p x k * (famPatch hκ hl).restShare
      ((countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals
        (fun _ => q) k) := by
    have := le_sum_rho (coneK_nonneg h0 h1) (coneK_lossless p) hρ x
    calc 1 / (1 + q) ≤ _ := this
      _ = _ := Finset.sum_congr rfl fun k _ => by ring
  have hb : q / (1 + q) ≤ (∑ k, coneK p x k * (famPatch hκ hl).restShare
      ((countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals
        (fun _ => q) k)) * q := by
    have := mul_le_mul_of_nonneg_right hsum hq.le
    calc q / (1 + q) = 1 / (1 + q) * q := by ring
      _ ≤ _ := this
  refine le_trans ?_ (answer_mono hγ0.le hb)
  rw [answer_of_pos (by positivity)]
  rw [le_div_iff₀ (by positivity)]
  have e : q / (1 + q) + 1 = (1 + 2 * q) / (1 + q) := by field_simp; ring
  rw [e]
  rw [show γ * (q / (1 + q)) = γ * q / (1 + q) by ring]
  rw [show q * ((1 + 2 * q) / (1 + q)) = q * (1 + 2 * q) / (1 + q) by ring]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- **Statement (4), general form.** If every cell's per-unit-of-surface factor is at least
`m > 0`, then for every gain `γ ≥ 1 + 2√(λ/(κ m))` the system has a resting state in which every
place sends at least `√(λ/(κ m))` (and at most `γ`). -/
theorem dens_lit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hκ : 0 < κ) (hl : 0 < lam) {m : ℝ}
    (hm : 0 < m) (hc : ∀ k, m ≤ hearing (coneK (n := n) p) volP (wA n) k)
    (hγ : 1 + 2 * Real.sqrt (lam / (κ * m)) ≤ γ) :
    ∃ e : ConeSwitch.Place n → ℝ, (densSys n p hκ hl γ).sendMap e = e ∧
      (∀ x, Real.sqrt (lam / (κ * m)) ≤ e x) ∧ ∀ x, e x ≤ γ := by
  set q := Real.sqrt (lam / (κ * m)) with hqdef
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hmq : κ * m * q ^ 2 = lam := by
    rw [hqdef, Real.sq_sqrt (by positivity)]; field_simp
  have hγ0 : 0 < γ := by linarith
  set Φ := (densSys n p hκ hl γ).sendMap with hΦ
  have hmono : Monotone Φ := by
    unfold densSys at hΦ
    rw [hΦ]
    exact System.sendMap_mono (countSys_K_nonneg (coneK_nonneg h0 h1) volP_pos area_pos _ _)
      (countSys_R_nonneg (coneK_nonneg h0 h1) volP_pos area_pos _ _)
      (fun _ => clamp01_monotone) (fun _ => answer_mono hγ0.le)
  have hlo : (fun _ => q) ≤ Φ (fun _ => q) := dens_level_up h0 h1 hκ hl hm hc hq hmq hγ
  have hhi : Φ (fun _ => γ) ≤ fun _ => γ := fun x => (answer_lt hγ0 _).le
  have hle : (fun _ : ConeSwitch.Place n => q) ≤ fun _ => γ := fun _ => by linarith
  obtain ⟨g1, g2, g3, -⟩ := gfpBox_spec hmono hlo hhi hle
  exact ⟨_, g3, g1, g2⟩

/-- **The resting state of `dens_lit` is a rest of the whole system** (C-052's `AtRest`: every
store and every place still), with each store at its resting value, for any place time-scales
`τ ≠ 0`. -/
theorem dens_lit_atRest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hκ : 0 < κ) (hl : 0 < lam) {m : ℝ}
    (hm : 0 < m) (hc : ∀ k, m ≤ hearing (coneK (n := n) p) volP (wA n) k)
    (hγ : 1 + 2 * Real.sqrt (lam / (κ * m)) ≤ γ) {τ : ConeSwitch.Place n → ℝ}
    (hτ : ∀ x, τ x ≠ 0) :
    ∃ (e : ConeSwitch.Place n → ℝ) (σ : Fin n → ℝ), (densSys n p hκ hl γ).AtRest τ e σ ∧
      ∀ x, Real.sqrt (lam / (κ * m)) ≤ e x := by
  obtain ⟨e, hfix, hlo, -⟩ := dens_lit h0 h1 hκ hl hm hc hγ
  have hγ0 : 0 ≤ γ := by have := Real.sqrt_nonneg (lam / (κ * m)); linarith
  refine ⟨e, fun k => (famPatch hκ hl).restStore ((densSys n p hκ hl γ).arrivals e k), ?_, hlo⟩
  refine (System.rest_iff (W := densSys n p hκ hl γ)
    (countSys_K_nonneg (coneK_nonneg h0 h1) volP_pos area_pos (fun _ => famPatch hκ hl) (answer γ))
    (fun _ => clamp01_monotone) (fun _ y => answer_nonneg hγ0 y) hτ e _).2 ⟨fun k => rfl, hfix⟩

/-- **Statement (4) at an even split: on every lattice, a lit resting state for every gain
`γ ≥ 1 + 2√(2λ/κ)`**, every place sending at least `√(2λ/κ)`. -/
theorem dens_lit_half (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 + 2 * Real.sqrt (2 * lam / κ) ≤ γ) :
    ∃ e : ConeSwitch.Place n → ℝ, (densSys n (1 / 2) hκ hl γ).sendMap e = e ∧
      (∀ x, Real.sqrt (2 * lam / κ) ≤ e x) ∧ ∀ x, e x ≤ γ := by
  have h : lam / (κ * (1 / 2)) = 2 * lam / κ := by field_simp
  have := dens_lit (n := n) (γ := γ) (by norm_num) (by norm_num) hκ hl (by norm_num : (0:ℝ) < 1 / 2)
    surf_hearing_ge_half (by rw [h]; exact hγ)
  rwa [h] at this

/-- **Statement (4) at any split `0 < p < 1`: on every lattice, a lit resting state for every
gain `γ ≥ 1 + 2√(2λ/(κ min(p, 1 − p)))`.** -/
theorem dens_lit_any {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 1 + 2 * Real.sqrt (2 * lam / (κ * min p (1 - p))) ≤ γ) :
    ∃ e : ConeSwitch.Place n → ℝ, (densSys n p hκ hl γ).sendMap e = e ∧
      (∀ x, Real.sqrt (2 * lam / (κ * min p (1 - p))) ≤ e x) ∧ ∀ x, e x ≤ γ := by
  have hm : 0 < min p (1 - p) := lt_min h0 (by linarith)
  have h : lam / (κ * (min p (1 - p) / 2)) = 2 * lam / (κ * min p (1 - p)) := by field_simp
  have := dens_lit (n := n) (γ := γ) h0.le h1.le hκ hl (by positivity : (0:ℝ) < min p (1 - p) / 2)
    (surf_hearing_ge h0.le h1.le) (by rw [h]; exact hγ)
  rwa [h] at this

/-! ### On the one-cell lattice the even-split bound is exact -/

/-- On the one-cell lattice every cell (the one cell) is heard at `1/2` per unit of surface, at
every split. -/
theorem surf_hearing_one (p : ℝ) (k : Fin 1) : hearing (coneK (n := 1) p) volP (wA 1) k = 1 / 2 := by
  have hk : k = lastCell (by norm_num : 0 < 1) := Subsingleton.elim _ _
  rw [hk, surf_hearing_rim]; norm_num; ring

/-- **The bound `1 + 2√(2λ/κ)` cannot be lowered for every lattice**: on the one-cell lattice, at
every split, the only resting state below that gain is silence (the cell's store counts half of
what arrives, so the system is the one-place family with uptake `κ/2`, whose fold is at
`1 + 2√(2λ/κ)`). -/
theorem dens_one_sharp {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 + 2 * Real.sqrt (2 * lam / κ)) {e : ConeSwitch.Place 1 → ℝ}
    (hfix : (densSys 1 p hκ hl γ).sendMap e = e) : e = 0 := by
  have hk2 : (0:ℝ) < κ / 2 := by positivity
  set x0 : ConeSwitch.Place 1 := diag 0
  have hsub : ∀ x : ConeSwitch.Place 1, x = x0 := fun x => Subsingleton.elim _ _
  set u := e x0
  have hlev : e = fun _ => u := funext fun x => by rw [hsub x]
  -- the sending is nowhere negative
  have hu : 0 ≤ u := by
    have := congrFun hfix x0
    show 0 ≤ e x0
    rw [← this]
    show 0 ≤ answer γ (_ + 0)
    exact answer_nonneg hγ0 _
  -- the resting equation is the one-place family's with uptake `κ/2`
  have hfam : answer γ (plainRest (κ / 2) u lam * u) = u := by
    have h := congrFun hfix x0
    rw [hlev] at h
    unfold densSys at h
    rw [countSys_sendMap (coneK_nonneg h0 h1) volP_pos area_pos _ _ (fun _ => hu)] at h
    change answer γ (∑ y, sharedT (coneK p) volP _ x0 y * u + 0) = u at h
    rw [add_zero, ← Finset.sum_mul, sharedT_right (coneK_nonneg h0 h1) volP_pos] at h
    have harr := dens_arrivals_level p hκ hl γ u (0 : Fin 1)
    unfold densSys at harr
    rw [Fin.sum_univ_one, harr, surf_hearing_one,
      famPatch_restShare hκ hl (by positivity)] at h
    have hK : coneK (n := 1) p x0 0 = 1 := by rw [coneK_diag]; simp
    rw [hK, one_mul] at h
    have hp : plainRest (κ / 2) u lam = κ * (u * (1 / 2)) / (κ * (u * (1 / 2)) + lam) := by
      unfold plainRest; ring
    rw [hp]; exact h
  have hr : plainRate (κ / 2) u lam (plainRest (κ / 2) u lam) = 0 :=
    (plain_rest_iff (by positivity)).2 rfl
  have hu0 : u = 0 := by
    rcases le_total γ 1 with hγ1 | hγ1
    · exact (ObeliskV1.RecordSharpenings.rest_low_gain hk2 hl hγ0 hγ1 hr hfam).2
    · have hs := Real.sqrt_nonneg (2 * lam / κ)
      have hD : (γ - 1) ^ 2 < 4 * lam / (κ / 2) := by
        have h2 : (γ - 1) ^ 2 < (2 * Real.sqrt (2 * lam / κ)) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
        rw [show 4 * lam / (κ / 2) = 2 ^ 2 * (2 * lam / κ) by field_simp; ring]
        exact h2
      exact ((ObeliskV1.RecordSharpenings.fold_below hk2 hl hγ1 hD _ u).1 ⟨hr, hfam⟩).2
  rw [hlev, hu0]; rfl

/-! ### A lower bound on each lattice, per unit of surface -/

/-- At an even split, per unit of surface, every cell is heard at a factor of at most `n/2` (the
value at the cell nearest A). -/
theorem surf_hearing_le_half (k : Fin n) :
    hearing (coneK (n := n) (1 / 2)) volP (wA n) k ≤ n / 2 := by
  rw [surf_hearing_half]
  have hn := n_pos_of k
  have hk := hq_ge k
  have hl := hq_le k
  have hn1 : (1:ℝ) ≤ n := by
    have : 0 < n := by have := k.isLt; omega
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity)]
  -- `q² − 2n² q + n² − 1/4 = (q − 1/2)(q − 2n² + 1/2) ≤ 0` on `1/2 ≤ q ≤ n − 1/2`
  have h2 : hq k - 2 * (n:ℝ) ^ 2 + 1 / 2 ≤ 0 := by nlinarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hk) h2]

/-- **Per unit of surface, no lit resting state below `1 + 2√(λ/(κ M))`** when every cell's factor
is at most `M`: on each lattice, at every split, every resting state is silence while
`γ < 1 + 2√(λ/(κ M))`. -/
theorem dens_no_lit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hκ : 0 < κ) (hl : 0 < lam) {M : ℝ}
    (hM : 0 < M) (hc : ∀ k, hearing (coneK (n := n) p) volP (wA n) k ≤ M) (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 + 2 * Real.sqrt (lam / (κ * M))) {e : ConeSwitch.Place n → ℝ}
    (hfix : (densSys n p hκ hl γ).sendMap e = e) : e = 0 := by
  have he : ∀ x, 0 ≤ e x := fun x => by
    rw [← hfix]; exact answer_nonneg hγ0 _
  by_contra hne
  have hn : 0 < n := by
    obtain ⟨x, -⟩ : ∃ x, e x ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    exact Nat.pos_of_ne_zero fun h => by subst h; exact x.1.1.elim0
  have : Nonempty (ConeSwitch.Place n) := ObeliskV1.ConeWithStores.place_nonempty hn
  obtain ⟨x0, hx0⟩ := Finite.exists_max e
  set U := e x0
  have hU : 0 < U := by
    obtain ⟨x, hx⟩ : ∃ x, e x ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    exact lt_of_lt_of_le (lt_of_le_of_ne (he x) (Ne.symm hx)) (hx0 x)
  set sb := κ * (U * M) / (κ * (U * M) + lam)
  -- every resting share is at most `sb`
  have hρ : ∀ k, (famPatch hκ hl).restShare
      ((countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals e k) ≤ sb := by
    intro k
    have hI0 : 0 ≤ (countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals e k := by
      rw [countSys_arrivals]; exact div_nonneg (arrive_nonneg (coneK_nonneg h0 h1) volP_pos he k)
        (area_pos k).le
    have hI : (countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals e k ≤
        U * M := by
      rw [countSys_arrivals]
      have h1' : arrive (coneK p) volP e k ≤ U * reach (coneK p) volP k := by
        unfold arrive reach; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => by
          have := mul_nonneg (volP_pos x).le (coneK_nonneg h0 h1 x k)
          nlinarith [hx0 x]
      have h2' : U * reach (coneK p) volP k / area n k = U * hearing (coneK (n := n) p) volP (wA n) k := by
        unfold hearing wA; have := (area_pos k).ne'; field_simp
      calc arrive (coneK p) volP e k / area n k ≤ U * reach (coneK p) volP k / area n k :=
            div_le_div_of_nonneg_right h1' (area_pos k).le
        _ = _ := h2'
        _ ≤ U * M := mul_le_mul_of_nonneg_left (hc k) hU.le
    rw [famPatch_restShare hκ hl hI0]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hI hκ.le]
  -- what the fullest place hears is at most `sb · U`
  have hh : ∑ y, sharedT (coneK p) volP (fun k => (famPatch hκ hl).restShare
      ((countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals e k)) x0 y *
        e y ≤ sb * U := by
    calc _ ≤ ∑ y, sharedT (coneK p) volP (fun k => (famPatch hκ hl).restShare
          ((countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals e k))
            x0 y * U :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hx0 y)
            (sharedT_nonneg (coneK_nonneg h0 h1) volP_pos (fun k => ((famPatch hκ hl).h01 _).1) x0 y)
      _ = (∑ k, coneK p x0 k * (famPatch hκ hl).restShare
          ((countSys (coneK p) volP (area n) (fun _ => famPatch hκ hl) (answer γ)).arrivals e k)) * U := by
          rw [← Finset.sum_mul, sharedT_right (coneK_nonneg h0 h1) volP_pos]
      _ ≤ sb * U := by
          apply mul_le_mul_of_nonneg_right _ hU.le
          have := sum_rho_le (coneK_nonneg h0 h1) (coneK_lossless p) hρ x0
          calc _ = _ := Finset.sum_congr rfl fun k _ => by ring
            _ ≤ sb := this
  have hfx := congrFun hfix x0
  unfold densSys at hfx
  rw [countSys_sendMap (coneK_nonneg h0 h1) volP_pos area_pos _ _ he] at hfx
  change answer γ (_ + 0) = U at hfx
  rw [add_zero] at hfx
  have hle : U ≤ answer γ (sb * U) := calc
    U = _ := hfx.symm
    _ ≤ answer γ (sb * U) := answer_mono hγ0 hh
  have hsb : 0 < sb := by positivity
  rw [answer_of_pos (by positivity), le_div_iff₀ (by positivity)] at hle
  -- `U (sb U + 1) ≤ γ sb U`, i.e. `κ U² M + κ U M + λ ≤ γ κ U M`, so `γ ≥ U + 1 + λ/(κ M U) ≥ 1 + 2q`
  set q := Real.sqrt (lam / (κ * M)) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : κ * M * q ^ 2 = lam := by
    rw [hqdef, Real.sq_sqrt (by positivity)]; field_simp
  have hden : 0 < κ * (U * M) + lam := by positivity
  have key : κ * (U * M) * U + κ * (U * M) + lam ≤ γ * (κ * (U * M)) := by
    have e1 : U * (sb * U + 1) = U * (κ * (U * M) * U + κ * (U * M) + lam) / (κ * (U * M) + lam) := by
      simp only [sb]; field_simp; ring
    have e2 : γ * (sb * U) = U * (γ * (κ * (U * M))) / (κ * (U * M) + lam) := by
      simp only [sb]; field_simp
    rw [e1, e2, div_le_div_iff_of_pos_right hden] at hle
    exact le_of_mul_le_mul_left hle hU
  have hkm : 0 < κ * M := by positivity
  -- divide by `κ M U`: `U² + U + q² ≤ γ U`
  have key2 : U ^ 2 + U + q ^ 2 ≤ γ * U := by
    have : κ * M * (U ^ 2 + U + q ^ 2) ≤ κ * M * (γ * U) := by nlinarith
    exact le_of_mul_le_mul_left this hkm
  nlinarith [sq_nonneg (U - q)]

/-- **At an even split, per unit of surface, on `n` cells: silence only while
`γ < 1 + 2√(2λ/(κ n))`.** With `dens_lit_half`, the least gain with a lit resting state on `n`
cells lies between `1 + 2√(2λ/(κ n))` and `1 + 2√(2λ/κ)`. -/
theorem dens_no_lit_half (hn : 0 < n) (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 + 2 * Real.sqrt (2 * lam / (κ * n))) {e : ConeSwitch.Place n → ℝ}
    (hfix : (densSys n (1 / 2) hκ hl γ).sendMap e = e) : e = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : lam / (κ * (n / 2)) = 2 * lam / (κ * n) := by field_simp
  exact dens_no_lit (by norm_num) (by norm_num) hκ hl (by positivity : (0:ℝ) < n / 2)
    surf_hearing_le_half hγ0 (by rw [h]; exact hγ) hfix

end dens

/-! ## 5. The store counting per unit of feed: the least gain is exact for every shape -/

section feed
open ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.InteriorStore ObeliskV1.CoupledMemory
variable {X S : Type*} [Fintype X] [Fintype S] {κ lam γ : ℝ}

/-- **Per unit of feed (C-070's `sharedSys`), no lit resting state of any shape below
`1 + 2√(λ/κ)`**, on any lossless medium with positive place weights. (C-070 proves this for level
resting states; here a lit resting state of any shape gives a level one: its fullest value is a
level sending pushed up, and the level sendings are returned level.) -/
theorem feed_no_lit [Nonempty X] {M : X → S → ℝ} (hM : ∀ x k, 0 ≤ M x k) (hL : Lossless M)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 + 2 * Real.sqrt (lam / κ)) {e : X → ℝ}
    (hfix : (sharedSys M a (famPatch hκ hl) (answer γ)).sendMap e = e) : e = 0 := by
  set W := sharedSys M a (famPatch hκ hl) (answer γ) with hW
  have he : ∀ x, 0 ≤ e x := fun x => by
    rw [← hfix]; exact answer_nonneg hγ0 _
  by_contra hne
  obtain ⟨x0, hx0⟩ := Finite.exists_max e
  set U := e x0
  have hU : 0 < U := by
    obtain ⟨x, hx⟩ : ∃ x, e x ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    exact lt_of_lt_of_le (lt_of_le_of_ne (he x) (Ne.symm hx)) (hx0 x)
  have hmono : Monotone W.sendMap :=
    System.sendMap_mono (fun x k => div_nonneg (mul_nonneg (ha x).le (hM x k)) (reach_nonneg hM ha k))
      (fun k x => hM x k) (fun _ => clamp01_monotone) (fun _ => answer_mono hγ0)
  set φ : ℝ → ℝ := fun u => answer γ ((famPatch hκ hl).sentBack u) with hφ
  have hlev : ∀ u, W.sendMap (fun _ => u) = fun _ => φ u := fun u =>
    sharedSys_level hM hL ha (famPatch hκ hl) (answer γ) u
  have hφm : Monotone φ := fun u v h => answer_mono hγ0 ((famPatch hκ hl).sentBack_mono clamp01_monotone h)
  -- the fullest value is a level sending pushed up
  have hφU : U ≤ φ U := by
    have h1 : W.sendMap e x0 ≤ W.sendMap (fun _ => U) x0 := hmono (fun x => hx0 x) x0
    rw [hfix, hlev] at h1
    exact h1
  have hγpos : 0 < γ := by
    rcases hγ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : φ U = 0 := by
        show answer γ _ = 0
        rw [← h]
        exact zero_mul _
      linarith
  have hφγ : φ γ ≤ γ := (answer_lt hγpos _).le
  have hUγ : U ≤ γ := hφU.trans (answer_lt hγpos _).le
  obtain ⟨g1, -, g3, -⟩ := gfpBox_spec hφm hφU hφγ hUγ
  set u := gfpBox φ U γ
  have hfixu : W.sendMap (fun _ => u) = fun _ => u := by rw [hlev, g3]
  have hu0 : u = 0 := by
    rcases le_total γ 1 with hγ1 | hγ1
    · exact (shared_fold_low hM hL ha hκ hl hγ0 hγ1 u).1 hfixu
    · have hs := Real.sqrt_nonneg (lam / κ)
      have hD : (γ - 1) ^ 2 < 4 * lam / κ := by
        have h2 : (γ - 1) ^ 2 < (2 * Real.sqrt (lam / κ)) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
        rw [show 4 * lam / κ = 2 ^ 2 * (lam / κ) by ring]
        exact h2
      exact (shared_fold_below hM hL ha hκ hl hγ1 hD u).1 hfixu
  linarith

end feed

end

end ObeliskV1.ReplyConservation
