import Mathlib
import ObeliskV6.Analysis.V1.ConeSwitch
import ObeliskV6.Analysis.V1.WholeSystemRuns

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ConeWithStores.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The cone with its stores: the cone's own cast geometry as a whole system whose patches harden
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #172**. Brief and results: `records/runs/20261112-cone-with-stores/brief.md`,
`records/runs/20261112-cone-with-stores/RESULTS.md`. In the build root since 2026-11-13 (brought in by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.ConeWithStores`; axioms in
`check/ConeWithStoresAxioms.lean`. It uses `Obelisk.ConeSwitch` (C-057: the lattice, `coneK`,
`coneA`, `placeT`, `lattice_arrival`) and `Obelisk.WholeSystemRuns` (C-056, and through it C-052's
`Obelisk.WholeSystem` and C-051 item 7's fold in `Obelisk.RecordSharpenings`), and changes none.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding, and
every theorem is a research consequence with proof status only. The standing assumptions are
examples chosen to isolate the geometry, not claims of the theory: one flat slice (C-057's
lattice, `n` surface cells, places weighted by area `coneA`, sharp casting `coneK p`); every patch
the same patch; every place the same answer; no drive; in the runs, every place the same rate.
The store law (C-045), the answer law and the places' relaxation law (C-049) are unapproved laws
used as hypotheses. Nothing here is read as, or measures, activation. No meaning is proposed for
any held item or for the 45° angle. No law is chosen. No definition is motivated by Canonicle or
any other application.

## The tables (statement 1)

What place `z` sends reaches patch `k` with weight `K z k = c · coneA z · coneK p z k`, and what
patch `k` sends back reaches place `z` with weight `R k z = coneK p z k / (c n)`, for a scale
`c > 0`. With every patch sending back the same share `σ`, the whole system's return is exactly
C-057's weighted round trip `placeT (coneK p) coneA (1/n) σ`, for every `c` (`returnAt_uniform`,
`sendMap_uniform`). The scale `c` is not fixed by that agreement: it says how large the arrivals
are that a store sees, and once stores set the shares it matters. With `c = 1/n` the arrivals
are C-054's arrival line per unit length of surface (`arrivals_level`, `lattice_arrival`).

## What is proved (plain words)

* **Even split, level in, level out** (`half_level`). At `p = 1/2` a level sending `u` arrives
  as the same amount `c n u / 2` at every patch, every store rests at the same level, and what
  comes back to every place is the same: the sending returned is level with value
  `g (sentBack (c n u / 2) / (c n))`.
* **The level resting states are the memory family's** (`level_fixed_iff`, `level_fixed_iff_rest`).
  With C-045's family store (rate `κ`, loss `λ`, share equal to the store) and C-049's answer
  `γ b / (1 + b)`, the level sending `u` rests exactly when the one-place family with constants
  `κ' = c n κ`, `λ`, `γ' = γ / 2` rests at sending `u / 2`. So (`level_fixed_low`,
  `level_fixed_below`, `level_fixed_at`, `level_fixed_above`): below the gain
  `γ = 2 + 4 √(λ / (c n κ))` only silence is a level resting state; at it one more; above it
  exactly two more, at `u = 2 e_mid` and `u = 2 e_up` of the family.
* **Where they sit** (`greatest_level`, `cone_greatest_level`, `cone_greatest_above`,
  `cone_greatest_below`, `cone_least`, `cone_only_silence_below`, `cone_memory_above`). At an even
  split C-052's greatest resting state is level (any order-preserving map that sends level to
  level, with a level top, has a level greatest fixed point). So it is the upper level state above
  the fold, and silence below it; below the fold silence is the only resting state of the whole
  cone, level or not. Above the fold every resting state lies between silence and the upper level
  state; whether a resting state that is not level exists there is not settled here.
* **Uneven split** (`uneven_not_level`, `uneven_level_fixed_iff`). For `p ≠ 1/2` with
  `0 < p < 1`, `n ≥ 2`, a store whose resting share is positive under positive arrivals and an
  answer strictly increasing on non-negative returns, a level non-zero sending is not returned
  level (the two corner places of the diagonal get different returns). So for the memory family
  silence is the only level resting state.
* **Runs** (`step_lift`, `run_lift`, `level_run_level`, `stepBound_fam`, `inBox_fam`,
  `cone_upper_quarter`, `cone_lower_quarter`). At an even split, with every place the same rate,
  the step of C-056 maps the level state (sending `2 e`, stores `ρ`) to the level state built from
  the family's step from `(e, ρ)`: the level run is the family's run, coordinate for coordinate.
  The cone's step bound gives the family's; the family's upper and lower quarters apply to level
  starts.
-/

namespace ObeliskV1.ConeWithStores

open Finset Filter Topology
open ObeliskV1.ConeSwitch ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.InteriorStore
  ObeliskV1.CoupledMemory

set_option linter.unusedSectionVars false

noncomputable section

variable {n : ℕ}

/-! ## 1. The cone as a whole system -/

/-- ADDED candidate encoding, adopts nothing. **The cone as a whole system** (C-052's `System`):
places are C-057's lattice places, patches the `n` surface cells; place `z`'s sending reaches cell
`k` with weight `sc · coneA z · coneK p z k`; what cell `k` sends back reaches place `z` with weight
`coneK p z k / (sc n)`; every patch is `P`, every place answers `g`, no drive. -/
def coneSys (n : ℕ) (p sc : ℝ) (P : Patch) (g : ℝ → ℝ) : System (ConeSwitch.Place n) (Fin n) where
  K z k := sc * coneA z * coneK p z k
  R k z := coneK p z k / (sc * n)
  P _ := P
  g _ := g
  f _ := 0

/-- ADDED candidate encoding, adopts nothing. A patch that always sends back the same share `σ`
(its store plays no part): the uniform-share case of C-057. -/
def shareP (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : Patch where
  k := 0
  lam := 1
  r _ := σ
  hk := le_rfl
  hl := one_pos
  hc := continuous_const
  h01 _ := ⟨h0, h1⟩

theorem place_nonempty (hn : 0 < n) : Nonempty (ConeSwitch.Place n) := ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩⟩

theorem coneK_apply (p : ℝ) (z : ConeSwitch.Place n) (ψ : Fin n → ℝ) :
    ∑ k, coneK p z k * ψ k = p * ψ z.1.1 + (1 - p) * ψ z.1.2 := castK_apply p z.1 ψ

theorem Kw_nonneg {p sc : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 ≤ sc) (z : ConeSwitch.Place n) (k : Fin n) :
    0 ≤ sc * coneA z * coneK p z k :=
  mul_nonneg (mul_nonneg hsc (coneA_pos z).le) (castK_nonneg hp0 hp1 _ _)

/-- **Statement 1: with a uniform share the whole system's return is C-057's weighted round
trip**, for every scale `sc > 0` and every non-negative sending. -/
theorem returnAt_uniform (hn : 0 < n) {p sc σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (g : ℝ → ℝ) {e : ConeSwitch.Place n → ℝ} (he : 0 ≤ e) (z : ConeSwitch.Place n) :
    (coneSys n p sc (shareP σ h0 h1) g).returnAt e z =
      ∑ y, placeT (coneK p) coneA (1 / n) σ z y * e y := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsc' : sc ≠ 0 := hsc.ne'
  have harr : ∀ k, 0 ≤ (coneSys n p sc (shareP σ h0 h1) g).arrivals e k := fun k =>
    Finset.sum_nonneg fun y _ => mul_nonneg (Kw_nonneg hp0 hp1 hsc.le y k) (he y)
  unfold System.returnAt
  have hsb : ∀ k, ((coneSys n p sc (shareP σ h0 h1) g).P k).sentBack
      ((coneSys n p sc (shareP σ h0 h1) g).arrivals e k) =
        σ * (coneSys n p sc (shareP σ h0 h1) g).arrivals e k := fun k =>
    (shareP σ h0 h1).sentBack_of_nonneg (harr k)
  simp only [hsb]
  simp only [placeT, ObeliskV1.SurfaceLoop.loopM, System.arrivals, coneSys, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- **Statement 1 for the map**: on non-negative sendings the whole system's map is C-057's loop
map `loopMap (placeT (coneK p) coneA (1/n) σ) 0 g` (the map of `ConeSwitch.cone_switch_iff`). -/
theorem sendMap_uniform (hn : 0 < n) {p sc σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsc : 0 < sc)
    (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (g : ℝ → ℝ) {e : ConeSwitch.Place n → ℝ} (he : 0 ≤ e) :
    (coneSys n p sc (shareP σ h0 h1) g).sendMap e =
      ObeliskV1.SurfaceLoop.loopMap (placeT (coneK p) coneA (1 / n) σ) 0 g e := by
  funext z
  simp only [System.sendMap, ObeliskV1.SurfaceLoop.loopMap, returnAt_uniform hn hp0 hp1 hsc h0 h1 g he]
  rfl

/-! ## 2. Level sendings -/

/-- The area-weighted cast onto cell `k` is `n` times C-054's arrival line at the cell's middle. -/
theorem coneA_coneK_sum (hn : 0 < n) (p : ℝ) (k : Fin n) :
    ∑ z : ConeSwitch.Place n, coneA z * coneK p z k =
      n * ObeliskV1.ArrivalProfile.sharpDensity p (mid n k) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := lattice_arrival hn p k
  have hs : ∑ z : ConeSwitch.Place n, coneA z * coneK p z k = ∑ z, tri z * castK p z k :=
    sum_place (fun z => tri z * castK p z k) fun z hz => by
      unfold tri
      simp [show ¬ z.2 < z.1 from fun h' => hz h'.le, show ¬ z.2 = z.1 from fun h' => hz h'.le]
  rw [hs, ← h]
  field_simp

/-- **What a level sending `u` brings to cell `k`**: `sc · n · u` times C-054's arrival line. -/
theorem arrivals_level (hn : 0 < n) (p sc : ℝ) (P : Patch) (g : ℝ → ℝ) (u : ℝ) (k : Fin n) :
    (coneSys n p sc P g).arrivals (fun _ => u) k =
      sc * n * u * ObeliskV1.ArrivalProfile.sharpDensity p (mid n k) := by
  simp only [System.arrivals, coneSys]
  rw [show ∑ x : ConeSwitch.Place n, sc * coneA x * coneK p x k * u =
      sc * u * ∑ x : ConeSwitch.Place n, coneA x * coneK p x k by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
  rw [coneA_coneK_sum hn]
  ring

theorem sharpDensity_half (ρ : ℝ) : ObeliskV1.ArrivalProfile.sharpDensity (1 / 2) ρ = 1 / 2 := by
  unfold ObeliskV1.ArrivalProfile.sharpDensity; ring

/-- **What returns to place `z` from a level sending `u`**, at any split: the two cast points'
patches each send back at rest for their own arrivals, read with the shares `p` and `1 − p`. -/
theorem returnAt_level (hn : 0 < n) (p sc : ℝ) (P : Patch) (g : ℝ → ℝ) (u : ℝ) (z : ConeSwitch.Place n) :
    (coneSys n p sc P g).returnAt (fun _ => u) z =
      (p * P.sentBack (sc * n * u * ObeliskV1.ArrivalProfile.sharpDensity p (mid n z.1.1)) +
        (1 - p) * P.sentBack (sc * n * u * ObeliskV1.ArrivalProfile.sharpDensity p (mid n z.1.2))) /
          (sc * n) := by
  unfold System.returnAt
  simp only [arrivals_level hn]
  simp only [coneSys]
  rw [← coneK_apply p z (fun k => P.sentBack (sc * n * u *
    ObeliskV1.ArrivalProfile.sharpDensity p (mid n k))), Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Statement 2: at an even split a level sending is returned level**, with value
`g (sentBack (sc n u / 2) / (sc n))`, a function of the one number `u`. -/
theorem half_level (hn : 0 < n) (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (u : ℝ) :
    (coneSys n (1 / 2) sc P g).sendMap (fun _ => u) =
      fun _ => g (P.sentBack (sc * n * u / 2) / (sc * n)) := by
  funext z
  simp only [System.sendMap, returnAt_level hn, sharpDensity_half]
  simp only [coneSys]
  congr 1
  rw [show sc * n * u * (1 / 2) = sc * n * u / 2 by ring]
  ring

/-! ## 3. The memory family's store and answer: the level resting states -/

/-- ADDED candidate encoding, adopts nothing. The effective store rate of the level cone,
`κ' = sc · n · κ` (with `sc = 1/n`, `κ' = κ`). -/
def kEff (n : ℕ) (sc κ : ℝ) : ℝ := sc * n * κ

theorem kEff_pos (hn : 0 < n) {sc κ : ℝ} (hsc : 0 < sc) (hκ : 0 < κ) : 0 < kEff n sc κ := by
  unfold kEff
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

variable {κ lam γ sc : ℝ}

/-- The family patch at rest under the level arrivals `sc n u / 2`, read back per `sc n`: the
family's `plainRest κ' (u/2) λ · (u/2)`. -/
theorem fam_sentBack_eq (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) {u : ℝ}
    (hu : 0 ≤ u) :
    (famPatch hκ hl).sentBack (sc * n * u / 2) / (sc * n) =
      plainRest (kEff n sc κ) (u / 2) lam * (u / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI : 0 ≤ sc * n * u / 2 := by positivity
  rw [(famPatch hκ hl).sentBack_of_nonneg hI, famPatch_restStore hκ hl hI]
  obtain ⟨h0, h1⟩ := plainRest_mem' hκ hl hI
  show clamp01 (plainRest κ (sc * n * u / 2) lam) * (sc * n * u / 2) / (sc * n) = _
  rw [clamp01_of_mem h0 h1]
  unfold plainRest kEff
  have hsn : sc * (n : ℝ) ≠ 0 := by positivity
  have hd : κ * (sc * n * u / 2) + lam ≠ 0 := by positivity
  have hd' : sc * n * κ * (u / 2) + lam ≠ 0 := by positivity
  field_simp

theorem answer_half (γ b : ℝ) : answer γ b = 2 * answer (γ / 2) b := by
  unfold answer; ring

/-- **Statement 3: at an even split the level resting states of the cone are the family's.** The
level sending `u` rests in the cone with constants `(κ, λ, γ)` exactly when `u/2` rests in the
one-place family `famSystem` with constants `(κ' = sc n κ, λ, γ/2)`. -/
theorem level_fixed_iff (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    (u : ℝ) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)).sendMap (fun _ => u / 2) = fun _ => u / 2 := by
  have hlev := half_level hn sc (famPatch hκ hl) (answer γ) u
  have z0 : ConeSwitch.Place n := ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩
  constructor
  · intro h
    have hval : answer γ ((famPatch hκ hl).sentBack (sc * n * u / 2) / (sc * n)) = u :=
      congrFun (hlev.symm.trans h) z0
    have hu : 0 ≤ u := hval ▸ answer_nonneg hγ _
    funext v
    cases v
    rw [fam_sendMap (kEff_pos hn hsc hκ) hl (by positivity : (0 : ℝ) ≤ (fun _ => u / 2) ())]
    rw [fam_sentBack_eq hn hsc hκ hl hu, answer_half] at hval
    show answer (γ / 2) (plainRest (kEff n sc κ) (u / 2) lam * (u / 2)) = u / 2
    linarith
  · intro h
    have hval := congrFun h ()
    have hu2 : 0 ≤ u / 2 := by
      rw [← hval]; exact answer_nonneg (by positivity) _
    rw [fam_sendMap (kEff_pos hn hsc hκ) hl hu2] at hval
    rw [hlev]
    funext z
    rw [fam_sentBack_eq hn hsc hκ hl (by linarith), answer_half]
    rw [hval]; ring

/-- **Statement 3 in the family's rest form**: the level sending `u` rests exactly when there is a
store `ρ` with `(ρ, u/2)` a rest of C-049's family with constants `(κ', λ, γ/2)`. -/
theorem level_fixed_iff_rest (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 ≤ γ) (u : ℝ) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      ∃ ρ, plainRate (kEff n sc κ) (u / 2) lam ρ = 0 ∧ answer (γ / 2) (ρ * (u / 2)) = u / 2 := by
  have hk' := kEff_pos hn hsc hκ
  rw [level_fixed_iff hn hsc hκ hl hγ]
  constructor
  · intro h
    have hval := congrFun h ()
    have hu2 : 0 ≤ u / 2 := by rw [← hval]; exact answer_nonneg (by positivity) _
    rw [fam_sendMap hk' hl hu2] at hval
    exact ⟨_, (plain_rest_iff (by positivity)).2 rfl, hval⟩
  · rintro ⟨ρ, h1, h2⟩
    have hu2 : 0 ≤ u / 2 := by rw [← h2]; exact answer_nonneg (by positivity) _
    have hρ := (plain_rest_iff (by positivity)).1 h1
    funext v
    cases v
    rw [fam_sendMap hk' hl hu2]
    rw [← hρ]; exact h2

/-- **The fold, low gain**: for `0 ≤ γ ≤ 2` only silence is a level resting state. -/
theorem level_fixed_low (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 2) (u : ℝ) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      u = 0 := by
  rw [level_fixed_iff_rest hn hsc hκ hl hγ0]
  constructor
  · rintro ⟨ρ, h1, h2⟩
    have := (ObeliskV1.RecordSharpenings.rest_low_gain (kEff_pos hn hsc hκ) hl (by positivity)
      (by linarith) h1 h2).2
    linarith
  · rintro rfl
    exact ⟨0, by simp [plainRate], by simp [answer_of_nonpos]⟩

/-- **The fold, below the threshold** (C-051 item 7's `fold_below`): for `γ ≥ 2` with
`(γ/2 − 1)² < 4λ/κ'`, only silence is a level resting state. -/
theorem level_fixed_below (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : (γ / 2 - 1) ^ 2 < 4 * lam / kEff n sc κ) (u : ℝ) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      u = 0 := by
  rw [level_fixed_iff_rest hn hsc hκ hl (by linarith)]
  constructor
  · rintro ⟨ρ, h1, h2⟩
    have := ((ObeliskV1.RecordSharpenings.fold_below (kEff_pos hn hsc hκ) hl (by linarith) hD ρ
      (u / 2)).1 ⟨h1, h2⟩).2
    linarith
  · rintro rfl
    exact ⟨0, by simp [plainRate], by simp [answer_of_nonpos]⟩

/-- **The fold, at the threshold** (`fold_at`): one further level resting state, `u = γ/2 − 1`. -/
theorem level_fixed_at (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : (γ / 2 - 1) ^ 2 = 4 * lam / kEff n sc κ) (u : ℝ) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      u = 0 ∨ u = γ / 2 - 1 := by
  have hk' := kEff_pos hn hsc hκ
  rw [level_fixed_iff_rest hn hsc hκ hl (by linarith)]
  constructor
  · rintro ⟨ρ, h1, h2⟩
    rcases (ObeliskV1.RecordSharpenings.fold_at hk' hl (by linarith) hD ρ (u / 2)).1 ⟨h1, h2⟩ with
      ⟨-, h⟩ | ⟨h, -⟩
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [plainRate], by simp [answer_of_nonpos]⟩
    · have hv : 0 ≤ (γ / 2 - 1) / 2 := by linarith
      refine ⟨plainRest (kEff n sc κ) ((γ / 2 - 1) / 2) lam, ?_⟩
      have hρ : plainRest (kEff n sc κ) ((γ / 2 - 1) / 2) lam *
          (kEff n sc κ * ((γ / 2 - 1) / 2) + lam) = kEff n sc κ * ((γ / 2 - 1) / 2) := by
        have hA : kEff n sc κ * ((γ / 2 - 1) / 2) + lam ≠ 0 :=
          ne_of_gt (by have := mul_nonneg hk'.le hv; linarith)
        unfold plainRest; rw [div_mul_cancel₀ _ hA]
      exact (ObeliskV1.RecordSharpenings.fold_at hk' hl (by linarith) hD _ _).2
        (Or.inr ⟨by ring, hρ⟩)

/-- **The fold, above the threshold** (`fold_above`, read through C-056's `fam_fixed_iff`):
exactly silence, `2 e_mid` and `2 e_up` of the family with constants `(κ', λ, γ/2)`. -/
theorem level_fixed_above (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) (u : ℝ) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔
      u = 0 ∨ u = 2 * eMid (kEff n sc κ) lam (γ / 2) ∨ u = 2 * eUp (kEff n sc κ) lam (γ / 2) := by
  rw [level_fixed_iff hn hsc hκ hl (by linarith),
    fam_fixed_iff (kEff_pos hn hsc hκ) hl (by linarith) hD]
  constructor
  · rintro (h | h | h)
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · rintro (h | h | h)
    · left; linarith
    · right; left; linarith
    · right; right; linarith

/-! ## 4. Where they sit among C-052's least and greatest resting states -/

/-- **Mathematics only: an order-preserving map that sends level patterns to level patterns, with
a level top, has a level greatest fixed point.** -/
theorem greatest_level {X S : Type*} [Fintype X] [Fintype S] [Nonempty X] {W : System X S}
    {g0 : ℝ} (H : W.Hyp (fun _ => g0))
    (hlev : ∀ u, ∃ v, W.sendMap (fun _ => u) = fun _ => v) :
    ∃ m, W.greatest (fun _ => g0) = fun _ => m := by
  obtain ⟨-, hfix, -⟩ := System.least_greatest H
  set e := W.greatest (fun _ => g0) with he
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  have hle : e ≤ fun _ => e x0 := fun x => hx0 x (Finset.mem_univ x)
  obtain ⟨v, hv⟩ := hlev (e x0)
  have h1 : e ≤ fun _ => v := by
    rw [← hv]
    calc e = W.sendMap e := hfix.symm
      _ ≤ W.sendMap (fun _ => e x0) := H.mono hle
  have hbox := System.fixed_in_box H hfix
  have hup : (fun _ => e x0) ≤ W.sendMap (fun _ => e x0) := by
    rw [hv]; exact fun _ => h1 x0
  have hge := (gfpBox_spec H.mono (System.bot_le_map H) (System.map_le_top H)
    (System.bot_le_top H)).2.2.2 (fun _ => e x0) (fun _ => hbox.1 x0) (fun _ => hbox.2 x0) hup
  exact ⟨e x0, le_antisymm hle hge⟩

/-- The standing hypotheses of C-052 for the cone with the family's patch and answer. -/
theorem coneHyp (hsc : 0 < sc) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 < γ) : (coneSys n p sc (famPatch hκ hl) (answer γ)).Hyp (fun _ => γ) where
  K_nonneg z k := Kw_nonneg hp0 hp1 hsc.le z k
  R_nonneg k z := div_nonneg (castK_nonneg hp0 hp1 _ _) (by positivity)
  hardens _ := clamp01_monotone
  g_mono _ := answer_mono hγ.le
  g_nonneg _ y := answer_nonneg hγ.le y
  g_le _ y := (answer_lt hγ y).le

/-- **At an even split the cone's greatest resting state is level.** -/
theorem cone_greatest_level (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 < γ) :
    ∃ m, (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) = fun _ => m := by
  have := place_nonempty hn
  exact greatest_level (coneHyp (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ)
    fun u => ⟨_, half_level hn sc (famPatch hκ hl) (answer γ) u⟩

/-- **With no drive the cone's least resting state is silence** (C-052's `least_eq_zero`), at any
split. -/
theorem cone_least (hsc : 0 < sc) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 < γ) : (coneSys n p sc (famPatch hκ hl) (answer γ)).least (fun _ => γ) = 0 :=
  System.least_eq_zero (coneHyp hsc hp0 hp1 hκ hl hγ) rfl fun _ => by
    simp [coneSys, answer_of_nonpos]

/-- **Above the fold the cone's greatest resting state is the upper level state** `2 e_up`. -/
theorem cone_greatest_above (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) =
      fun _ => 2 * eUp (kEff n sc κ) lam (γ / 2) := by
  have hγ0 : 0 < γ := by linarith
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ0
  obtain ⟨m, hm⟩ := cone_greatest_level hn hsc hκ hl hγ0
  obtain ⟨-, hg, hall⟩ := System.least_greatest H
  rw [hm] at hg
  have hup : (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap
      (fun _ => 2 * eUp (kEff n sc κ) lam (γ / 2)) = fun _ => 2 * eUp (kEff n sc κ) lam (γ / 2) :=
    (level_fixed_above hn hsc hκ hl hγ hD _).2 (Or.inr (Or.inr rfl))
  have hge := (hall _ hup).2
  rw [hm] at hge
  have z0 : ConeSwitch.Place n := ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩
  have hge' : 2 * eUp (kEff n sc κ) lam (γ / 2) ≤ m := hge z0
  obtain ⟨hm0, hmu⟩ := fold_facts (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD
  rw [hm]
  rcases (level_fixed_above hn hsc hκ hl hγ hD m).1 hg with h | h | h
  · exfalso; linarith
  · exfalso; linarith
  · rw [h]

/-- **Below the fold (or at low gain) the cone's greatest resting state is silence.** -/
theorem cone_greatest_below (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    (hD : γ ≤ 2 ∨ (2 ≤ γ ∧ (γ / 2 - 1) ^ 2 < 4 * lam / kEff n sc κ)) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) = 0 := by
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ
  obtain ⟨m, hm⟩ := cone_greatest_level hn hsc hκ hl hγ
  obtain ⟨-, hg, -⟩ := System.least_greatest H
  rw [hm] at hg ⊢
  have : m = 0 := by
    rcases hD with h | ⟨h2, h⟩
    · exact (level_fixed_low hn hsc hκ hl hγ.le h m).1 hg
    · exact (level_fixed_below hn hsc hκ hl h2 h m).1 hg
  rw [this]; rfl

/-- **Below the fold silence is the only resting state of the whole cone at an even split, level
or not.** -/
theorem cone_only_silence_below (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 < γ) (hD : γ ≤ 2 ∨ (2 ≤ γ ∧ (γ / 2 - 1) ^ 2 < 4 * lam / kEff n sc κ))
    (e : ConeSwitch.Place n → ℝ) :
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e ↔ e = 0 := by
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ
  obtain ⟨hl0, -, hall⟩ := System.least_greatest H
  constructor
  · intro he
    have := hall e he
    rw [cone_least (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ,
      cone_greatest_below hn hsc hκ hl hγ hD] at this
    exact le_antisymm this.2 this.1
  · rintro rfl
    have := hl0
    rwa [cone_least (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ] at this

/-- **Above the fold every resting state of the cone lies between silence and the upper level
state, and the cone has memory** (C-052's least and greatest differ). -/
theorem cone_memory_above (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) :
    (∀ e, (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e →
      0 ≤ e ∧ e ≤ fun _ => 2 * eUp (kEff n sc κ) lam (γ / 2)) ∧
    (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).least (fun _ => γ) ≠
      (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).greatest (fun _ => γ) := by
  have hγ0 : 0 < γ := by linarith
  have H := coneHyp (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ0
  obtain ⟨-, -, hall⟩ := System.least_greatest H
  rw [cone_least (n := n) (p := 1 / 2) hsc (by norm_num) (by norm_num) hκ hl hγ0, cone_greatest_above hn hsc hκ hl hγ hD]
    at hall ⊢
  refine ⟨hall, fun h => ?_⟩
  obtain ⟨hm0, hmu⟩ := fold_facts (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD
  have := congrFun h (⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩ : ConeSwitch.Place n)
  simp only [Pi.zero_apply] at this
  linarith

/-! ## 5. Uneven split: a level sending is not returned level -/

/-- A patch whose resting share is positive under positive arrivals sends back strictly more under
strictly more arrivals (under hardening). -/
theorem sentBack_strict (P : Patch) (hr : Monotone P.r)
    (hpos : ∀ I, 0 < I → 0 < P.r (P.restStore I)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    P.sentBack a < P.sentBack b := by
  rw [P.sentBack_of_nonneg ha.le, P.sentBack_of_nonneg (ha.trans hab).le]
  have h1 : P.restShare a ≤ P.restShare b := P.restShare_mono hr hab.le
  have h2 := hpos a ha
  change P.r (P.restStore a) ≤ P.r (P.restStore b) at h1
  nlinarith

/-- **Statement 5: away from an even split a level non-zero sending is not returned level.**
Hypotheses: `n ≥ 2`; `0 < p < 1`, `p ≠ 1/2`; `sc > 0`; the patch hardens and its resting share is
positive under positive arrivals; the answer is strictly increasing on non-negative returns;
`u > 0`. The two corner places `(0, 0)` and `(1, 1)` of the diagonal get different returns. -/
theorem uneven_not_level (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2)
    (hsc : 0 < sc) (P : Patch) (hr : Monotone P.r) (hpos : ∀ I, 0 < I → 0 < P.r (P.restStore I))
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Ici 0)) {u : ℝ} (hu : 0 < u) :
    ¬ ∃ v, (coneSys n p sc P g).sendMap (fun _ => u) = fun _ => v := by
  rintro ⟨v, hv⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have e0 := congrFun hv (⟨(i0, i0), le_rfl⟩ : ConeSwitch.Place n)
  have e1 := congrFun hv (⟨(i1, i1), le_rfl⟩ : ConeSwitch.Place n)
  simp only [System.sendMap, returnAt_level hn0] at e0 e1
  simp only [coneSys, add_zero] at e0 e1
  set I0 := sc * n * u * ObeliskV1.ArrivalProfile.sharpDensity p (mid n i0) with hI0
  set I1 := sc * n * u * ObeliskV1.ArrivalProfile.sharpDensity p (mid n i1) with hI1
  rw [show p * P.sentBack I0 + (1 - p) * P.sentBack I0 = P.sentBack I0 by ring] at e0
  rw [show p * P.sentBack I1 + (1 - p) * P.sentBack I1 = P.sentBack I1 by ring] at e1
  have hsD : ∀ k : Fin n, 0 < ObeliskV1.ArrivalProfile.sharpDensity p (mid n k) := fun k => by
    obtain ⟨m0, m1⟩ := mid_mem hn0 k
    unfold ObeliskV1.ArrivalProfile.sharpDensity
    have : 0 < 1 - p := by linarith
    have : 0 < 1 - mid n k := by linarith
    positivity
  have hpos0 : 0 < I0 := by have := hsD i0; positivity
  have hpos1 : 0 < I1 := by have := hsD i1; positivity
  have hdiff : I1 - I0 = sc * u * (2 * p - 1) := by
    rw [hI0, hI1]
    unfold ObeliskV1.ArrivalProfile.sharpDensity mid
    simp only [i0, i1, Nat.cast_zero, Nat.cast_one]
    field_simp
    ring
  have hne : I0 ≠ I1 := by
    intro h
    have h2 : sc * u * (2 * p - 1) = 0 := by rw [← hdiff, h]; ring
    have : 2 * p - 1 ≠ 0 := fun h' => hp (by linarith)
    exact this ((mul_eq_zero.1 h2).resolve_left (by positivity))
  have hsn : 0 < sc * n := by positivity
  have hS0 := P.sentBack_nonneg I0
  have hS1 := P.sentBack_nonneg I1
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := sentBack_strict P hr hpos hpos0 h
    have := hg (show P.sentBack I0 / (sc * n) ∈ Set.Ici 0 from div_nonneg hS0 hsn.le)
      (show P.sentBack I1 / (sc * n) ∈ Set.Ici 0 from div_nonneg hS1 hsn.le)
      (div_lt_div_of_pos_right hs hsn)
    rw [e0, e1] at this; exact lt_irrefl _ this
  · have hs := sentBack_strict P hr hpos hpos1 h
    have := hg (show P.sentBack I1 / (sc * n) ∈ Set.Ici 0 from div_nonneg hS1 hsn.le)
      (show P.sentBack I0 / (sc * n) ∈ Set.Ici 0 from div_nonneg hS0 hsn.le)
      (div_lt_div_of_pos_right hs hsn)
    rw [e0, e1] at this; exact lt_irrefl _ this

theorem answer_strictMonoOn (hγ : 0 < γ) : StrictMonoOn (answer γ) (Set.Ici 0) :=
  fun _ ha _ hb hab => lt_of_not_ge fun h =>
    absurd ((answer_le_answer_iff hγ hb ha).1 h) (not_le.2 hab)

theorem famPatch_pos (hκ : 0 < κ) (hl : 0 < lam) (I : ℝ) (hI : 0 < I) :
    0 < (famPatch hκ hl).r ((famPatch hκ hl).restStore I) := by
  rw [famPatch_restStore hκ hl hI.le]
  obtain ⟨h0, h1⟩ := plainRest_mem' hκ hl hI.le
  show 0 < clamp01 (plainRest κ I lam)
  rw [clamp01_of_mem h0 h1]
  unfold plainRest
  positivity

/-- **Statement 5 for the memory family: away from an even split silence is the only level
resting state.** -/
theorem uneven_level_fixed_iff (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2)
    (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) (u : ℝ) :
    (coneSys n p sc (famPatch hκ hl) (answer γ)).sendMap (fun _ => u) = (fun _ => u) ↔ u = 0 := by
  have hn0 : 0 < n := by omega
  have z0 : ConeSwitch.Place n := ⟨(⟨0, hn0⟩, ⟨0, hn0⟩), le_rfl⟩
  constructor
  · intro h
    have hu : 0 ≤ u := by
      have := congrFun h z0
      rw [← this]; exact answer_nonneg hγ.le _
    rcases hu.lt_or_eq with hu | hu
    · exact absurd ⟨u, h⟩ (uneven_not_level hn hp0 hp1 hp hsc (famPatch hκ hl) clamp01_monotone
        (famPatch_pos hκ hl) (answer_strictMonoOn hγ) hu)
    · exact hu.symm
  · rintro rfl
    funext z
    simp only [System.sendMap, returnAt_level hn0]
    simp [coneSys, Patch.sentBack_zero, answer_of_nonpos]

/-! ## 6. Runs at an even split: the level run is the family's run (C-056) -/

/-- ADDED candidate encoding, adopts nothing. **The level state of the cone built from a state of
the one-place family**: every place sends `2 e`, every store is `ρ`, where `(e, ρ)` is the family's
state. -/
def lift (n : ℕ) (w : Unit ⊕ Unit → ℝ) : ConeSwitch.Place n ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => 2 * w (Sum.inl ())) (fun _ => w (Sum.inr ()))

/-- Every level state of the cone (every place `u`, every store `σ`) is a `lift`. -/
theorem level_eq_lift (u σ : ℝ) :
    (Sum.elim (fun _ => u) (fun _ => σ) : ConeSwitch.Place n ⊕ Fin n → ℝ) =
      lift n (Sum.elim (fun _ => u / 2) (fun _ => σ)) := by
  funext i
  cases i with
  | inl z => show u = 2 * (u / 2); ring
  | inr k => rfl

theorem continuous_lift : Continuous (lift n) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl z => exact continuous_const.mul (continuous_apply _)
  | inr k => exact continuous_apply _

/-- What returns to a place at level sendings `u` and level stores `σ`, at an even split. -/
theorem retState_level_half (hn : 0 < n) {sc : ℝ} (hsc : sc ≠ 0) (P : Patch) (g : ℝ → ℝ)
    (u σ : ℝ) (z : ConeSwitch.Place n) :
    (coneSys n (1 / 2) sc P g).retState (fun _ => u) (fun _ => σ) z = P.r σ * (u / 2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold System.retState
  simp only [arrivals_level hn, sharpDensity_half]
  simp only [coneSys]
  rw [show ∑ k, coneK (1 / 2) z k / (sc * n) * (P.r σ * (sc * n * u * (1 / 2))) =
      ∑ k, coneK (1 / 2) z k * (P.r σ * (u / 2)) from
    Finset.sum_congr rfl fun k _ => by field_simp]
  have h := coneK_apply (1 / 2) z (fun _ => P.r σ * (u / 2))
  rw [h]; ring

/-- The store's rate at a level sending `u`, at an even split. -/
theorem storeRateW_level_half (hn : 0 < n) (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (u : ℝ)
    (σ : Fin n → ℝ) (k : Fin n) :
    (coneSys n (1 / 2) sc P g).storeRateW (fun _ => u) σ k =
      storeRate P.k (sc * n * u / 2) P.lam P.r (σ k) := by
  unfold System.storeRateW
  rw [arrivals_level hn, sharpDensity_half]
  simp only [coneSys]
  congr 1
  ring_nf

/-- **Statement 6: at an even split, with every place the same rate `c0`, one step of the cone from
a level state is the level state of the family's step** with constants `(κ' = sc n κ, λ, γ/2)`. -/
theorem step_lift (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (γ h c0 : ℝ)
    (w : Unit ⊕ Unit → ℝ) :
    step (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0) (lift n w) =
      lift n (step (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) h (fun _ => c0) w) := by
  have hsl : sendOf (lift n w) = fun _ : ConeSwitch.Place n => 2 * w (Sum.inl ()) := rfl
  have hst : storeOf (lift n w) = fun _ : Fin n => w (Sum.inr ()) := rfl
  funext i
  cases i with
  | inl z =>
    have e1 : step (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0) (lift n w)
        (Sum.inl z) = 2 * w (Sum.inl ()) + h * (c0 * (answer γ
          (clamp01 (w (Sum.inr ())) * (2 * w (Sum.inl ()) / 2) + 0) - 2 * w (Sum.inl ()))) := by
      simp only [step, Sum.elim_inl, System.placeRateW]
      rw [hsl, hst, retState_level_half hn hsc.ne']
      rfl
    rw [e1]
    show _ = 2 * step (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) h (fun _ => c0) w (Sum.inl ())
    rw [fam_step_inl, answer_half γ]
    ring_nf
  | inr k =>
    have e2 : step (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0) (lift n w)
        (Sum.inr k) = w (Sum.inr ()) + h * storeRate κ (sc * n * (2 * w (Sum.inl ())) / 2) lam
          clamp01 (w (Sum.inr ())) := by
      simp only [step, Sum.elim_inr]
      rw [hsl, storeRateW_level_half hn]
      rfl
    rw [e2]
    show _ = step (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) h (fun _ => c0) w (Sum.inr ())
    rw [fam_step_inr]
    unfold storeRate kEff
    ring

/-- **Statement 6 for runs: the cone's run from a level state is the level state of the family's
run, at every step.** -/
theorem run_lift (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (γ h c0 : ℝ)
    (w0 : Unit ⊕ Unit → ℝ) (m : ℕ) :
    run (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0) (lift n w0) m =
      lift n (run (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) h (fun _ => c0) w0 m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [run_succ, run_succ, ih, step_lift hn hsc hκ hl]

/-- **A level start stays level at an even split** (every place the same rate). -/
theorem level_run_level (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (γ h c0 : ℝ)
    (u0 σ0 : ℝ) (m : ℕ) : ∃ u σ,
    run (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0)
      (Sum.elim (fun _ => u0) (fun _ => σ0)) m = Sum.elim (fun _ => u) (fun _ => σ) := by
  rw [level_eq_lift, run_lift hn hsc hκ hl]
  exact ⟨_, _, rfl⟩

/-- The cone's top store at an even split is the family's. -/
theorem topStore_eq (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) (k : Fin n) :
    System.topStore (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) k =
      System.topStore (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) () := by
  unfold System.topStore
  rw [arrivals_level hn, sharpDensity_half, fam_arrivals]
  show κ * (sc * n * γ * (1 / 2)) / lam = kEff n sc κ * (γ / 2) / lam
  unfold kEff
  ring

/-- **The cone's step bound gives the family's** (at an even split, every place the same rate):
the bound at cell `0` is the family's bound with `κ' = sc n κ`. -/
theorem stepBound_fam (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) {h c0 : ℝ}
    {L : Fin n → ℝ}
    (B : StepBound (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) h
      (fun _ => c0) L) :
    StepBound (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) h (fun _ => c0)
      (fun _ => L ⟨0, hn⟩) where
  h_nonneg := B.h_nonneg
  c_nonneg _ := B.c_nonneg ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩
  L_nonneg _ := B.L_nonneg _
  place_small _ := B.place_small ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩
  store_small _ := by
    have hb := B.store_small ⟨0, hn⟩
    rw [arrivals_level hn, sharpDensity_half] at hb
    rw [fam_arrivals]
    change h * (lam + κ * L ⟨0, hn⟩ * (sc * n * γ * (1 / 2))) ≤ 1 at hb
    show h * (lam + kEff n sc κ * L ⟨0, hn⟩ * (γ / 2)) ≤ 1
    unfold kEff
    linarith [show κ * L ⟨0, hn⟩ * (sc * n * γ * (1 / 2)) = sc * n * κ * L ⟨0, hn⟩ * (γ / 2) by
      ring]
  lip _ a b ha hab hb :=
    B.lip ⟨0, hn⟩ a b ha hab (le_of_le_of_eq hb (topStore_eq hn hsc hκ hl γ ⟨0, hn⟩).symm)

/-- **A level state in the cone's box is the lift of a state in the family's box.** -/
theorem inBox_fam (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) {w : Unit ⊕ Unit → ℝ}
    (hz : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) (lift n w)) :
    InBox (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) (fun _ => γ / 2) w := by
  obtain ⟨h0, h1⟩ := hz
  have z0 : ConeSwitch.Place n := ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · have := h0 (Sum.inl z0)
      change (0 : ℝ) ≤ 2 * w (Sum.inl ()) at this
      show (0 : ℝ) ≤ w (Sum.inl ())
      linarith
    · exact h0 (Sum.inr ⟨0, hn⟩)
  · rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · have := h1 (Sum.inl z0)
      change 2 * w (Sum.inl ()) ≤ γ at this
      show w (Sum.inl ()) ≤ γ / 2
      linarith
    · have := h1 (Sum.inr ⟨0, hn⟩)
      change w (Sum.inr ()) ≤ System.topStore
        (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) ⟨0, hn⟩ at this
      rw [topStore_eq hn hsc hκ hl γ] at this
      exact this

/-- **Statement 6 with C-056's upper quarter**: a level start of the cone in the box (sending
`2 e0`, stores `ρ0`) strictly above the family's middle state in both coordinates (`e0 > e_mid`,
`ρ0 > plainRest κ' e_mid λ`) converges to the upper level state (sending `2 e_up`, stores
`plainRest κ' e_up λ`), under the cone's step bound, a non-zero step and every place the same
non-zero rate. -/
theorem cone_upper_quarter (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {h c0 : ℝ} {L : Fin n → ℝ}
    (B : StepBound (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) h
      (fun _ => c0) L) (hh : h ≠ 0) (hc : c0 ≠ 0) {w0 : Unit ⊕ Unit → ℝ}
    (hz : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) (lift n w0))
    (h1 : eMid (kEff n sc κ) lam (γ / 2) < w0 (Sum.inl ()))
    (h2 : plainRest (kEff n sc κ) (eMid (kEff n sc κ) lam (γ / 2)) lam < w0 (Sum.inr ())) :
    Tendsto (run (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0) (lift n w0))
      atTop (𝓝 (lift n (zUp (kEff_pos hn hsc hκ) hl (γ / 2)))) := by
  have ht := fam_upper_quarter (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD
    (stepBound_fam hn hsc hκ hl B) hh (fun _ => hc) (inBox_fam hn hsc hκ hl hz) h1 h2
  have : run (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0) (lift n w0) =
      lift n ∘ run (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) h (fun _ => c0) w0 :=
    funext (run_lift hn hsc hκ hl γ h c0 w0)
  rw [this]
  exact (continuous_lift.tendsto _).comp ht

/-- **Statement 6 with C-056's lower quarter**: a level start strictly below the family's middle
state in both coordinates converges to silence. -/
theorem cone_lower_quarter (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 2 ≤ γ)
    (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {h c0 : ℝ} {L : Fin n → ℝ}
    (B : StepBound (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) h
      (fun _ => c0) L) (hh : h ≠ 0) (hc : c0 ≠ 0) {w0 : Unit ⊕ Unit → ℝ}
    (hz : InBox (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) (fun _ => γ) (lift n w0))
    (h1 : w0 (Sum.inl ()) < eMid (kEff n sc κ) lam (γ / 2))
    (h2 : w0 (Sum.inr ()) < plainRest (kEff n sc κ) (eMid (kEff n sc κ) lam (γ / 2)) lam) :
    Tendsto (run (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0) (lift n w0))
      atTop (𝓝 0) := by
  have ht := fam_lower_quarter (kEff_pos hn hsc hκ) hl (by linarith : 1 ≤ γ / 2) hD
    (stepBound_fam hn hsc hκ hl B) hh (fun _ => hc) (inBox_fam hn hsc hκ hl hz) h1 h2
  have : run (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)) h (fun _ => c0) (lift n w0) =
      lift n ∘ run (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)) h (fun _ => c0) w0 :=
    funext (run_lift hn hsc hκ hl γ h c0 w0)
  rw [this]
  have h0 : lift n (0 : Unit ⊕ Unit → ℝ) = 0 := by
    funext i; cases i with
    | inl z => show 2 * (0 : ℝ) = 0; ring
    | inr k => rfl
  rw [← h0]
  exact (continuous_lift.tendsto _).comp ht

/-! ## 7. The small exact case: `n = 2`, `sc = 1/2`, `κ = 1`, `λ = 3/4`, `γ = 6`

The effective family is C-049's example (`κ' = 1`, `λ = 3/4`, `γ' = 3`), whose rests are `0`,
`1/2`, `3/2` (C-052's `mem_fixed_iff`), so the cone's level resting states are `0`, `1`, `3`. -/

theorem example_level_one :
    (coneSys 2 (1 / 2) (1 / 2) (famPatch one_pos (by norm_num : (0 : ℝ) < 3 / 4)) (answer 6)).sendMap
      (fun _ => 1) = fun _ => 1 := by
  rw [half_level (by norm_num)]
  funext z
  rw [fam_sentBack_eq (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num : (0:ℝ) ≤ 1)]
  unfold plainRest kEff
  rw [answer_of_pos (by norm_num)]
  norm_num

theorem example_level_three :
    (coneSys 2 (1 / 2) (1 / 2) (famPatch one_pos (by norm_num : (0 : ℝ) < 3 / 4)) (answer 6)).sendMap
      (fun _ => 3) = fun _ => 3 := by
  rw [half_level (by norm_num)]
  funext z
  rw [fam_sentBack_eq (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num : (0:ℝ) ≤ 3)]
  unfold plainRest kEff
  rw [answer_of_pos (by norm_num)]
  norm_num

end

end ObeliskV1.ConeWithStores
