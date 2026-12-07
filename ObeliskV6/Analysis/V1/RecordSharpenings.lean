import ObeliskV6.Analysis.V1.SurfaceLoop
import ObeliskV6.Analysis.V1.CoupledMemory
import ObeliskV6.Analysis.V1.BalancedOrDriven

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/RecordSharpenings.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The research findings' candidate sharpenings of the records, checked

ADDED candidate encoding, adopts nothing.

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #165** (`records/runs/20261112-record-sharpenings/`). In the build root since
2026-11-13 (`Obelisk.lean` imports it as a module the trunk uses, tracker #211; outside it before):
`lake build` builds it, as does `lake build ObeliskV1.RecordSharpenings`; axioms
in `check/RecordSharpeningsAxioms.lean`. It imports `Obelisk.SurfaceLoop` (C-044),
`Obelisk.CoupledMemory` (C-049, hence `Obelisk.InteriorStore`, C-045) and
`Obelisk.BalancedOrDriven` (C-050, hence `Obelisk.DriftDiffusion`, C-046) and changes none of
them. Every definition here is an ADDED candidate encoding or a tool, and adopts nothing. Nothing
here is Will's, nothing here is theory text, no law is chosen, no meaning is proposed for any held
item, and nothing here is read as, or measures, activation. The responses of section 1 are
examples that show a dependence; they are not candidates for the theory's response. No definition
is motivated by Canonicle or any other application.

The statements checked are the candidate sharpenings in section 2 of
`records/runs/20261112-record-sharpenings/input/structure-FINDINGS.md`, as listed in that run's
`brief.md` (statements 1 to 9), with the reviewers' examples.

## Contents (plain words)

1. *Size just above the switch, one place* (C-044). Three responses in the record's class
   (`Response`): `γ y / (1 + y)` gives a lit state exactly `(γλ − 1)/λ`, linear in the distance
   past the switch; `γ y / √(1 + y²)` gives `√(γ²λ² − 1)/λ`, a square root; the reviewer's
   `γ y / (1 + √y + y)` gives a size between `ε²/((1+ε)²λ)` and `ε²/λ` with `ε = γλ − 1`, the
   square. In general (one place) the lit state `e` has `g(λe)/(λe) = 1/λ`, so how far `g(y)/y`
   has fallen below `γ` at `y = λe` is exactly `γ − 1/λ`: a fall like `y^p` gives `(λe)^p`
   proportional to the distance past the switch (`lit_pow_ge`, `lit_pow_le`).
2. *A bound below the switch* (C-044). With the record's weighting (`w T ≤ λ w`, `w > 0`) and
   `γλ < 1`, every driven state has `Σ w e ≤ γ Σ w f / (1 − γλ)`, strictly when some drive is
   positive; for one place `e ≤ γ f / (1 − γλ)`. An exact one-place state at `γλ = 0.999` is
   `99/1099` (less than a tenth) of the bound.
3. *The encoded round trip is a table of inner products* (C-044's `loopM`). Its quadratic form is
   never negative when `w ρ ≥ 0`, it vanishes exactly on sendings whose differences cancel at
   every patch (when `w ρ > 0`), and a sending that cancels at every patch never comes back.
4. *No second lit state* (C-044, C-049). Two states positive at every place coincide
   (`SurfaceLoop.fixed_unique`); without coupling between places there are several non-zero
   states (`diag_three_states`). The memory example's effective answer is outside the class:
   `e ↦ γ·ρ*(e)·e/(1 + ρ*(e)·e)`, with the share `ρ*` depending on the state, has equal
   `g(y)/y` at two levels, so it is no `Response` (`memEff_not_response`).
5. *The store's test without the uptake constant* (C-045). `(1 − ρ*)(κI + λ) = λ`, and `κI + λ`
   is the exact rate of return read from any run (`store_return_rate`, `store_test`).
6. *The memory family is a fold* (C-049). Below the threshold gain `1 + 2√(λ/κ)` only silence
   rests; at it, one further rest at the positive level `√(λ/κ)`; above it, two, separated by
   `√((γ − 1)² − 4λ/κ)`. Silence rests at every gain.
7. *A field read at the two ends can make a law that balances against nothing* (C-046). Rates
   `1 + Φᵢ Φⱼ²` on three places with field `(0, 1, 2)`; and even a rate that depends on the field
   only through its difference, `1 + max(Φⱼ − Φᵢ, 0)`, balances against nothing. What makes the
   collecting law balanced is the ratio condition `G(d) = G(−d)·e^{βd}` (`diffRate_balanced`),
   not the difference form.
8. *Balance is symmetry of the weighted one-step table* (C-046, C-050), for every step size
   `τ ≠ 0`, no positivity or step condition needed; at `τ = 0` it fails.
9. *Readings at two moments* (C-047). An inside of two parts read at one place: one moment cannot
   tell `(1, 0)` from `(0, 1)`; two moments under the law `(a, b) ↦ (a, 2b)` determine it. In
   general the stacked readings determine the inside exactly when the stacked map has zero
   kernel, and for an inside that does not change repeated moments add nothing.
10. *Caution (b)* (C-044 item 5). A self-sustaining lit state with no drive at all, fitted by a
   linear self-exciting form that sees only the local slope, is read as driven from outside.
-/

namespace ObeliskV1.RecordSharpenings

open Filter Topology Real
open ObeliskV1.SurfaceLoop

noncomputable section

/-! ## 0. One place -/

/-- On a single place, a state of the loop is a number `e` with `e = g(λ e + f)`. -/
theorem loopMap_unit_iff {g : ℝ → ℝ} (lam f : ℝ) (e : Unit → ℝ) :
    loopMap (fun _ _ => lam) (fun _ => f) g e = e ↔ e () = g (lam * e () + f) := by
  constructor
  · intro h; exact (congrFun h ()).symm.trans (by simp [loopMap])
  · intro h; funext u; cases u; simp [loopMap, h.symm]

/-! ## 1. Statement 1: size just above the switch -/

/-- A tool: the record's class from a quotient `φ` that equals `g y / y` for `y > 0`, is strictly
decreasing there, and is continuous at `0` with value `γ`. -/
theorem response_of {g φ : ℝ → ℝ} {γ : ℝ} (hmono : Monotone g) (hzero : g 0 = 0)
    (hbdd : BddAbove (Set.range g)) (hφ : ∀ y, 0 < y → g y / y = φ y)
    (hanti : StrictAntiOn φ (Set.Ioi 0)) (hcont : ContinuousAt φ 0) (hφ0 : φ 0 = γ) :
    Response g γ where
  mono := hmono
  zero := hzero
  bdd := hbdd
  sub := by
    intro a ha b hb hab
    simp only
    rw [hφ a ha, hφ b hb]
    exact hanti ha hb hab
  slope := by
    have h1 : Tendsto φ (𝓝[>] 0) (𝓝 γ) := hφ0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine (tendsto_congr' ?_).mpr h1
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hφ y hy

/-- **The bending response** `γ y / (1 + y)` (for `y ≥ 0`; `0` below) is in the record's class.
It is `CoupledMemory.answer γ`. An example only, not a candidate law. -/
theorem answer_response {γ : ℝ} (hγ : 0 < γ) : Response (CoupledMemory.answer γ) γ := by
  refine response_of (φ := fun y => γ / (y + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (InteriorStore.hypHard_monotone one_pos hab) hγ.le
  · exact CoupledMemory.answer_of_nonpos le_rfl
  · exact ⟨γ, fun _ ⟨b, hb⟩ => hb ▸ (CoupledMemory.answer_lt hγ b).le⟩
  · intro y hy
    rw [CoupledMemory.answer_of_pos hy.le]
    field_simp
  · intro a ha b hb hab
    simp only [Set.mem_Ioi] at ha hb
    exact div_lt_div_of_pos_left hγ (by linarith) (by linarith)
  · exact continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (by show id (0:ℝ) + 1 ≠ 0; norm_num)
  · simp

/-- ADDED tool, adopts nothing. **The response straight to second order**:
`γ m / √(1 + m²)` with `m = max y 0`. An example only, not a candidate law. -/
def sqResp (γ y : ℝ) : ℝ := γ * (max y 0 / Real.sqrt (1 + max y 0 ^ 2))

theorem sqResp_of_nonneg {γ y : ℝ} (hy : 0 ≤ y) : sqResp γ y = γ * (y / Real.sqrt (1 + y ^ 2)) := by
  simp [sqResp, max_eq_left hy]

theorem sqrt_one_add_sq_pos (y : ℝ) : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem frac_sq_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    p / Real.sqrt (1 + p ^ 2) ≤ q / Real.sqrt (1 + q ^ 2) := by
  have hq : 0 ≤ q := hp.trans hpq
  rw [div_le_div_iff₀ (sqrt_one_add_sq_pos p) (sqrt_one_add_sq_pos q)]
  have e1 : p * Real.sqrt (1 + q ^ 2) = Real.sqrt (p ^ 2 * (1 + q ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp]
  have e2 : q * Real.sqrt (1 + p ^ 2) = Real.sqrt (q ^ 2 * (1 + p ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
  rw [e1, e2]
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul hpq hpq hp hq]

theorem frac_sq_le_one (p : ℝ) : p / Real.sqrt (1 + p ^ 2) ≤ 1 := by
  rw [div_le_one (sqrt_one_add_sq_pos p)]
  calc p ≤ |p| := le_abs_self p
    _ = Real.sqrt (p ^ 2) := (Real.sqrt_sq_eq_abs p).symm
    _ ≤ Real.sqrt (1 + p ^ 2) := Real.sqrt_le_sqrt (by linarith)

theorem sqResp_response {γ : ℝ} (hγ : 0 < γ) : Response (sqResp γ) γ := by
  refine response_of (φ := fun y => γ / Real.sqrt (1 + y ^ 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b hab
    unfold sqResp
    exact mul_le_mul_of_nonneg_left (frac_sq_mono (le_max_right a 0) (max_le_max hab le_rfl))
      hγ.le
  · simp [sqResp]
  · refine ⟨γ, fun _ ⟨b, hb⟩ => hb ▸ ?_⟩
    unfold sqResp
    have := frac_sq_le_one (max b 0)
    nlinarith
  · intro y hy
    rw [sqResp_of_nonneg hy.le]
    field_simp
  · intro a ha b hb hab
    simp only [Set.mem_Ioi] at ha hb
    refine div_lt_div_of_pos_left hγ (sqrt_one_add_sq_pos a) ?_
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  · exact continuousAt_const.div
      ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).continuousAt)
      (sqrt_one_add_sq_pos 0).ne'
  · simp

/-- ADDED tool, adopts nothing. **The reviewer's response, not smooth at zero**:
`γ m / (1 + √m + m)` with `m = max y 0`. An example only, not a candidate law. -/
def rootResp (γ y : ℝ) : ℝ := γ * (max y 0 / (1 + Real.sqrt (max y 0) + max y 0))

theorem rootResp_of_nonneg {γ y : ℝ} (hy : 0 ≤ y) :
    rootResp γ y = γ * (y / (1 + Real.sqrt y + y)) := by
  simp [rootResp, max_eq_left hy]

theorem root_den_pos {y : ℝ} (hy : 0 ≤ y) : 0 < 1 + Real.sqrt y + y := by
  have := Real.sqrt_nonneg y; linarith

theorem frac_root_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    p / (1 + Real.sqrt p + p) ≤ q / (1 + Real.sqrt q + q) := by
  have hq : 0 ≤ q := hp.trans hpq
  rw [div_le_div_iff₀ (root_den_pos hp) (root_den_pos hq)]
  have sp := Real.sqrt_nonneg p
  have sq := Real.sqrt_nonneg q
  have hs : Real.sqrt p ≤ Real.sqrt q := Real.sqrt_le_sqrt hpq
  have ep := Real.sq_sqrt hp
  have eq := Real.sq_sqrt hq
  nlinarith [mul_nonneg sp sq, mul_le_mul_of_nonneg_left hs (mul_nonneg sp sq)]

theorem rootResp_response {γ : ℝ} (hγ : 0 < γ) : Response (rootResp γ) γ := by
  refine response_of (φ := fun y => γ / (1 + Real.sqrt y + y)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b hab
    unfold rootResp
    exact mul_le_mul_of_nonneg_left (frac_root_mono (le_max_right a 0) (max_le_max hab le_rfl))
      hγ.le
  · simp [rootResp]
  · refine ⟨γ, fun _ ⟨b, hb⟩ => hb ▸ ?_⟩
    unfold rootResp
    have hm : 0 ≤ max b 0 := le_max_right b 0
    have h1 : max b 0 / (1 + Real.sqrt (max b 0) + max b 0) ≤ 1 := by
      rw [div_le_one (root_den_pos hm)]; have := Real.sqrt_nonneg (max b 0); linarith
    nlinarith
  · intro y hy
    rw [rootResp_of_nonneg hy.le]
    have := root_den_pos hy.le
    field_simp
  · intro a ha b hb hab
    simp only [Set.mem_Ioi] at ha hb
    refine div_lt_div_of_pos_left hγ (root_den_pos ha.le) ?_
    have := Real.sqrt_le_sqrt hab.le
    linarith
  · exact continuousAt_const.div
      ((continuous_const.add Real.continuous_sqrt).add continuous_id).continuousAt
      (by show (1:ℝ) + Real.sqrt 0 + id 0 ≠ 0; simp)
  · simp

/-- **Linear growth, exactly.** One place with round trip `λ > 0` and the bending response
`γ y / (1 + y)`: a positive state is exactly `(γλ − 1)/λ`, which exists exactly when `γλ > 1`. -/
theorem answer_lit_iff {γ lam e : ℝ} (hl : 0 < lam) :
    (0 < e ∧ e = CoupledMemory.answer γ (lam * e)) ↔ (1 < γ * lam ∧ e = (γ * lam - 1) / lam) := by
  constructor
  · rintro ⟨he, hfix⟩
    have hy : 0 ≤ lam * e := by positivity
    rw [CoupledMemory.answer_of_pos hy, eq_div_iff (by positivity)] at hfix
    have h : lam * e = γ * lam - 1 := by
      have : e * (lam * e + 1) = e * (γ * lam) := by linarith
      have := mul_left_cancel₀ he.ne' this; linarith
    refine ⟨by nlinarith, ?_⟩
    rw [eq_div_iff hl.ne']; linarith
  · rintro ⟨hg, rfl⟩
    have he : 0 < (γ * lam - 1) / lam := div_pos (by linarith) hl
    refine ⟨he, ?_⟩
    have hy : lam * ((γ * lam - 1) / lam) = γ * lam - 1 := by field_simp
    rw [hy, CoupledMemory.answer_of_pos (by linarith), show γ * lam - 1 + 1 = γ * lam by ring]
    have hγ : γ ≠ 0 := by rintro rfl; simp at hg; linarith
    field_simp

/-- **The growth law for `γ y / (1 + y)`**: with `ε = γλ − 1`, the lit state is exactly `ε / λ`. -/
theorem answer_lit_linear {γ lam e : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hfix : e = CoupledMemory.answer γ (lam * e)) : e = (γ * lam - 1) / lam :=
  ((answer_lit_iff hl).1 ⟨he, hfix⟩).2

/-- **Square-root growth, exactly.** One place with round trip `λ > 0` and the response
`γ y / √(1 + y²)`, `γ > 0`: a positive state is exactly `√(γ²λ² − 1)/λ`, existing exactly when
`γλ > 1`. -/
theorem sqResp_lit_iff {γ lam e : ℝ} (hγ : 0 < γ) (hl : 0 < lam) :
    (0 < e ∧ e = sqResp γ (lam * e)) ↔
      (1 < γ * lam ∧ e = Real.sqrt (γ ^ 2 * lam ^ 2 - 1) / lam) := by
  constructor
  · rintro ⟨he, hfix⟩
    have hy : 0 ≤ lam * e := by positivity
    rw [sqResp_of_nonneg hy] at hfix
    have hs := sqrt_one_add_sq_pos (lam * e)
    have h1 : Real.sqrt (1 + (lam * e) ^ 2) = γ * lam := by
      have : e * Real.sqrt (1 + (lam * e) ^ 2) = e * (γ * lam) := by
        calc e * Real.sqrt (1 + (lam * e) ^ 2)
            = γ * (lam * e / Real.sqrt (1 + (lam * e) ^ 2)) * Real.sqrt (1 + (lam * e) ^ 2) := by
              rw [← hfix]
          _ = e * (γ * lam) := by have := hs.ne'; field_simp
      exact mul_left_cancel₀ he.ne' this
    have h2 : 1 + (lam * e) ^ 2 = (γ * lam) ^ 2 := by
      rw [← h1, Real.sq_sqrt (by positivity)]
    have hgl : 1 < γ * lam := by
      have : 0 < (lam * e) ^ 2 := by positivity
      nlinarith [h1 ▸ hs]
    refine ⟨hgl, ?_⟩
    rw [eq_div_iff hl.ne']
    have : γ ^ 2 * lam ^ 2 - 1 = (lam * e) ^ 2 := by nlinarith
    rw [this, Real.sqrt_sq hy]; ring
  · rintro ⟨hg, rfl⟩
    have hD : 0 < γ ^ 2 * lam ^ 2 - 1 := by nlinarith
    have hq := Real.sqrt_pos.2 hD
    refine ⟨div_pos hq hl, ?_⟩
    have hy : lam * (Real.sqrt (γ ^ 2 * lam ^ 2 - 1) / lam) = Real.sqrt (γ ^ 2 * lam ^ 2 - 1) := by
      field_simp
    rw [hy, sqResp_of_nonneg hq.le, Real.sq_sqrt hD.le]
    have : (1 : ℝ) + (γ ^ 2 * lam ^ 2 - 1) = (γ * lam) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
    field_simp

/-- **The growth law for `γ y / √(1 + y²)`**: with `ε = γλ − 1`, the lit state has
`e² = ε (2 + ε) / λ²`, so `2ε/λ² ≤ e² ≤ 3ε/λ²` while `ε ≤ 1`: a square root of the distance. -/
theorem sqResp_lit_sq {γ lam e : ℝ} (hγ : 0 < γ) (hl : 0 < lam) (he : 0 < e)
    (hfix : e = sqResp γ (lam * e)) :
    e ^ 2 = (γ * lam - 1) * (2 + (γ * lam - 1)) / lam ^ 2 ∧
      2 * (γ * lam - 1) / lam ^ 2 ≤ e ^ 2 ∧
      (γ * lam - 1 ≤ 1 → e ^ 2 ≤ 3 * (γ * lam - 1) / lam ^ 2) := by
  obtain ⟨hg, rfl⟩ := (sqResp_lit_iff hγ hl).1 ⟨he, hfix⟩
  have hD : 0 ≤ γ ^ 2 * lam ^ 2 - 1 := by nlinarith
  have hsq : (Real.sqrt (γ ^ 2 * lam ^ 2 - 1) / lam) ^ 2 = (γ ^ 2 * lam ^ 2 - 1) / lam ^ 2 := by
    rw [div_pow, Real.sq_sqrt hD]
  rw [hsq]
  have hl2 : 0 < lam ^ 2 := by positivity
  refine ⟨by ring_nf, ?_, fun h => ?_⟩
  · rw [div_le_div_iff_of_pos_right hl2]; nlinarith
  · rw [div_le_div_iff_of_pos_right hl2]; nlinarith

/-- **The reviewer's example gives the square of the distance.** One place, round trip `λ > 0`,
response `γ y / (1 + √y + y)`: with `ε = γλ − 1`, a positive state lies between
`ε² / ((1 + ε)² λ)` and `ε² / λ`. -/
theorem rootResp_lit_bounds {γ lam e : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hfix : e = rootResp γ (lam * e)) :
    1 < γ * lam ∧ (γ * lam - 1) ^ 2 / ((γ * lam) ^ 2 * lam) ≤ e ∧ e ≤ (γ * lam - 1) ^ 2 / lam := by
  have hy : 0 ≤ lam * e := by positivity
  rw [rootResp_of_nonneg hy] at hfix
  have hden := root_den_pos hy
  set s := Real.sqrt (lam * e) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = lam * e := Real.sq_sqrt hy
  have h1 : 1 + s + lam * e = γ * lam := by
    have : e * (1 + s + lam * e) = e * (γ * lam) := by
      calc e * (1 + s + lam * e) = γ * (lam * e / (1 + s + lam * e)) * (1 + s + lam * e) := by
            rw [← hfix]
        _ = e * (γ * lam) := by have := hden.ne'; field_simp
    exact mul_left_cancel₀ he.ne' this
  have hε : s + s ^ 2 = γ * lam - 1 := by rw [hss]; linarith
  have hgl : 1 < γ * lam := by nlinarith
  refine ⟨hgl, ?_, ?_⟩
  · -- s (1 + s) = ε and s ≤ ε give s ≥ ε / (1 + ε)
    rw [div_le_iff₀ (by positivity)]
    have hsε : s ≤ γ * lam - 1 := by nlinarith
    have key : (γ * lam - 1) ≤ s * (γ * lam) := by nlinarith
    have : (γ * lam - 1) ^ 2 ≤ (s * (γ * lam)) ^ 2 := by
      have h0 : 0 ≤ γ * lam - 1 := by linarith
      exact pow_le_pow_left₀ h0 key 2
    have : (s * (γ * lam)) ^ 2 = lam * e * (γ * lam) ^ 2 := by rw [mul_pow, hss]
    nlinarith
  · rw [le_div_iff₀ hl]
    have hsε : s ≤ γ * lam - 1 := by nlinarith
    have : s ^ 2 ≤ (γ * lam - 1) ^ 2 := pow_le_pow_left₀ hs0.le hsε 2
    nlinarith

/-- The reviewer's example does switch on above the threshold (from `SurfaceLoop.switch_on`). -/
theorem rootResp_lit_exists {γ lam : ℝ} (hγ : 0 < γ) (hl : 0 < lam) (hgl : 1 < γ * lam) :
    ∃ e, 0 < e ∧ e = rootResp γ (lam * e) := by
  obtain ⟨e, hfix, s, hs, hse⟩ := switch_on (X := Unit) (fun _ _ => lam) (fun _ _ => hl.le)
    (fun _ => 0) (fun _ => le_rfl) (rootResp_response hγ) (fun _ => 1) (fun _ => zero_le_one) lam
    (fun _ => by simp) hgl
  refine ⟨e (), by linarith [hse ()], ?_⟩
  have := (loopMap_unit_iff lam 0 e).1 hfix
  simpa using this

/-- **The general one-place statement, lower side.** For any response of the class and one place
with round trip `λ > 0`, a positive state `e` has `g(λe)/(λe) = 1/λ`. So if `g(y)/y` falls below
`γ` by at most `C y^p` (`C > 0`), then `(λ e)^p ≥ (γ − 1/λ)/C`: the size to the power `p` is at
least proportional to the distance past the switch, `γ − 1/λ = (γλ − 1)/λ`. -/
theorem lit_pow_ge {g : ℝ → ℝ} {γ lam e C p : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hfix : e = g (lam * e)) (hC : 0 < C) (hfall : ∀ y, 0 < y → γ - g y / y ≤ C * y ^ p) :
    (γ - 1 / lam) / C ≤ (lam * e) ^ p := by
  have hy : 0 < lam * e := by positivity
  have hq : g (lam * e) / (lam * e) = 1 / lam := by
    rw [← hfix]; field_simp
  have := hfall _ hy
  rw [hq] at this
  rw [div_le_iff₀ hC]; linarith

/-- **The general one-place statement, upper side.** If `g(y)/y` falls below `γ` by at least
`c y^p` on `(0, y₀)` (`c > 0`) and the state has `λ e < y₀`, then `(λ e)^p ≤ (γ − 1/λ)/c`. -/
theorem lit_pow_le {g : ℝ → ℝ} {γ lam e c p y₀ : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hfix : e = g (lam * e)) (hc : 0 < c) (hsmall : lam * e < y₀)
    (hfall : ∀ y, 0 < y → y < y₀ → c * y ^ p ≤ γ - g y / y) :
    (lam * e) ^ p ≤ (γ - 1 / lam) / c := by
  have hy : 0 < lam * e := by positivity
  have hq : g (lam * e) / (lam * e) = 1 / lam := by
    rw [← hfix]; field_simp
  have := hfall _ hy hsmall
  rw [hq] at this
  rw [le_div_iff₀ hc]; linarith

/-! ## 2. Statement 2: an upper limit below the switch -/

/-- **The weighted bound below the switch.** For the loop `e = g(T e + f)` with `T ≥ 0`, `f ≥ 0`,
`g` in the record's class, a positive weighting `w` with `w T ≤ λ w` (the left-vector form of
`SurfaceLoop.no_switch`) and `γ λ < 1`: every non-negative state has
`Σ w e ≤ γ Σ w f / (1 − γ λ)`, the weighted mean of the matching linear self-exciting form. -/
theorem below_switch_weighted {X : Type*} [Fintype X] {g : ℝ → ℝ} {γ : ℝ} (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : Response g γ) (w : X → ℝ)
    (hw : ∀ x, 0 < w x) (lam : ℝ) (hleft : ∀ y, ∑ x, w x * T x y ≤ lam * w y)
    (hgl : γ * lam < 1) (e : X → ℝ) (he : ∀ x, 0 ≤ e x) (hfix : loopMap T f g e = e) :
    ∑ x, w x * e x ≤ γ * (∑ x, w x * f x) / (1 - γ * lam) := by
  have hγ0 := hg.slope_nonneg
  set a : X → ℝ := fun x => ∑ y, T x y * e y + f x with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x =>
    add_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (he y)) (hf x)
  have hea : ∀ x, e x ≤ γ * a x := fun x => by
    rw [fixed_apply hfix x]; exact hg.le_slope (ha0 x)
  have h1 : ∑ x, w x * e x ≤ ∑ x, w x * (γ * a x) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hea x) (hw x).le
  have h2 : ∑ x, w x * (γ * a x) =
      γ * (∑ y, (∑ x, w x * T x y) * e y) + γ * (∑ x, w x * f x) := by
    have hx : ∀ x, w x * (γ * a x) = γ * (∑ y, w x * T x y * e y) + γ * (w x * f x) := by
      intro x
      have : ∑ y, w x * T x y * e y = w x * ∑ y, T x y * e y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      rw [this]; simp only [ha]; ring
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_mul]
  have h3 : ∑ y, (∑ x, w x * T x y) * e y ≤ lam * (∑ y, w y * e y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by
      have := mul_le_mul_of_nonneg_right (hleft y) (he y); linarith
  have hpos : 0 < 1 - γ * lam := by linarith
  rw [le_div_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left h3 hγ0
  nlinarith

/-- **Strict when some drive is positive.** -/
theorem below_switch_weighted_strict {X : Type*} [Fintype X] {g : ℝ → ℝ} {γ : ℝ}
    (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : Response g γ)
    (w : X → ℝ) (hw : ∀ x, 0 < w x) (lam : ℝ) (hleft : ∀ y, ∑ x, w x * T x y ≤ lam * w y)
    (hgl : γ * lam < 1) (x₀ : X) (hfx : 0 < f x₀) (e : X → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap T f g e = e) :
    ∑ x, w x * e x < γ * (∑ x, w x * f x) / (1 - γ * lam) := by
  have hγ0 := hg.slope_nonneg
  set a : X → ℝ := fun x => ∑ y, T x y * e y + f x with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x =>
    add_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (he y)) (hf x)
  have hea : ∀ x, e x ≤ γ * a x := fun x => by
    rw [fixed_apply hfix x]; exact hg.le_slope (ha0 x)
  have hax : 0 < a x₀ := by
    have := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => mul_nonneg (hT x₀ y) (he y)
    simp only [ha]; linarith
  have heax : e x₀ < γ * a x₀ := by rw [fixed_apply hfix x₀]; exact hg.lt_slope hax
  have h1 : ∑ x, w x * e x < ∑ x, w x * (γ * a x) :=
    Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hea x) (hw x).le)
      ⟨x₀, Finset.mem_univ _, mul_lt_mul_of_pos_left heax (hw x₀)⟩
  have h2 : ∑ x, w x * (γ * a x) =
      γ * (∑ y, (∑ x, w x * T x y) * e y) + γ * (∑ x, w x * f x) := by
    have hx : ∀ x, w x * (γ * a x) = γ * (∑ y, w x * T x y * e y) + γ * (w x * f x) := by
      intro x
      have : ∑ y, w x * T x y * e y = w x * ∑ y, T x y * e y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      rw [this]; simp only [ha]; ring
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_mul]
  have h3 : ∑ y, (∑ x, w x * T x y) * e y ≤ lam * (∑ y, w y * e y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by
      have := mul_le_mul_of_nonneg_right (hleft y) (he y); linarith
  have hpos : 0 < 1 - γ * lam := by linarith
  rw [lt_div_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left h3 hγ0
  nlinarith

/-- **One place**: below the switch, `e ≤ γ f / (1 − γλ)`. -/
theorem below_switch_one {g : ℝ → ℝ} {γ lam f e : ℝ} (hg : Response g γ) (hl : 0 ≤ lam)
    (hf : 0 ≤ f) (hgl : γ * lam < 1) (he : 0 ≤ e) (hfix : e = g (lam * e + f)) :
    e ≤ γ * f / (1 - γ * lam) := by
  have h := below_switch_weighted (X := Unit) (fun _ _ => lam) (fun _ _ => hl) (fun _ => f)
    (fun _ => hf) hg (fun _ => 1) (fun _ => one_pos) lam (fun _ => by simp) hgl (fun _ => e)
    (fun _ => he) ((loopMap_unit_iff lam f _).2 hfix)
  simpa using h

/-- The example's numbers: round trip `999/1000`, response `y/(1+y)` (gain `1`), drive
`1099/9900000`. -/
def exLam : ℝ := 999 / 1000
def exF : ℝ := 1099 / 9900000

/-- **The bound is not tight near the switch.** At `γλ = 0.999` (a tenth of a percent below the
switch) and drive `1099/9900000 ≈ 1.1 × 10⁻⁴`, the state is exactly `1/100`, the only positive
state, while the bound is `1099/9900 ≈ 0.111`: the state is `99/1099` of the bound, less than a
tenth. -/
theorem bound_loose_example :
    (1 / 100 : ℝ) = CoupledMemory.answer 1 (exLam * (1 / 100) + exF) ∧
      (∀ e : ℝ, 0 < e → e = CoupledMemory.answer 1 (exLam * e + exF) → e = 1 / 100) ∧
      1 * exF / (1 - 1 * exLam) = 1099 / 9900 ∧
      (1 / 100 : ℝ) = 99 / 1099 * (1 * exF / (1 - 1 * exLam)) ∧
      (1 / 100 : ℝ) < 1 / 10 * (1 * exF / (1 - 1 * exLam)) := by
  have hfix : (1 / 100 : ℝ) = CoupledMemory.answer 1 (exLam * (1 / 100) + exF) := by
    rw [CoupledMemory.answer_of_pos (by norm_num [exLam, exF])]; norm_num [exLam, exF]
  refine ⟨hfix, fun e he hfe => ?_, by norm_num [exLam, exF], by norm_num [exLam, exF],
    by norm_num [exLam, exF]⟩
  have hu := fixed_unique (X := Unit) (fun _ _ => exLam) (fun _ _ => by norm_num [exLam])
    (fun _ => exF) (fun _ => by norm_num [exF]) (answer_response one_pos)
    (fun _ => Or.inr (by norm_num [exF])) (fun _ => e) (fun _ => 1 / 100) (fun _ => he)
    (fun _ => by norm_num) ((loopMap_unit_iff exLam exF _).2 hfe)
    ((loopMap_unit_iff exLam exF _).2 hfix)
  exact congrFun hu ()

/-! ## 3. Statement 3: the encoded round trip is a table of inner products -/

section Gram

variable {X S : Type*} [Fintype X] [Fintype S]

omit [Fintype X] in
/-- **`loopM` is `B D Bᵀ`** with `B = K` (rows: where each place lands on the patches) and `D`
the diagonal `w ρ`: entry `(x, y)` is the `wρ`-weighted inner product of the rows of `x` and `y`. -/
theorem loopM_gram (K : X → S → ℝ) (w ρ : S → ℝ) (x y : X) :
    loopM K w ρ x y = ∑ s, K x s * (w s * ρ s) * K y s :=
  Finset.sum_congr rfl fun s _ => by ring

/-- **Its quadratic form is never negative** when the weights `w ρ` are non-negative. -/
theorem loopM_quad_nonneg (K : X → S → ℝ) (w ρ : S → ℝ) (hwρ : ∀ s, 0 ≤ w s * ρ s)
    (u : X → ℝ) : 0 ≤ quad (loopM K w ρ) u := by
  rw [loopM_quad]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hwρ s) (sq_nonneg _)

/-- **A sending that cancels at every patch never comes back**: if `Σ_x K x s u x = 0` at every
patch `s`, the round trip returns `0` to every place. -/
theorem loopM_cancel (K : X → S → ℝ) (w ρ : S → ℝ) (u : X → ℝ)
    (hu : ∀ s, ∑ x, K x s * u x = 0) (x : X) : ∑ y, loopM K w ρ x y * u y = 0 := by
  have : ∑ y, loopM K w ρ x y * u y = ∑ s, K x s * w s * ρ s * ∑ y, K y s * u y := by
    unfold loopM
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring
  rw [this]
  exact Finset.sum_eq_zero fun s _ => by rw [hu s, mul_zero]

/-- **With every weight positive, the form vanishes exactly on sendings that cancel at every
patch.** -/
theorem loopM_quad_eq_zero_iff (K : X → S → ℝ) (w ρ : S → ℝ) (hwρ : ∀ s, 0 < w s * ρ s)
    (u : X → ℝ) : quad (loopM K w ρ) u = 0 ↔ ∀ s, ∑ x, K x s * u x = 0 := by
  rw [loopM_quad]
  constructor
  · intro h s
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => mul_nonneg (hwρ s).le (sq_nonneg (∑ x, K x s * u x)))).1 h s (Finset.mem_univ _)
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (hwρ s).ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  · intro h
    exact Finset.sum_eq_zero fun s _ => by rw [h s]; ring

omit [Fintype S] in
/-- **The cancelling sendings are signed differences.** With `K ≥ 0`, a non-negative sending that
cancels at every patch is zero at every place that lands on some patch. -/
theorem nonneg_cancel_zero (K : X → S → ℝ) (hK : ∀ x s, 0 ≤ K x s) (u : X → ℝ)
    (hu0 : ∀ x, 0 ≤ u x) (hu : ∀ s, ∑ x, K x s * u x = 0) (x : X) (s : S) (hxs : 0 < K x s) :
    u x = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hK y s) (hu0 y))).1 (hu s)
    x (Finset.mem_univ _)
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 hxs.ne'
  · exact h1

end Gram

/-! ## 4. Statement 4: no second lit state, and what the memory example adds -/

/-- The round trip that couples no place to another: two places, each seeing only itself. -/
def diagT : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

/-- **Without coupling between places there are several non-zero states.** With the round trip
`diagT` and the response `2 y / (1 + y)` (switch passed: `γλ = 2`), the states `(1, 0)`, `(0, 1)`
and `(1, 1)` are three different non-negative non-zero states with no drive. So
`SurfaceLoop.fixed_unique`'s uniqueness is for states positive at every place, and needs every row
lit; the record's "unique when every place is coupled to the rest" (C-044 item 5) is needed. -/
theorem diag_three_states :
    loopMap diagT 0 (CoupledMemory.answer 2) ![1, 0] = ![1, 0] ∧
      loopMap diagT 0 (CoupledMemory.answer 2) ![0, 1] = ![0, 1] ∧
      loopMap diagT 0 (CoupledMemory.answer 2) ![1, 1] = ![1, 1] ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] ∧ (![1, 0] : Fin 2 → ℝ) ≠ ![1, 1] ∧
      (![0, 1] : Fin 2 → ℝ) ≠ ![1, 1] := by
  have a1 : CoupledMemory.answer 2 1 = 1 := by
    rw [CoupledMemory.answer_of_pos (by norm_num)]; norm_num
  have a0 : CoupledMemory.answer 2 0 = 0 := CoupledMemory.answer_of_nonpos le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [loopMap, diagT, a1, a0]
  · funext i; fin_cases i <;> simp [loopMap, diagT, a1, a0]
  · funext i; fin_cases i <;> simp [loopMap, diagT, a1]
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 1; simp at this
  · intro h; have := congrFun h 0; simp at this

/-- ADDED tool, adopts nothing. **The memory example's effective answer** (C-049, `κ = 1`,
`λ = 3/4`, `γ = 3`): the patch at rest under the light `e` sends back the share
`ρ*(e) = e/(e + 3/4)` (`InteriorStore.plainRest`), and the place answers `3 b / (1 + b)` to
`b = ρ*(e) e`. -/
def memEff (e : ℝ) : ℝ := CoupledMemory.answer 3 (InteriorStore.plainRest 1 e (3 / 4) * e)

/-- The example's two non-silent rests are fixed points of the effective answer, with the patch at
its rest share: `(2/5, 1/2)` and `(2/3, 3/2)`. -/
theorem memEff_rests :
    InteriorStore.plainRest 1 (1 / 2) (3 / 4) = 2 / 5 ∧ memEff (1 / 2) = 1 / 2 ∧
      InteriorStore.plainRest 1 (3 / 2) (3 / 4) = 2 / 3 ∧ memEff (3 / 2) = 3 / 2 := by
  unfold memEff InteriorStore.plainRest
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · rw [CoupledMemory.answer_of_pos (by norm_num)]; norm_num
  · rw [CoupledMemory.answer_of_pos (by norm_num)]; norm_num

/-- **The ingredient outside C-044's class.** In C-044 the round trip `T` is fixed; in C-049 the
share sent back rises with the store, so the effective answer `memEff` takes the same value of
`g(y)/y` (namely `1`) at two levels, `1/2` and `3/2`. No response of the class does that
(`g(y)/y` strictly decreasing), so `memEff` is in the class for no slope. -/
theorem memEff_not_response (γ : ℝ) : ¬ Response memEff γ := by
  intro h
  obtain ⟨-, h1, -, h2⟩ := memEff_rests
  have := h.sub (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only at this
  rw [h1, h2] at this
  norm_num at this

/-! ## 5. Statement 5: the store's test without the uptake constant -/

/-- **The identity.** With `κI + λ > 0` and rest `ρ* = κI/(κI + λ)`: `(1 − ρ*)(κI + λ) = λ`. -/
theorem store_identity {κ I lam : ℝ} (hpos : 0 < κ * I + lam) :
    (1 - InteriorStore.plainRest κ I lam) * (κ * I + lam) = lam := by
  unfold InteriorStore.plainRest
  field_simp
  ring

/-- **`κI + λ` is the rate of return, read from any run.** The law's rate has slope `−(κI + λ)` in
the hardness at every point, and along any run that does not start at rest, at every time `t > 0`,
`−log((ρ t − ρ*)/(ρ 0 − ρ*))/t = κI + λ`. -/
theorem store_return_rate {κ I lam : ℝ} (hpos : 0 < κ * I + lam) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 0 ≤ t → HasDerivAt ρ (InteriorStore.plainRate κ I lam (ρ t)) t)
    (h0 : ρ 0 ≠ InteriorStore.plainRest κ I lam) {t : ℝ} (ht : 0 < t) :
    -Real.log ((ρ t - InteriorStore.plainRest κ I lam) / (ρ 0 - InteriorStore.plainRest κ I lam))
      / t = κ * I + lam := by
  have h := InteriorStore.plain_closed_form hpos hρ t ht.le
  have hd : ρ 0 - InteriorStore.plainRest κ I lam ≠ 0 := sub_ne_zero.2 h0
  have hr : (ρ t - InteriorStore.plainRest κ I lam) / (ρ 0 - InteriorStore.plainRest κ I lam) =
      Real.exp (-(κ * I + lam) * t) := by
    rw [div_eq_iff hd]; linarith
  rw [hr, Real.log_exp]
  field_simp

/-- The slope of the law's rate in the hardness is `−(κI + λ)` everywhere. -/
theorem store_rate_slope (κ I lam ρ : ℝ) :
    HasDerivAt (fun r => InteriorStore.plainRate κ I lam r) (-(κ * I + lam)) ρ := by
  have h : (fun r => InteriorStore.plainRate κ I lam r) = fun r => κ * I + (-(κ * I + lam)) * r := by
    funext r; unfold InteriorStore.plainRate; ring
  rw [h]
  simpa using ((hasDerivAt_id ρ).const_mul (-(κ * I + lam))).const_add (κ * I)

/-- **The test.** From a run that does not start at rest: the rest it tends to, `ρ*`
(`InteriorStore.plain_globally_stable`), and the rate read at any time `t > 0` satisfy
`(1 − ρ*)·rate = λ`. Neither `κ` nor `I` is needed to check it, only `λ`. -/
theorem store_test {κ I lam : ℝ} (hpos : 0 < κ * I + lam) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 0 ≤ t → HasDerivAt ρ (InteriorStore.plainRate κ I lam (ρ t)) t)
    (h0 : ρ 0 ≠ InteriorStore.plainRest κ I lam) {t : ℝ} (ht : 0 < t) :
    Tendsto ρ atTop (𝓝 (InteriorStore.plainRest κ I lam)) ∧
      (1 - InteriorStore.plainRest κ I lam) *
        (-Real.log ((ρ t - InteriorStore.plainRest κ I lam) /
          (ρ 0 - InteriorStore.plainRest κ I lam)) / t) = lam := by
  refine ⟨InteriorStore.plain_globally_stable hpos hρ, ?_⟩
  rw [store_return_rate hpos hρ h0 ht, store_identity hpos]

/-! ## 6. Statement 6: the memory family is a fold -/

section Fold

open ObeliskV1.CoupledMemory ObeliskV1.InteriorStore

/-- **Silence rests at every gain.** -/
theorem silent_rests (κ lam γ : ℝ) : plainRate κ 0 lam 0 = 0 ∧ answer γ (0 * 0) = 0 := by
  refine ⟨by simp [plainRate], ?_⟩
  simp [answer_of_nonpos]

/-- **No gain at or below one gives a non-silent rest** (`0 ≤ γ ≤ 1`). -/
theorem rest_low_gain {κ lam γ ρ e : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1)
    (h1 : plainRate κ e lam ρ = 0) (h2 : answer γ (ρ * e) = e) : ρ = 0 ∧ e = 0 := by
  unfold plainRate at h1
  have he0 : 0 ≤ e := h2 ▸ answer_nonneg hγ0 _
  rcases he0.lt_or_eq with he | he
  · exfalso
    rcases le_or_gt (ρ * e) 0 with hb | hb
    · rw [answer_of_nonpos hb] at h2; linarith
    · rw [answer_of_pos hb.le, div_eq_iff (by linarith)] at h2
      have hρ : 0 < ρ := pos_of_mul_pos_left hb he.le
      have h5 : 0 < κ * (1 - ρ) * e := by nlinarith [mul_pos hl hρ]
      have hρ1 : ρ < 1 := by
        by_contra hc; push Not at hc
        nlinarith [mul_pos hκ he]
      have h4 : ρ * (γ - e) = 1 := by
        apply mul_left_cancel₀ he.ne'; linarith
      nlinarith [mul_pos hρ he]
  · subst he
    refine ⟨?_, rfl⟩
    have : lam * ρ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hl.ne'

/-- **Below the threshold only silence rests.** `κ, λ > 0`, `γ ≥ 1`, `(γ − 1)² < 4λ/κ`. -/
theorem fold_below {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ)
    (hD : (γ - 1) ^ 2 < 4 * lam / κ) (ρ e : ℝ) :
    (plainRate κ e lam ρ = 0 ∧ answer γ (ρ * e) = e) ↔ (ρ = 0 ∧ e = 0) := by
  rw [general_rest_iff hκ hl hγ]
  constructor
  · rintro (h | ⟨_, hq, _⟩)
    · exact h
    · exfalso
      have hk : κ * (γ - 1) ^ 2 < 4 * lam := by
        have := mul_lt_mul_of_pos_left hD hκ
        rwa [mul_div_cancel₀ _ hκ.ne'] at this
      nlinarith [mul_nonneg hκ.le (sq_nonneg (2 * e - (γ - 1)))]
  · exact Or.inl

/-- **At the threshold one further rest, at a positive level**: with `(γ − 1)² = 4λ/κ` the
non-silent rests are exactly `e = (γ − 1)/2 > 0` with `ρ = κe/(κe + λ)`. -/
theorem fold_at {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ)
    (hD : (γ - 1) ^ 2 = 4 * lam / κ) (ρ e : ℝ) :
    (plainRate κ e lam ρ = 0 ∧ answer γ (ρ * e) = e) ↔
      (ρ = 0 ∧ e = 0) ∨ (e = (γ - 1) / 2 ∧ ρ * (κ * e + lam) = κ * e) := by
  have hk : κ * (γ - 1) ^ 2 = 4 * lam := by rw [hD]; field_simp
  have hγ1 : 1 < γ := by
    rcases hγ.lt_or_eq with h | h
    · exact h
    · subst h; simp at hk; linarith
  rw [general_rest_iff hκ hl hγ]
  constructor
  · rintro (h | ⟨_, hq, hρ⟩)
    · exact Or.inl h
    · right
      refine ⟨?_, hρ⟩
      have : κ * (2 * e - (γ - 1)) ^ 2 = 0 := by nlinarith
      have := (mul_eq_zero.1 this).resolve_left hκ.ne'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
  · rintro (h | ⟨rfl, hρ⟩)
    · exact Or.inl h
    · right
      refine ⟨by linarith, ?_, hρ⟩
      nlinarith

/-- **Above the threshold two further rests, apart by `√((γ − 1)² − 4λ/κ)`.** -/
theorem fold_above {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ)
    (hD : 4 * lam / κ < (γ - 1) ^ 2) (ρ e : ℝ) :
    let q := Real.sqrt ((γ - 1) ^ 2 - 4 * lam / κ)
    ((plainRate κ e lam ρ = 0 ∧ answer γ (ρ * e) = e) ↔
      (ρ = 0 ∧ e = 0) ∨
        ((e = ((γ - 1) - q) / 2 ∨ e = ((γ - 1) + q) / 2) ∧ ρ * (κ * e + lam) = κ * e)) ∧
      0 < ((γ - 1) - q) / 2 ∧ ((γ - 1) + q) / 2 - ((γ - 1) - q) / 2 = q ∧ 0 < q := by
  intro q
  have hγ1 : 1 < γ := by
    by_contra hc; push Not at hc
    have : γ = 1 := le_antisymm hc hγ
    subst this; simp at hD; have : 0 < 4 * lam / κ := by positivity
    linarith
  obtain ⟨hm, hlt, hq1, hq2⟩ := general_two_roots hκ hl hγ1 hD
  have hD0 : 0 < (γ - 1) ^ 2 - 4 * lam / κ := by linarith
  have hq2' : q ^ 2 = (γ - 1) ^ 2 - 4 * lam / κ := Real.sq_sqrt hD0.le
  have hq0 : 0 < q := Real.sqrt_pos.2 hD0
  refine ⟨?_, hm, by ring, hq0⟩
  rw [general_rest_iff hκ hl hγ]
  have hk : κ * (4 * lam / κ) = 4 * lam := by field_simp
  constructor
  · rintro (h | ⟨_, hq, hρ⟩)
    · exact Or.inl h
    · right
      refine ⟨?_, hρ⟩
      have hfac : κ * ((e - ((γ - 1) - q) / 2) * (e - ((γ - 1) + q) / 2)) = 0 := by
        nlinarith
      rcases mul_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left hκ.ne') with h | h
      · left; linarith
      · right; linarith
  · rintro (h | ⟨he | he, hρ⟩)
    · exact Or.inl h
    · exact Or.inr ⟨he ▸ hm, he ▸ hq1, hρ⟩
    · exact Or.inr ⟨by rw [he]; linarith, he ▸ hq2, hρ⟩

/-- **The threshold gain, exactly.** For `γ ≥ 1`: `(γ − 1)² < 4λ/κ`, `= 4λ/κ`, `> 4λ/κ` are
`γ < 1 + 2√(λ/κ)`, `γ = 1 + 2√(λ/κ)`, `γ > 1 + 2√(λ/κ)`; and at the threshold the new rest is at
`e = √(λ/κ) > 0`. -/
theorem fold_threshold {κ lam γ : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 ≤ γ) :
    ((γ - 1) ^ 2 < 4 * lam / κ ↔ γ < 1 + 2 * Real.sqrt (lam / κ)) ∧
      ((γ - 1) ^ 2 = 4 * lam / κ ↔ γ = 1 + 2 * Real.sqrt (lam / κ)) ∧
      (4 * lam / κ < (γ - 1) ^ 2 ↔ 1 + 2 * Real.sqrt (lam / κ) < γ) ∧
      ((γ - 1) ^ 2 = 4 * lam / κ → (γ - 1) / 2 = Real.sqrt (lam / κ) ∧
        0 < Real.sqrt (lam / κ)) := by
  have h4 : 4 * lam / κ = (2 * Real.sqrt (lam / κ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hs0 : 0 ≤ 2 * Real.sqrt (lam / κ) := by positivity
  have hg0 : 0 ≤ γ - 1 := by linarith
  rw [h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq_lt_sq₀ hg0 hs0]; constructor <;> intro h <;> linarith
  · rw [sq_eq_sq₀ hg0 hs0]; constructor <;> intro h <;> linarith
  · rw [sq_lt_sq₀ hs0 hg0]; constructor <;> intro h <;> linarith
  · intro h
    rw [sq_eq_sq₀ hg0 hs0] at h
    exact ⟨by linarith, Real.sqrt_pos.2 (by positivity)⟩

end Fold

/-! ## 7. Statement 7: a field read at the two ends can make a law balanced against nothing -/

section Field

open ObeliskV1.DriftDiffusion ObeliskV1.DriftDiffusion.BalancedOrDriven

/-- The field `(0, 1, 2)` on three places. -/
def field3 : Fin 3 → ℝ := ![0, 1, 2]

/-- ADDED tool, adopts nothing. **Rates read from the field at the two ends, not through its
difference**: `1 + Φᵢ Φⱼ²`. An example only, not a candidate law. -/
def endsRate (Φ : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => 1 + Φ i * Φ j ^ 2

/-- ADDED tool, adopts nothing. **Rates that depend on the field only through its difference**,
`1 + max(Φⱼ − Φᵢ, 0)`. An example only, not a candidate law. -/
def diffRate1 (Φ : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => 1 + max (Φ j - Φ i) 0

theorem endsRate_pos : ∀ i j, 0 < endsRate field3 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [endsRate, field3]

theorem endsRate_connected : Connected (endsRate field3) :=
  connected_of_cycle _ fun _ => endsRate_pos _ _

/-- **Balanced against no pattern but zero.** (Its loop products are `5` one way, `3` the other.) -/
theorem endsRate_balanced_eq_zero {p : Fin 3 → ℝ} (hb : Balanced (endsRate field3) p) : p = 0 := by
  have h01 := hb 0 1
  have h12 := hb 1 2
  have h20 := hb 2 0
  norm_num [endsRate, field3] at h01 h12 h20
  funext i; fin_cases i <;> simp <;> linarith

theorem endsRate_loop_products :
    endsRate field3 0 1 * endsRate field3 1 2 * endsRate field3 2 0 = 5 ∧
      endsRate field3 1 0 * endsRate field3 2 1 * endsRate field3 0 2 = 3 := by
  norm_num [endsRate, field3]

theorem diffRate1_pos : ∀ i j, 0 < diffRate1 field3 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [diffRate1, field3]

theorem diffRate1_connected : Connected (diffRate1 field3) :=
  connected_of_cycle _ fun _ => diffRate1_pos _ _

/-- **A function of the difference alone is not enough either**: `1 + max(Φⱼ − Φᵢ, 0)` on the
field `(0, 1, 2)` is balanced against no pattern but zero (loop products `4` and `3`). -/
theorem diffRate1_balanced_eq_zero {p : Fin 3 → ℝ} (hb : Balanced (diffRate1 field3) p) :
    p = 0 := by
  have h01 := hb 0 1
  have h12 := hb 1 2
  have h20 := hb 2 0
  norm_num [diffRate1, field3] at h01 h12 h20
  funext i; fin_cases i <;> simp <;> linarith

theorem diffRate1_loop_products :
    diffRate1 field3 0 1 * diffRate1 field3 1 2 * diffRate1 field3 2 0 = 4 ∧
      diffRate1 field3 1 0 * diffRate1 field3 2 1 * diffRate1 field3 0 2 = 3 := by
  norm_num [diffRate1, field3]

variable {ι : Type*}

/-- **What does make a field-read law balanced: a ratio condition.** Rates
`c i j · F(Φ i, Φ j)` with symmetric `c`, where `F x y · p x = F y x · p y` for a function `p`,
are balanced against `p ∘ Φ`. -/
theorem ratio_balanced {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i) {F : ℝ → ℝ → ℝ}
    {p : ℝ → ℝ} (hF : ∀ x y, F x y * p x = F y x * p y) (Φ : ι → ℝ) :
    Balanced (fun i j => c i j * F (Φ i) (Φ j)) (fun i => p (Φ i)) := by
  intro i j
  simp only
  rw [hc i j, mul_assoc, mul_assoc, hF]

/-- **The difference form, with the ratio condition.** Rates `c i j · G(Φ j − Φ i)` with
symmetric `c` and `G(d) = G(−d) e^{βd}` for every `d` are balanced against `e^{βΦ}`. The
collecting law `DriftDiffusion.driftRate` is the case `G(d) = e^{βd/2}`
(`DriftDiffusion.driftRate_balanced`); `diffRate1_balanced_eq_zero` shows the ratio condition, not
the difference form, is what is needed. -/
theorem diffRate_balanced {c : ι → ι → ℝ} (hc : ∀ i j, c i j = c j i) {G : ℝ → ℝ} {β : ℝ}
    (hG : ∀ d, G d = G (-d) * Real.exp (β * d)) (Φ : ι → ℝ) :
    Balanced (fun i j => c i j * G (Φ j - Φ i)) (collectProfile β Φ) := by
  intro i j
  simp only [collectProfile]
  rw [hc i j, hG (Φ j - Φ i), neg_sub]
  simp only [mul_assoc]
  rw [← Real.exp_add, show β * (Φ j - Φ i) + β * Φ i = β * Φ j by ring]

end Field

/-! ## 8. Statement 8: balance is symmetry of the weighted one-step table -/

section Table

open ObeliskV1.DriftDiffusion ObeliskV1.DriftDiffusion.BalancedOrDriven

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- ADDED tool, adopts nothing. **The one-step table** of `flowStep τ k`: entry `(i, j)` is the
share of what is at `j` that is at `i` after one step. -/
def stepTable (τ : ℝ) (k : ι → ι → ℝ) (i j : ι) : ℝ :=
  (if i = j then 1 - τ * ∑ l, k i l else 0) + τ * k j i

/-- The step is the table applied to the amounts. -/
theorem flowStep_eq_table (τ : ℝ) (k : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :
    flowStep τ k u i = ∑ j, stepTable τ k i j * u j := by
  simp only [flowStep, netFlow, stepTable, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib]
  have e1 : ∑ j, τ * k j i * u j = τ * ∑ j, k j i * u j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ j, k i j * u i = (∑ l, k i l) * u i := by rw [Finset.sum_mul]
  rw [e1, e2]; ring

/-- **Balance is symmetry of the weighted one-step table.** For any step size `τ ≠ 0` and any
pattern `p` (no sign, connectivity or step condition): the law is balanced against `p` exactly when
`stepTable τ k i j · p j = stepTable τ k j i · p i` for all places, that is, when at the state `p`
what one step carries from `j` to `i` equals what it carries from `i` to `j`. -/
theorem balanced_iff_table_symm {τ : ℝ} (hτ : τ ≠ 0) (k : ι → ι → ℝ) (p : ι → ℝ) :
    Balanced k p ↔ ∀ i j, stepTable τ k i j * p j = stepTable τ k j i * p i := by
  constructor
  · intro hb i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [stepTable, hij, hji, ↓reduceIte, zero_add]
      rw [mul_assoc, mul_assoc, hb j i]
  · intro h i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have := h j i
      simp only [stepTable, hij, hji, ↓reduceIte, zero_add] at this
      rw [mul_assoc, mul_assoc] at this
      exact mul_left_cancel₀ hτ this

/-- **`τ ≠ 0` is needed**: at `τ = 0` the table is the identity and its weighted form is
symmetric for every law, including the triangle `triRate`, which is balanced against no positive
pattern (`BalancedOrDriven.tri_not_balanced`). -/
theorem table_zero_symm (k : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) :
    stepTable 0 k i j * p j = stepTable 0 k j i * p i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp [stepTable, hij, Ne.symm hij]

end Table

/-! ## 9. Statement 9: readings at two moments -/

section Readings

/-- ADDED tool, adopts nothing. An inside of two parts read at one place: the reading is the sum. -/
def read2 (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

/-- ADDED tool, adopts nothing. A known linear law of change: the second part doubles. -/
def law2 (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, 2 * x 1]

/-- **One moment does not determine the inside**: `(1, 0)` and `(0, 1)`, both non-negative,
give the same reading. -/
theorem one_moment_not_enough :
    read2 ![1, 0] = read2 ![0, 1] ∧ (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by
  refine ⟨by norm_num [read2], ?_⟩
  intro h; have := congrFun h 0; simp at this

/-- **Two moments do**: readings now and after one step of the law determine the inside. -/
theorem two_moments_determine {x x' : Fin 2 → ℝ} (h0 : read2 x = read2 x')
    (h1 : read2 (law2 x) = read2 (law2 x')) : x = x' := by
  simp only [read2, law2] at h0 h1
  norm_num at h1
  funext i; fin_cases i <;> simp <;> linarith

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- ADDED tool, adopts nothing. **The stacked reading map**: the readings `C` at the moments
`0, 1, …, n − 1` of an inside that changes by the known linear law `A`. -/
def stackRead (C : V →ₗ[ℝ] W) (A : V →ₗ[ℝ] V) (n : ℕ) : V →ₗ[ℝ] (Fin n → W) :=
  LinearMap.pi fun k : Fin n => C ∘ₗ (A ^ (k : ℕ))

/-- **The general statement.** The stacked readings determine the inside (any two insides with
the same stacked readings are equal) exactly when only the zero inside reads zero at every one of
the moments. -/
theorem stack_determines_iff (C : V →ₗ[ℝ] W) (A : V →ₗ[ℝ] V) (n : ℕ) :
    Function.Injective (stackRead C A n) ↔
      ∀ z, (∀ k : Fin n, C ((A ^ (k : ℕ)) z) = 0) → z = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun z => ?_
  constructor
  · intro h hz; exact h (funext hz)
  · intro h hz; exact h fun k => congrFun hz k

/-- **For an inside that does not change, repeated moments add nothing**: with `A = 1` and
`n ≥ 1` moments, the stacked readings determine the inside exactly when one reading does. -/
theorem stack_static (C : V →ₗ[ℝ] W) {n : ℕ} (hn : 0 < n) :
    Function.Injective (stackRead C 1 n) ↔ Function.Injective C := by
  rw [stack_determines_iff, injective_iff_map_eq_zero]
  simp only [one_pow, Module.End.one_apply]
  constructor
  · intro h z hz; exact h z fun _ => hz
  · intro h z hz; exact h z (hz ⟨0, hn⟩)

end Readings

/-! ## 10. Caution (b): a self-sustaining state read by a linear fit -/

/-- **A self-sustaining state looks driven to a fit that sees only the local slope.** One place,
round trip `1`, response `2 y / (1 + y)`, no drive at all: the lit state is `1`, and the local
slope there is `1/2`. A linear self-exciting form `e = a e + μ` matched to the level and the local
slope (`a = 1/2`) needs an outside rate `μ = 1/2 > 0`. -/
theorem lit_looks_driven :
    (1 : ℝ) = CoupledMemory.answer 2 (1 * 1 + 0) ∧
      HasDerivAt (CoupledMemory.answer 2) (1 / 2) 1 ∧
      (1 : ℝ) = 1 * (1 / 2) * 1 + 1 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [CoupledMemory.answer_of_pos (by norm_num)]; norm_num
  · have := CoupledMemory.answer_hasDerivAt (γ := 2) (b := 1) one_pos
    convert this using 1; norm_num

end

end ObeliskV1.RecordSharpenings
