import ObeliskV6.Bridges.ShadowReturn

/-!
# Join: what the squared-modulus shadow forces for every `f(|·|)`, and what requires squaring

Lean core only, rational arithmetic. Settles the `|V|²` shadow choice across `Bridges.FlowShadow`,
`Bridges.FusionShadow`, `Bridges.DefectShadow`, and `Bridges.ShadowReturn` from the forced-or-chosen
audit.

**Forced:** return indivisibility (`idT → shadow → idT`) holds for every even positive-off-zero
entrywise weight `IsShadowFn f`. **The stated choice:** squaring `|·|²` is genuinely required for
the `Rep(S₃)` shadow kernel and the interior rotation's step-to-step divisibility threshold.

**General entrywise shadow.** For any weight map `f : Rat → Rat` satisfying `IsShadowFn f`
(`f 0 = 0`, `f (−x) = f x`, and `0 < f x` for `x ≠ 0`) and any `n × n` operator `M` with no zero
column, `shadowF f n M` applies `f` entrywise and normalises each column (`shadowF_stochastic`).

**1. Forced across every `IsShadowFn f` (squaring is not needed).**
* `shadowF_diag`: any diagonal matrix with nonzero diagonal entries (such as `I` or `−I`) has
  `shadowF f n D = idT` for every `IsShadowFn f`.
* `shadowF_spread`: if column `k` of `M` has two distinct nonzero entries (`i₁ ≠ i₂`), then
  `0 < shadowF f n M i₁ k < 1`.
* `shadowF_no_return`, `shadowF_return_indivisible`: by `ShadowReturn.no_return`, **for every
  `IsShadowFn f`, no stochastic table joins `shadowF f n M` back to `idT`**, and any process passing
  through `shadowF f n M` and returning to `idT` is indivisible.
* Instances valid for every `IsShadowFn f`:
  - `interior_rotation_indivisible_any_f`: the `2 × 2` interior rotation `p I + q A_{−1}` at any
    `p ≠ 0, q ≠ 0` (`I → flow → −I`);
  - `repS3_indivisible_any_f`: the `Rep(S₃)` character transform (`FusionShadow.repS3Chi`);
  - `tyKlein_indivisible_any_f`: the `Rep(D₄)` character transform (`FusionShadow.tyKleinChi`).

**2. Genuinely dependent on squaring (counterexamples with explicit even `IsShadowFn` witnesses).**
* `repS3_kernel_depends_on_squaring`: under `f_abs(x) = |x|` (even, strictly increasing on `[0, ∞)`),
  `IsShadowFn f_abs` holds, yet `shadowF f_abs 3` of the `Rep(S₃)` character table sends
  `repS3_shadow_kernel`'s vector `(1, 1, −2)` to `(1/12, 1/12, −1/6) ≠ 0`.
* `rot_shadow_bias_depends_on_squaring`: at `(p, q) = (4/5, 3/5)` (`p² + q² = 1`), `|·|²` gives
  `sym2 (7/25)` while `f_abs(x) = |x|` gives `sym2 (1/7)` (`1/7 ≠ 7/25`).
* `rot_divides_depends_on_squaring`: under the even `IsShadowFn` witness `f_peak` (`f_peak 0 = 0`,
  `f_peak (±4/5) = 10`, `f_peak x = x²` elsewhere), the rotation step `(12/13, 5/13) → (4/5, 3/5)`
  divides under `|·|²` (`7/25 ≤ 119/169` in `FlowShadow.rot_divides_iff`) yet **fails to divide**
  under `f_peak`.
-/

namespace ObeliskV6.Bridges.ShadowFunction

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open ObeliskV6.Bridges

/-- An even, positive-off-zero shadow weight function `f(|·|)`. -/
def IsShadowFn (f : Rat → Rat) : Prop :=
  f 0 = 0 ∧ (∀ x, f (-x) = f x) ∧ ∀ x, x ≠ 0 → 0 < f x

/-- Column sum of `f (M i k)` over `i < n`. -/
def colSum (f : Rat → Rat) (n : Nat) (M : Nat → Nat → Rat) (k : Nat) : Rat :=
  sumTo n (fun i => f (M i k))

/-- Column-normalised `f`-shadow of `M`. -/
def shadowF (f : Rat → Rat) (n : Nat) (M : Nat → Nat → Rat) : ChanceTable :=
  fun i k => f (M i k) / colSum f n M k

/-- Every `k < n` has at least one nonzero entry in column `k`. -/
def NoZeroCol (n : Nat) (M : Nat → Nat → Rat) : Prop :=
  ∀ k, k < n → ∃ i, i < n ∧ M i k ≠ 0

theorem f_nonneg {f : Rat → Rat} (hf : IsShadowFn f) (x : Rat) : 0 ≤ f x := by
  by_cases hx : x = 0
  · subst hx; rw [hf.1]; grind
  · exact Rat.le_of_lt (hf.2.2 x hx)

theorem colSum_pos {f : Rat → Rat} (hf : IsShadowFn f) {n : Nat} {M : Nat → Nat → Rat}
    (hM : NoZeroCol n M) {k : Nat} (hk : k < n) : 0 < colSum f n M k := by
  obtain ⟨i, hi, hne⟩ := hM k hk
  have hpos : 0 < f (M i k) := hf.2.2 _ hne
  have hle : f (M i k) ≤ colSum f n M k :=
    ShadowReturn.term_le_sum n (fun j => f (M j k)) (fun j _ => f_nonneg hf _) i hi
  grind

private theorem div_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hne : b ≠ 0 := by grind
  have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hne
  have hbinv : 0 ≤ b⁻¹ := by
    have hsq : 0 ≤ b⁻¹ * b⁻¹ := by
      rcases Rat.le_total (a := 0) (b := b⁻¹) with h | h
      · exact Rat.mul_nonneg h h
      · have h' : 0 ≤ -b⁻¹ := by grind
        have := Rat.mul_nonneg h' h'
        grind
    have h2 : 0 ≤ b * (b⁻¹ * b⁻¹) := Rat.mul_nonneg (Rat.le_of_lt hb) hsq
    have h3 : b * (b⁻¹ * b⁻¹) = b⁻¹ := by
      calc b * (b⁻¹ * b⁻¹) = (b * b⁻¹) * b⁻¹ := by grind
        _ = b⁻¹ := by rw [h1]; grind
    rw [h3] at h2; exact h2
  have : a / b = a * b⁻¹ := by grind
  rw [this]
  exact Rat.mul_nonneg ha hbinv

private theorem sumTo_div_const (m : Nat) (g : Nat → Rat) (c : Rat) :
    sumTo m (fun i => g i / c) = sumTo m g / c := by
  induction m with
  | zero => simp [sumTo]; grind
  | succ m ih =>
    simp only [sumTo]
    rw [ih]
    grind

/-- `shadowF f n M` is stochastic for every `IsShadowFn f` and every `M` without zero columns. -/
theorem shadowF_stochastic {f : Rat → Rat} (hf : IsShadowFn f) {n : Nat} {M : Nat → Nat → Rat}
    (hM : NoZeroCol n M) : Stochastic n (shadowF f n M) := by
  refine ⟨fun i k _ hk => ?_, fun k hk => ?_⟩
  · exact div_nonneg_of_pos (f_nonneg hf _) (colSum_pos hf hM hk)
  · simp only [shadowF]
    rw [sumTo_div_const]
    change colSum f n M k / colSum f n M k = 1
    have hpos := colSum_pos hf hM hk
    have hinv : colSum f n M k * (colSum f n M k)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    grind

/-- Any nonzero-diagonal matrix has `shadowF f n D = idT`, for every `IsShadowFn f`. -/
theorem shadowF_diag {f : Rat → Rat} (hf : IsShadowFn f) {n : Nat} {D : Nat → Nat → Rat}
    (hdiag : ∀ i k, i < n → k < n → i ≠ k → D i k = 0)
    (honz : ∀ k, k < n → D k k ≠ 0) :
    TEq n (shadowF f n D) idT := by
  intro i k hi hk
  have hsum : colSum f n D k = f (D k k) := by
    simp only [colSum]
    rw [sumTo_single n k (fun j => f (D j k)) hk]
    intro j hj hne
    rw [hdiag j k hj hk hne, hf.1]
  simp only [shadowF, hsum, idT]
  by_cases hik : i = k
  · subst hik
    simp only [ite_true]
    have hpos : 0 < f (D i i) := hf.2.2 _ (honz i hi)
    have hinv : f (D i i) * (f (D i i))⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    grind
  · simp only [hik, ite_false]
    rw [hdiag i k hi hk hik, hf.1]
    grind

/-- Two distinct nonzero entries in column `k` force `0 < shadowF f n M i₁ k < 1`. -/
theorem shadowF_spread {f : Rat → Rat} (hf : IsShadowFn f) {n : Nat} {M : Nat → Nat → Rat}
    {i₁ i₂ k : Nat} (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hne : i₁ ≠ i₂)
    (h1 : M i₁ k ≠ 0) (h2 : M i₂ k ≠ 0) :
    0 < shadowF f n M i₁ k ∧ shadowF f n M i₁ k < 1 := by
  have hp1 : 0 < f (M i₁ k) := hf.2.2 _ h1
  have hp2 : 0 < f (M i₂ k) := hf.2.2 _ h2
  -- Split `i₁` out of `colSum`, then bound the rest below by `f (M i₂ k) > 0`
  have hsplit : colSum f n M k - sumTo n (fun j => if j = i₁ then 0 else f (M j k)) = f (M i₁ k) := by
    simp only [colSum]
    rw [sumTo_sub]
    have heq : sumTo n (fun j => f (M j k) - (if j = i₁ then 0 else f (M j k))) =
        sumTo n (fun j => if j = i₁ then f (M i₁ k) else 0) := by
      apply sumTo_congr; intro j _; by_cases h : j = i₁ <;> simp [h] <;> grind
    rw [heq, sumTo_single n i₁ _ hi₁ (fun j _ h => by simp [h])]
    simp
  have hrest : f (M i₂ k) ≤ sumTo n (fun j => if j = i₁ then 0 else f (M j k)) := by
    have := ShadowReturn.term_le_sum n (fun j => if j = i₁ then 0 else f (M j k))
      (fun j _ => by by_cases h : j = i₁ <;> simp [h, f_nonneg hf]) i₂ hi₂
    simpa [Ne.symm hne] using this
  have hcol : f (M i₁ k) < colSum f n M k := by grind
  have hcpos : 0 < colSum f n M k := by grind
  have hinv : colSum f n M k * (colSum f n M k)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hbinv_nn : 0 ≤ (colSum f n M k)⁻¹ := div_nonneg_of_pos (by decide +kernel : (0 : Rat) ≤ 1) hcpos |> fun h => by grind
  have hbinv_pos : 0 < (colSum f n M k)⁻¹ := by
    have : (colSum f n M k)⁻¹ ≠ 0 := fun e => by rw [e] at hinv; grind
    grind
  simp only [shadowF]
  constructor
  · have : f (M i₁ k) / colSum f n M k = f (M i₁ k) * (colSum f n M k)⁻¹ := by grind
    rw [this]; exact Rat.mul_pos hp1 hbinv_pos
  · have hdiff : 0 < (colSum f n M k - f (M i₁ k)) * (colSum f n M k)⁻¹ :=
      Rat.mul_pos (by grind) hbinv_pos
    grind

/-- **Forced no-return:** for every `IsShadowFn f`, if `M` has no zero column and one column with
two nonzero entries, no stochastic table joins `shadowF f n M` back to `idT`. -/
theorem shadowF_no_return {f : Rat → Rat} (hf : IsShadowFn f) {n : Nat} {M : Nat → Nat → Rat}
    (hM : NoZeroCol n M) {i₁ i₂ k : Nat} (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hk : k < n)
    (hne : i₁ ≠ i₂) (h1 : M i₁ k ≠ 0) (h2 : M i₂ k ≠ 0) :
    ¬ ∃ K, Stochastic n K ∧ Joins n K (shadowF f n M) idT := by
  obtain ⟨hlo, hhi⟩ := shadowF_spread hf hi₁ hi₂ hne h1 h2
  exact ShadowReturn.no_return n (shadowF f n M) (shadowF_stochastic hf hM) i₁ k hi₁ hk hlo hhi

/-- Process `idT → shadowF f n M → idT`. -/
def returnProc (f : Rat → Rat) (n : Nat) (M : Nat → Nat → Rat) : Nat → ChanceTable
  | 1 => shadowF f n M
  | _ => idT

/-- **Forced indivisibility:** `returnProc f n M` is indivisible for every `IsShadowFn f`. -/
theorem shadowF_return_indivisible {f : Rat → Rat} (hf : IsShadowFn f) {n : Nat}
    {M : Nat → Nat → Rat} (hM : NoZeroCol n M) {i₁ i₂ k : Nat}
    (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hk : k < n) (hne : i₁ ≠ i₂)
    (h1 : M i₁ k ≠ 0) (h2 : M i₂ k ≠ 0) :
    Indivisible n (returnProc f n M) := by
  intro hdiv
  obtain ⟨K, hK, hJ⟩ := hdiv 1 2 (by decide)
  exact shadowF_no_return hf hM hi₁ hi₂ hk hne h1 h2 ⟨K, hK, hJ⟩

/-! ## Concrete instances holding for every `IsShadowFn f` -/

/-- `2 × 2` rotation matrix entries `[[p, q], [−q, p]]`. -/
def rotMat (p q : Rat) : Nat → Nat → Rat
  | 0, 0 => p
  | 0, 1 => q
  | 1, 0 => -q
  | 1, 1 => p
  | _, _ => 0

/-- For every `IsShadowFn f` and every `p ≠ 0, q ≠ 0`, the interior rotation return is indivisible. -/
theorem interior_rotation_indivisible_any_f {f : Rat → Rat} (hf : IsShadowFn f)
    {p q : Rat} (hp : p ≠ 0) (hq : q ≠ 0) :
    Indivisible 2 (returnProc f 2 (rotMat p q)) := by
  have hM : NoZeroCol 2 (rotMat p q) := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · have : k = 0 := by omega
      subst this; exact ⟨0, by decide, hp⟩
    · exact ⟨0, by decide, hq⟩
  exact shadowF_return_indivisible hf hM (i₁ := 0) (i₂ := 1) (k := 0)
    (by decide) (by decide) (by decide) (by decide) hp (by simp [rotMat]; grind)

/-- `Rep(S₃)` character matrix `U_{a, k} = χ_k(a)` (unnormalised columns; column scaling cancels
for homogeneous `f`, and `NoZeroCol` + two nonzero entries hold directly). -/
def repS3Mat (a k : Nat) : Rat := (FusionShadow.repS3Chi k a : Rat)

/-- For every `IsShadowFn f`, the `Rep(S₃)` character shadow process is indivisible. -/
theorem repS3_indivisible_any_f {f : Rat → Rat} (hf : IsShadowFn f) :
    Indivisible 3 (returnProc f 3 repS3Mat) := by
  have hM : NoZeroCol 3 repS3Mat := by
    intro k hk
    refine ⟨0, by decide, ?_⟩
    rcases k with _ | _ | k <;> simp [repS3Mat, FusionShadow.repS3Chi]
  exact shadowF_return_indivisible hf hM (i₁ := 0) (i₂ := 1) (k := 0)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [repS3Mat, FusionShadow.repS3Chi])
    (by simp [repS3Mat, FusionShadow.repS3Chi])

/-- `Rep(D₄)` character matrix `U_{a, k} = χ_k(a)`. -/
def tyKleinMat (a k : Nat) : Rat := (FusionShadow.tyKleinChi k a : Rat)

/-- For every `IsShadowFn f`, the `Rep(D₄)` character shadow process is indivisible. -/
theorem tyKlein_indivisible_any_f {f : Rat → Rat} (hf : IsShadowFn f) :
    Indivisible 5 (returnProc f 5 tyKleinMat) := by
  have hM : NoZeroCol 5 tyKleinMat := by
    intro k hk
    refine ⟨0, by decide, ?_⟩
    rcases k with _ | _ | _ | _ | k <;> simp [tyKleinMat, FusionShadow.tyKleinChi]
  exact shadowF_return_indivisible hf hM (i₁ := 0) (i₂ := 1) (k := 0)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [tyKleinMat, FusionShadow.tyKleinChi])
    (by simp [tyKleinMat, FusionShadow.tyKleinChi])

/-! ## Counterexamples: what genuinely requires squaring -/

/-- Absolute-value weight `f_abs(x) = |x|` (first power instead of square). -/
def fAbs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem fAbs_isShadowFn : IsShadowFn fAbs := by
  refine ⟨by simp [fAbs], fun x => ?_, fun x hx => ?_⟩
  · simp only [fAbs]
    by_cases h1 : 0 ≤ -x <;> by_cases h2 : 0 ≤ x <;> simp [h1, h2] <;> grind
  · simp only [fAbs]
    by_cases h : 0 ≤ x <;> simp [h] <;> grind

/-- **`repS3_shadow_kernel` depends on squaring:** under `fAbs(x) = |x|`, the `Rep(S₃)` shadow no
longer sends `(1, 1, −2)` to zero (row `0` gives `1/12 ≠ 0`). -/
theorem repS3_kernel_depends_on_squaring :
    sumTo 3 (fun j => shadowF fAbs 3 repS3Mat 0 j * (if j = 2 then -2 else 1)) = 1 / 12 ∧
      (1 / 12 : Rat) ≠ 0 := by
  decide +kernel

/-- **Rotation shadow bias depends on squaring:** at `(p, q) = (4/5, 3/5)` (`p² + q² = 1`),
`shadowM` (`|·|²`) has `(0, 0)` entry `16/25` (bias `7/25`), while `shadowF fAbs` has `4/7`
(bias `1/7`). -/
theorem rot_shadow_bias_depends_on_squaring :
    shadowF fAbs 2 (rotMat (4 / 5) (3 / 5)) 0 0 = 4 / 7 ∧
      FlowShadow.shadowM (FlowShadow.flow (FlowShadow.Ac (-1)) (4 / 5) (3 / 5)) 0 0 = 16 / 25 ∧
      (4 / 7 : Rat) ≠ 16 / 25 := by
  decide +kernel

/-- Even positive-off-zero shadow function spiking at `|x| = 4/5`. -/
def fPeak (x : Rat) : Rat :=
  if x = 0 then 0 else if x * x = 16 / 25 then 10 else x * x

theorem fPeak_isShadowFn : IsShadowFn fPeak := by
  refine ⟨by simp [fPeak], fun x => ?_, fun x hx => ?_⟩
  · simp only [fPeak]
    have hsq : (-x) * (-x) = x * x := by grind
    have h0 : (-x = 0) ↔ (x = 0) := by grind
    by_cases hz : x = 0
    · subst hz; simp
    · have hnz : -x ≠ 0 := by grind
      simp [hz, hnz, hsq]
  · simp only [fPeak, hx, ite_false]
    by_cases h : x * x = 16 / 25
    · simp [h]; grind
    · simp [h]
      rcases Rat.le_total (a := 0) (b := x) with h0 | h0
      · have hp : 0 < x := by grind
        exact Rat.mul_pos hp hp
      · have hp : 0 < -x := by grind
        have := Rat.mul_pos hp hp
        grind

/-- **`rot_divides_iff` depends on squaring:** from `(12/13, 5/13)` to `(4/5, 3/5)`, the `|·|²`
shadow divides (`7/25 = (119/4225⁻¹? )`, `|7/25| ≤ |119/169|`), whereas `shadowF fPeak` fails to
divide. -/
theorem rot_divides_depends_on_squaring :
    DividesFrom 2
      (FlowShadow.shadowM (FlowShadow.flow (FlowShadow.Ac (-1)) (12 / 13) (5 / 13)))
      (FlowShadow.shadowM (FlowShadow.flow (FlowShadow.Ac (-1)) (4 / 5) (3 / 5))) ∧
    ¬ DividesFrom 2
      (shadowF fPeak 2 (rotMat (12 / 13) (5 / 13)))
      (shadowF fPeak 2 (rotMat (4 / 5) (3 / 5))) := by
  constructor
  · rw [FlowShadow.rot_divides_iff _ _ _ _ (by decide +kernel) (by decide +kernel)]
    refine ⟨(7 / 25) / (119 / 169), by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rintro ⟨K, hK, hJ⟩
    -- Under `fPeak`, `G₁` at `(12/13, 5/13)` is `sym2 (119/169)` (`(0,0) = 144/169`, `(1,0) = 25/169`),
    -- while `G₂` at `(4/5, 3/5)` is `sym2 (241/259)` (`(0,0) = 250/259`, `(1,0) = 9/259`).
    have hG1_00 : shadowF fPeak 2 (rotMat (12 / 13) (5 / 13)) 0 0 = 144 / 169 := by decide +kernel
    have hG1_10 : shadowF fPeak 2 (rotMat (12 / 13) (5 / 13)) 1 0 = 25 / 169 := by decide +kernel
    have hG1_01 : shadowF fPeak 2 (rotMat (12 / 13) (5 / 13)) 0 1 = 25 / 169 := by decide +kernel
    have hG1_11 : shadowF fPeak 2 (rotMat (12 / 13) (5 / 13)) 1 1 = 144 / 169 := by decide +kernel
    have hG2_00 : shadowF fPeak 2 (rotMat (4 / 5) (3 / 5)) 0 0 = 250 / 259 := by decide +kernel
    have hG2_01 : shadowF fPeak 2 (rotMat (4 / 5) (3 / 5)) 0 1 = 9 / 259 := by decide +kernel
    have e00 := hJ 0 0 (by decide) (by decide)
    have e01 := hJ 0 1 (by decide) (by decide)
    simp only [tmul, sumTo] at e00 e01
    rw [hG1_00, hG1_10, hG2_00] at e00
    rw [hG1_01, hG1_11, hG2_01] at e01
    have hk0 : 0 ≤ K 0 0 ∧ K 0 0 ≤ 1 :=
      ⟨hK.1 0 0 (by decide) (by decide), ShadowReturn.entry_le_one 2 K hK 0 0 (by decide) (by decide)⟩
    have hk1 : 0 ≤ K 0 1 ∧ K 0 1 ≤ 1 :=
      ⟨hK.1 0 1 (by decide) (by decide), ShadowReturn.entry_le_one 2 K hK 0 1 (by decide) (by decide)⟩
    grind

end ObeliskV6.Bridges.ShadowFunction
