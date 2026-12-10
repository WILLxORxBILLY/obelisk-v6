import ObeliskV6.Analysis.Games.ParityFit

/-!
# Games — the common information of the noisy parity family

Mathlib. Natural logarithm (one bit is `log 2`). The answers `S ∈ {±1}ⁿ` of `n` agents have the
noisy parity law `P_λ(s) = 2⁻ⁿ (1 + λ ∏ sᵢ)` (`ObeliskV6.Analysis.Games.ParityFit.parity`).

**Wyner's common information.** A *decomposition* (`Decomp`) is a finite shared source `W` with
law `q` such that, given `W = w`, the answers are independent with means `a w i`, and the mixture
is `P_λ`. Its information is `I(S; W) = H(S) − Σ_w q(w) H(S | W = w)` (`info`). The common
information is `C_n(λ) = inf I(S; W)` over all decompositions (`wyner`): the least shared
randomness from which independent agents can produce the relation.

With `f(a) = log 2 − h((1 + a)/2)` (`fN`, the information in a reading of mean `a`) and
`g_n(z) = n f(|z|^{1/n})` (`g`):

* `psi_convex`: `v ↦ f(e^v)` is convex on `v ≤ 0`; `sum_fN_ge` (**Jensen**): `Σᵢ f(aᵢ) ≥ g_n(∏ aᵢ)`
  — for a fixed product of conditional means, equal magnitudes carry the least information.
* `info_eq`: `I(S; W) = Σ_w q(w) Σᵢ f(a w i) − f(λ)`; `moment`: `Σ_w q(w) ∏ᵢ a w i = λ`.
* `realize` (**the optimal shared source**): for each point `z ∈ [−1, 1]`, a uniformly random sign
  pattern `R` with `∏ Rᵢ = sign z`, and answers independent given `R` with means `|z|^{1/n} Rᵢ`,
  produce `P_z` exactly, every proper marginal included, at information `g_n(z) − f(z)`; mixing
  such sources over points `z_v` with weights `θ_v` produces `P_λ`, `λ = Σ θ_v z_v`, at
  `Σ θ_v g_n(z_v) − f(λ)`.
* **`wyner_eq`: `C_n(λ) = Ĝ_n(λ) − f(λ)`, where `Ĝ_n` is the lower convex envelope of `g_n` on
  `[−1, 1]` (`env`, the least average of `g_n` over finite laws on `[−1, 1]` with mean `λ`).** Exact,
  for every `n ≥ 1` and every `λ ∈ [−1, 1]`.
* `wyner_one`: `C_n(±1) = (n − 1) log 2`: `n − 1` bits for the sharp relation.
* Two-sided bounds, sharp where they meet: `env_le_g` (`Ĝ_n(λ) ≤ g_n(λ)`), `env_le_chord`
  (`Ĝ_n(λ) ≤ (|λ|/z₀) g_n(z₀)` for `|λ| ≤ z₀`, by mixing silence with the source at `z₀`),
  `env_ge_affine` (every affine minorant `c + s z ≤ g_n(z)` on `[0, 1]` with `s ≥ 0` gives
  `Ĝ_n(λ) ≥ c + s|λ|`).
* `wyner_line`: if `κ z ≤ g_n(z)` on `[0, 1]` with equality at `z₀ > 0`, then
  `C_n(λ) = κ|λ| − f(λ)` for `|λ| ≤ z₀`; `wyner_support`: if an affine minorant with `s ≥ 0`
  touches `g_n` at `|λ|`, then `C_n(λ) = g_n(λ) − f(λ)`. The exact rational certificate
  `engine/games/parity_wyner.py` supplies these minorants for each `n` it treats: the tangent line
  `κ_n z` with `z_n = a_n^n`, `a_n f'(a_n) = n f(a_n)`, and the supporting lines above `z_n`.
-/

namespace ObeliskV6.Analysis.Games.ParityWyner

open Finset Real ObeliskV6.Analysis.Information.Shannon ObeliskV6.Analysis.Games.ParityFit

noncomputable section

/-! ## The information in one reading -/

/-- `f(a) = log 2 − h((1 + a)/2)`. -/
def fN (a : ℝ) : ℝ := Real.log 2 - binEnt ((1 + a) / 2)

theorem binEnt_eq (p : ℝ) : binEnt p = Real.binEntropy p := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; rfl

theorem fN_neg (a : ℝ) : fN (-a) = fN a := by
  unfold fN binEnt
  rw [show 1 - (1 + -a) / 2 = (1 + a) / 2 by ring, show (1 + -a) / 2 = 1 - (1 + a) / 2 by ring]
  ring

theorem fN_abs (a : ℝ) : fN |a| = fN a := by
  rcases abs_choice a with h | h <;> rw [h]; exact fN_neg a

theorem fN_nonneg (a : ℝ) : 0 ≤ fN a := by
  unfold fN; rw [binEnt_eq]; linarith [Real.binEntropy_le_log_two (p := (1 + a) / 2)]

theorem fN_zero : fN 0 = 0 := by
  unfold fN; rw [binEnt_eq, show ((1:ℝ) + 0) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv, sub_self]

theorem fN_one : fN 1 = Real.log 2 := by
  unfold fN binEnt; norm_num

/-- `ψ(v) = f(e^v)`. -/
def psi (v : ℝ) : ℝ := fN (Real.exp v)

theorem hasDerivAt_psi {v : ℝ} (hv : v < 0) :
    HasDerivAt psi (Real.exp v / 2 * (Real.log (1 + Real.exp v) - Real.log (1 - Real.exp v))) v := by
  have ht : Real.exp v < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hv
  have ht0 : 0 < Real.exp v := Real.exp_pos v
  have hp : HasDerivAt (fun v => (1 + Real.exp v) / 2) (Real.exp v / 2) v := by
    simpa using ((Real.hasDerivAt_exp v).const_add 1).div_const 2
  have hq : HasDerivAt (fun v => 1 - (1 + Real.exp v) / 2) (-(Real.exp v / 2)) v := by
    simpa using hp.const_sub 1
  have hpne : (1 + Real.exp v) / 2 ≠ 0 := by positivity
  have hqne : 1 - (1 + Real.exp v) / 2 ≠ 0 := by intro h; linarith
  have h1 := (Real.hasDerivAt_negMulLog hpne).comp v hp
  have h2 := (Real.hasDerivAt_negMulLog hqne).comp v hq
  have hsum := (h1.add h2).const_sub (Real.log 2)
  have e1 : Real.log ((1 + Real.exp v) / 2) = Real.log (1 + Real.exp v) - Real.log 2 :=
    Real.log_div (by positivity) (by norm_num)
  have e2 : Real.log (1 - (1 + Real.exp v) / 2) = Real.log (1 - Real.exp v) - Real.log 2 := by
    rw [show 1 - (1 + Real.exp v) / 2 = (1 - Real.exp v) / 2 by ring]
    exact Real.log_div (by linarith) (by norm_num)
  unfold psi fN binEnt
  convert hsum using 1
  · rfl
  · rw [e1, e2]; ring

/-- The second derivative of `ψ`. -/
def psi2 (v : ℝ) : ℝ :=
  Real.exp v / 2 * (Real.log (1 + Real.exp v) - Real.log (1 - Real.exp v)) +
    Real.exp v / 2 * (Real.exp v / (1 + Real.exp v) + Real.exp v / (1 - Real.exp v))

theorem hasDerivAt_psi' {v : ℝ} (hv : v < 0) :
    HasDerivAt (fun v => Real.exp v / 2 * (Real.log (1 + Real.exp v) - Real.log (1 - Real.exp v)))
      (psi2 v) v := by
  have ht : Real.exp v < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hv
  have ha : HasDerivAt (fun v => Real.exp v / 2) (Real.exp v / 2) v :=
    (Real.hasDerivAt_exp v).div_const 2
  have hl1 : HasDerivAt (fun v => Real.log (1 + Real.exp v)) (Real.exp v / (1 + Real.exp v)) v := by
    simpa using ((Real.hasDerivAt_exp v).const_add 1).log (by positivity)
  have hl2 : HasDerivAt (fun v => Real.log (1 - Real.exp v)) (-Real.exp v / (1 - Real.exp v)) v := by
    simpa using ((Real.hasDerivAt_exp v).const_sub 1).log (by linarith)
  convert ha.mul (hl1.sub hl2) using 1
  unfold psi2
  simp only [Pi.sub_apply]
  ring

theorem psi2_nonneg {v : ℝ} (hv : v < 0) : 0 ≤ psi2 v := by
  have ht : Real.exp v < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hv
  have ht0 : 0 < Real.exp v := Real.exp_pos v
  unfold psi2
  have hlog : Real.log (1 - Real.exp v) ≤ Real.log (1 + Real.exp v) :=
    Real.log_le_log (by linarith) (by linarith)
  have h1 : 0 ≤ Real.exp v / (1 + Real.exp v) := by positivity
  have h2 : 0 ≤ Real.exp v / (1 - Real.exp v) := div_nonneg ht0.le (by linarith)
  have := mul_nonneg (by positivity : (0:ℝ) ≤ Real.exp v / 2) (sub_nonneg.mpr hlog)
  have := mul_nonneg (by positivity : (0:ℝ) ≤ Real.exp v / 2) (add_nonneg h1 h2)
  linarith

theorem continuous_psi : Continuous psi := by
  unfold psi fN binEnt
  fun_prop

/-- **`v ↦ f(e^v)` is convex on `v ≤ 0`.** -/
theorem psi_convex : ConvexOn ℝ (Set.Iic 0) psi := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic 0) continuous_psi.continuousOn
    (f' := fun v => Real.exp v / 2 * (Real.log (1 + Real.exp v) - Real.log (1 - Real.exp v)))
    (f'' := psi2) ?_ ?_ ?_
  · intro x hx; rw [interior_Iic] at hx; exact (hasDerivAt_psi hx).hasDerivWithinAt
  · intro x hx; rw [interior_Iic] at hx; exact (hasDerivAt_psi' hx).hasDerivWithinAt
  · intro x hx; rw [interior_Iic] at hx; exact psi2_nonneg hx

/-- `g_n(z) = n f(|z|^{1/n})`. -/
def g (n : ℕ) (z : ℝ) : ℝ := n * fN (|z| ^ ((1 : ℝ) / n))

theorem g_nonneg (n : ℕ) (z : ℝ) : 0 ≤ g n z := mul_nonneg (Nat.cast_nonneg n) (fN_nonneg _)

theorem g_abs (n : ℕ) (z : ℝ) : g n |z| = g n z := by unfold g; rw [abs_abs]

theorem g_zero {n : ℕ} (hn : 0 < n) : g n 0 = 0 := by
  unfold g
  rw [abs_zero, Real.zero_rpow (by positivity), fN_zero, mul_zero]

theorem g_one (n : ℕ) : g n 1 = n * Real.log 2 := by
  unfold g; rw [abs_one, Real.one_rpow, fN_one]

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Jensen**: `Σᵢ f(aᵢ) ≥ g_n(∏ aᵢ)`. -/
theorem sum_fN_ge (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    g n (∏ i, a i) ≤ ∑ i, fN (a i) := by
  by_cases h0 : ∃ i, a i = 0
  · obtain ⟨i, hi⟩ := h0
    have : ∏ i, a i = 0 := Finset.prod_eq_zero (mem_univ i) hi
    rw [this, g_zero hn]
    exact sum_nonneg fun i _ => fN_nonneg _
  push Not at h0
  have hpos : ∀ i, 0 < |a i| := fun i => abs_pos.mpr (h0 i)
  have hv : ∀ i, Real.log |a i| ∈ Set.Iic (0 : ℝ) := fun i =>
    Real.log_nonpos (abs_nonneg _) (ha i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ := psi_convex.map_sum_le (t := univ) (w := fun _ => (1 : ℝ) / n)
    (p := fun i => Real.log |a i|) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp) (fun i _ => hv i)
  simp only [smul_eq_mul] at hJ
  have hl : ∀ i, psi (Real.log |a i|) = fN (a i) := fun i => by
    unfold psi; rw [Real.exp_log (hpos i), fN_abs]
  simp only [hl] at hJ
  have hprod : |∏ i, a i| ^ ((1 : ℝ) / n) = Real.exp (1 / (n : ℝ) * ∑ i, Real.log |a i|) := by
    rw [Finset.abs_prod, Real.rpow_def_of_pos (Finset.prod_pos fun i _ => hpos i),
      Real.log_prod (fun i _ => (hpos i).ne'), mul_comm]
  unfold psi at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
  unfold g
  rw [hprod]
  calc (n : ℝ) * fN (Real.exp (1 / (n : ℝ) * ∑ i, Real.log |a i|))
      ≤ n * (1 / n * ∑ i, fN (a i)) := mul_le_mul_of_nonneg_left hJ hn'.le
    _ = ∑ i, fN (a i) := by field_simp

/-! ## Product laws -/

/-- The law of `n` independent answers with means `a i`. -/
def prodLaw (a : Fin n → ℝ) (s : Fin n → Bool) : ℝ := ∏ i, (1 + a i * sgn (s i)) / 2

theorem sum_prod (h : Fin n → Bool → ℝ) :
    ∑ s : Fin n → Bool, ∏ i, h i (s i) = ∏ i, (h i false + h i true) := by
  rw [← Fintype.prod_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, add_comm]

theorem sum_prodLaw (a : Fin n → ℝ) : ∑ s, prodLaw a s = 1 := by
  unfold prodLaw
  have := sum_prod (n := n) (fun i b => (1 + a i * sgn b) / 2)
  rw [this]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [sgn]; ring

theorem moment_prodLaw (a : Fin n → ℝ) : ∑ s, prodLaw a s * chi s = ∏ i, a i := by
  unfold prodLaw chi
  simp only [← Finset.prod_mul_distrib]
  have := sum_prod (n := n) (fun i b => (1 + a i * sgn b) / 2 * sgn b)
  rw [this]
  refine prod_congr rfl fun i _ => ?_
  simp [sgn]; ring

theorem prodLaw_nonneg (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) (s : Fin n → Bool) :
    0 ≤ prodLaw a s := by
  unfold prodLaw
  refine Finset.prod_nonneg fun i _ => ?_
  have := abs_le.mp (ha i)
  cases s i <;> simp [sgn] <;> linarith

theorem sum_chi (hn : 0 < n) : ∑ s : Fin n → Bool, chi s = 0 := by
  unfold chi
  have := sum_prod (n := n) (fun _ b => sgn b)
  rw [this]
  exact Finset.prod_eq_zero (i := ⟨0, hn⟩) (mem_univ _) (by simp [sgn])

theorem chi_sq' (s : Fin n → Bool) : chi s * chi s = 1 := by
  rcases chi_sq s with h | h <;> rw [h] <;> norm_num

theorem moment_parity (hn : 0 < n) (lam : ℝ) : ∑ s : Fin n → Bool, parity lam s * chi s = lam := by
  unfold parity
  have : ∀ s : Fin n → Bool, (1 + lam * chi s) / 2 ^ n * chi s = chi s / 2 ^ n + lam / 2 ^ n := by
    intro s
    rw [div_mul_eq_mul_div, add_mul, one_mul, mul_assoc, chi_sq', mul_one, add_div]
  simp only [this, sum_add_distrib, ← Finset.sum_div, sum_chi hn, sum_const, card_univ,
    nsmul_eq_mul, card_conf]
  field_simp
  ring

/-- `negMulLog` of a product spreads over the factors. -/
theorem negMulLog_prod (x : Fin n → ℝ) :
    negMulLog (∏ i, x i) = ∑ j, negMulLog (x j) * ∏ i ∈ univ.erase j, x i := by
  have key : ∀ t : Finset (Fin n), negMulLog (∏ i ∈ t, x i) =
      ∑ j ∈ t, negMulLog (x j) * ∏ i ∈ t.erase j, x i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [prod_insert ha, negMulLog_mul, ih, sum_insert ha, Finset.mul_sum]
      rw [Finset.erase_insert ha]
      congr 1
      · ring
      · refine sum_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        rw [Finset.erase_insert_of_ne hja.symm, prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
  exact key univ

/-- **The entropy of independent answers is the sum of their entropies.** -/
theorem ent_prodLaw (a : Fin n → ℝ) : ent (prodLaw a) = ∑ i, binEnt ((1 + a i) / 2) := by
  unfold ent prodLaw
  simp only [negMulLog_prod]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have : ∀ s : Fin n → Bool, negMulLog ((1 + a j * sgn (s j)) / 2) *
      ∏ i ∈ univ.erase j, (1 + a i * sgn (s i)) / 2 =
      ∏ i, (if i = j then negMulLog ((1 + a i * sgn (s i)) / 2) else (1 + a i * sgn (s i)) / 2) := by
    intro s
    rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    simp only [ite_true]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    simp only [Finset.ne_of_mem_erase hi, ite_false]
  simp only [this]
  have hsp := sum_prod (n := n) (fun i b => if i = j then negMulLog ((1 + a i * sgn b) / 2)
    else (1 + a i * sgn b) / 2)
  rw [hsp, ← Finset.mul_prod_erase univ _ (mem_univ j)]
  simp only [ite_true]
  rw [Finset.prod_eq_one]
  · simp [sgn, binEnt]
    ring_nf
  · intro i hi
    simp only [Finset.ne_of_mem_erase hi, ite_false]
    simp [sgn]; ring

theorem binEnt_eq_fN (a : ℝ) : binEnt ((1 + a) / 2) = Real.log 2 - fN a := by unfold fN; ring

theorem ent_parity' (hn : 0 < n) (lam : ℝ) :
    ent (parity lam : (Fin n → Bool) → ℝ) = n * Real.log 2 - fN lam := by
  rw [ent_parity hn, binEnt_eq_fN]; ring

/-! ## Decompositions and the common information -/

/-- **A decomposition**: a finite shared source `W` with law `q`; given `W = w` the answers are
independent with means `a w i`; the mixture is `P_λ`. -/
structure Decomp (n : ℕ) (lam : ℝ) where
  W : Type
  [fW : Fintype W]
  q : W → ℝ
  a : W → Fin n → ℝ
  q_nonneg : ∀ w, 0 ≤ q w
  q_sum : ∑ w, q w = 1
  a_le : ∀ w i, |a w i| ≤ 1
  mix : ∀ s, ∑ w, q w * prodLaw (a w) s = parity lam s

attribute [instance] Decomp.fW

/-- `I(S; W) = H(S) − Σ_w q(w) H(S | W = w)`. -/
def info {lam : ℝ} (D : Decomp n lam) : ℝ :=
  ent (parity lam : (Fin n → Bool) → ℝ) - ∑ w, D.q w * ent (prodLaw (D.a w))

/-- **Wyner's common information** of the noisy parity family. -/
def wyner (n : ℕ) (lam : ℝ) : ℝ := ⨅ D : Decomp n lam, info D

theorem info_eq (hn : 0 < n) {lam : ℝ} (D : Decomp n lam) :
    info D = ∑ w, D.q w * ∑ i, fN (D.a w i) - fN lam := by
  unfold info
  rw [ent_parity' hn]
  simp only [ent_prodLaw, binEnt_eq_fN, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, sum_sub_distrib, ← Finset.sum_mul, D.q_sum]
  ring

theorem moment (hn : 0 < n) {lam : ℝ} (D : Decomp n lam) : ∑ w, D.q w * ∏ i, D.a w i = lam := by
  refine Eq.trans ?_ (moment_parity hn lam)
  simp only [← D.mix, Finset.sum_mul, ← moment_prodLaw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun s _ => by ring

/-! ## Candidates and the convex envelope -/

/-- A finite law on `[−1, 1]` with mean `λ`. -/
structure Cand (lam : ℝ) where
  V : Type
  [fV : Fintype V]
  θ : V → ℝ
  z : V → ℝ
  θ_nonneg : ∀ v, 0 ≤ θ v
  θ_sum : ∑ v, θ v = 1
  z_le : ∀ v, |z v| ≤ 1
  mean : ∑ v, θ v * z v = lam

attribute [instance] Cand.fV

/-- The average of `g_n` over a candidate. -/
def value (n : ℕ) {lam : ℝ} (c : Cand lam) : ℝ := ∑ v, c.θ v * g n (c.z v)

/-- **The lower convex envelope of `g_n` on `[−1, 1]`.** -/
def env (n : ℕ) (lam : ℝ) : ℝ := ⨅ c : Cand lam, value n c

theorem value_nonneg (n : ℕ) {lam : ℝ} (c : Cand lam) : 0 ≤ value n c :=
  sum_nonneg fun v _ => mul_nonneg (c.θ_nonneg v) (g_nonneg n _)

/-- The point mass at `λ`. -/
def point (lam : ℝ) (h : |lam| ≤ 1) : Cand lam where
  V := Unit
  θ := fun _ => 1
  z := fun _ => lam
  θ_nonneg := fun _ => zero_le_one
  θ_sum := by simp
  z_le := fun _ => h
  mean := by simp

/-- The candidate of a decomposition: the law of `Z = ∏ᵢ a W i`. -/
def candOf (hn : 0 < n) {lam : ℝ} (D : Decomp n lam) : Cand lam where
  V := D.W
  θ := D.q
  z := fun w => ∏ i, D.a w i
  θ_nonneg := D.q_nonneg
  θ_sum := D.q_sum
  z_le := fun w => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => D.a_le w i)
  mean := moment hn D

/-- **Converse**: every decomposition costs at least its candidate's average of `g_n`. -/
theorem value_le_info (hn : 0 < n) {lam : ℝ} (D : Decomp n lam) :
    value n (candOf hn D) - fN lam ≤ info D := by
  rw [info_eq hn]
  unfold value candOf
  simp only
  have : ∑ w, D.q w * g n (∏ i, D.a w i) ≤ ∑ w, D.q w * ∑ i, fN (D.a w i) :=
    sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (sum_fN_ge hn _ (D.a_le w)) (D.q_nonneg w)
  linarith

/-! ## The optimal shared source -/

/-- The sign of a point (`+1` at `0`). -/
def sgnR (z : ℝ) : ℝ := if 0 ≤ z then 1 else -1

theorem sgnR_mul_abs (z : ℝ) : sgnR z * |z| = z := by
  unfold sgnR; split <;> rename_i h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.mp h)]; ring

theorem sgnR_sq (z : ℝ) : sgnR z = 1 ∨ sgnR z = -1 := by unfold sgnR; split <;> simp

/-- The source realising one point `z`: sign patterns `R` with `∏ Rᵢ = sign z`, means `r Rᵢ`. -/
def wt (n : ℕ) (σ : ℝ) (R : Fin n → Bool) : ℝ := (1 + σ * chi R) / 2 ^ n

theorem wt_nonneg (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (R : Fin n → Bool) : 0 ≤ wt n σ R := by
  unfold wt
  apply div_nonneg _ (by positivity)
  rcases hσ with rfl | rfl <;> rcases chi_sq R with h | h <;> rw [h] <;> norm_num

theorem sum_wt (hn : 0 < n) (σ : ℝ) : ∑ R : Fin n → Bool, wt n σ R = 1 := by
  unfold wt
  rw [← Finset.sum_div, sum_add_distrib, ← Finset.mul_sum, sum_chi hn]
  simp [sum_const, card_univ]

/-- **The source for one point produces `P_{σ rⁿ}` exactly.** -/
theorem point_mix (σ r : ℝ) (s : Fin n → Bool) :
    ∑ R, wt n σ R * prodLaw (fun i => r * sgn (R i)) s = parity (σ * r ^ n) s := by
  unfold wt prodLaw parity
  have h1 : ∑ R : Fin n → Bool, ∏ i, (1 + r * sgn (R i) * sgn (s i)) / 2 = 1 := by
    have := sum_prod (n := n) (fun i b => (1 + r * sgn b * sgn (s i)) / 2)
    rw [this]; refine Finset.prod_eq_one fun i _ => ?_; cases s i <;> simp [sgn] <;> ring
  have h2 : ∑ R : Fin n → Bool, chi R * ∏ i, (1 + r * sgn (R i) * sgn (s i)) / 2 =
      r ^ n * chi s := by
    unfold chi
    simp only [← Finset.prod_mul_distrib]
    have := sum_prod (n := n) (fun i b => sgn b * ((1 + r * sgn b * sgn (s i)) / 2))
    rw [this, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases s i <;> simp [sgn] <;> ring
  have : ∀ R : Fin n → Bool, (1 + σ * chi R) / 2 ^ n * ∏ i, (1 + r * sgn (R i) * sgn (s i)) / 2 =
      (∏ i, (1 + r * sgn (R i) * sgn (s i)) / 2) / 2 ^ n +
        σ * (chi R * ∏ i, (1 + r * sgn (R i) * sgn (s i)) / 2) / 2 ^ n := by
    intro R; ring
  simp only [this, sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, h1, h2]
  ring

theorem ent_point (r : ℝ) (R : Fin n → Bool) :
    ent (prodLaw (fun i => r * sgn (R i))) = n * binEnt ((1 + r) / 2) := by
  rw [ent_prodLaw]
  have : ∀ i, binEnt ((1 + r * sgn (R i)) / 2) = binEnt ((1 + r) / 2) := by
    intro i; cases R i <;> simp [sgn, binEnt]
    · rw [show 1 - (1 + -r) / 2 = (1 + r) / 2 by ring, show (1 + -r) / 2 = 1 - (1 + r) / 2 by ring]
      ring
  simp [this]

/-- The decomposition realising a candidate: `W = (v, R)`. -/
def realize (hn : 0 < n) {lam : ℝ} (c : Cand lam) : Decomp n lam where
  W := c.V × (Fin n → Bool)
  q := fun w => c.θ w.1 * wt n (sgnR (c.z w.1)) w.2
  a := fun w i => |c.z w.1| ^ ((1 : ℝ) / n) * sgn (w.2 i)
  q_nonneg := fun w => mul_nonneg (c.θ_nonneg _) (wt_nonneg _ (sgnR_sq _) _)
  q_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_wt hn, mul_one, c.θ_sum]
  a_le := fun w i => by
    rw [abs_mul]
    have h1 : |(|c.z w.1| ^ ((1 : ℝ) / n))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_one (abs_nonneg _) (c.z_le _) (by positivity)
    have h2 : |sgn (w.2 i)| = 1 := by unfold sgn; split <;> simp
    rw [h2, mul_one]; exact h1
  mix := fun s => by
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum, point_mix]
    have hr : ∀ v, sgnR (c.z v) * (|c.z v| ^ ((1 : ℝ) / n)) ^ n = c.z v := by
      intro v
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
        inv_mul_cancel₀ (by exact_mod_cast hn.ne'), Real.rpow_one, sgnR_mul_abs]
    simp only [hr]
    unfold parity
    have e : ∀ v, c.θ v * ((1 + c.z v * chi s) / 2 ^ n) =
        (c.θ v + c.θ v * c.z v * chi s) / 2 ^ n := fun v => by ring
    simp only [e, ← Finset.sum_div, sum_add_distrib, ← Finset.sum_mul, c.θ_sum, c.mean]

/-- **Achievability**: the realising source costs exactly `Σ θ g_n(z) − f(λ)`. -/
theorem info_realize (hn : 0 < n) {lam : ℝ} (c : Cand lam) :
    info (realize hn c) = value n c - fN lam := by
  have hsum : ∑ w, (realize hn c).q w * ent (prodLaw ((realize hn c).a w)) =
      ∑ v, c.θ v * (n * binEnt ((1 + |c.z v| ^ ((1 : ℝ) / n)) / 2)) := by
    change ∑ w : c.V × (Fin n → Bool), c.θ w.1 * wt n (sgnR (c.z w.1)) w.2 *
      ent (prodLaw (fun i => |c.z w.1| ^ ((1 : ℝ) / n) * sgn (w.2 i))) = _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    simp only [ent_point, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_wt hn, one_mul]
  unfold info value
  rw [ent_parity' hn, hsum]
  simp only [binEnt_eq_fN]
  unfold g
  simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, c.θ_sum]
  ring

/-! ## The exact value -/

theorem decomp_nonempty (hn : 0 < n) {lam : ℝ} (h : |lam| ≤ 1) : Nonempty (Decomp n lam) :=
  ⟨realize hn (point lam h)⟩

theorem info_bdd (hn : 0 < n) (lam : ℝ) :
    BddBelow (Set.range fun D : Decomp n lam => info D) :=
  ⟨-fN lam, by
    rintro _ ⟨D, rfl⟩
    have := value_le_info hn D
    linarith [value_nonneg n (candOf hn D)]⟩

theorem value_bdd (n : ℕ) (lam : ℝ) : BddBelow (Set.range fun c : Cand lam => value n c) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact value_nonneg n c⟩

/-- **The common information of the noisy parity family is the convex envelope of `g_n` less
`f(λ)`.** -/
theorem wyner_eq (hn : 0 < n) {lam : ℝ} (h : |lam| ≤ 1) : wyner n lam = env n lam - fN lam := by
  have := decomp_nonempty hn h
  have : Nonempty (Cand lam) := ⟨point lam h⟩
  apply le_antisymm
  · -- achievability
    have : ∀ c : Cand lam, wyner n lam + fN lam ≤ value n c := by
      intro c
      have := ciInf_le (info_bdd hn lam) (realize hn c)
      rw [info_realize] at this
      unfold wyner; linarith
    have := le_ciInf this
    unfold env; linarith
  · -- converse
    unfold wyner
    refine le_ciInf fun D => ?_
    have h1 := ciInf_le (value_bdd n lam) (candOf hn D)
    have h2 := value_le_info hn D
    unfold env; linarith

/-! ## Endpoints and bounds -/

theorem env_le_g (n : ℕ) {lam : ℝ} (h : |lam| ≤ 1) : env n lam ≤ g n lam := by
  have := ciInf_le (value_bdd n lam) (point lam h)
  have hv : value n (point lam h) = g n lam := by
    unfold value point; rw [Fintype.sum_unique]; simp
  unfold env; rw [hv] at this; exact this

/-- **Upper bound by a chord**: mix silence with the source at `±z₀`. -/
theorem env_le_chord (hn : 0 < n) {lam z₀ : ℝ} (hz0 : 0 < z₀) (hz1 : z₀ ≤ 1) (hl : |lam| ≤ z₀) :
    env n lam ≤ |lam| / z₀ * g n z₀ := by
  let c : Cand lam :=
    { V := Bool
      θ := fun b => if b then |lam| / z₀ else 1 - |lam| / z₀
      z := fun b => if b then sgnR lam * z₀ else 0
      θ_nonneg := fun b => by
        have := div_le_one_of_le₀ hl hz0.le
        cases b <;> simp <;> [linarith; positivity]
      θ_sum := by simp
      z_le := fun b => by
        cases b <;> simp
        rcases sgnR_sq lam with h | h <;> rw [h] <;> simp [abs_of_pos hz0, hz1]
      mean := by
        simp
        rw [mul_comm (sgnR lam) z₀, ← mul_assoc, div_mul_cancel₀ _ hz0.ne', mul_comm, sgnR_mul_abs] }
  have := ciInf_le (value_bdd n lam) c
  unfold env
  refine this.trans (le_of_eq ?_)
  simp [value, c, g_zero hn]
  left
  rw [← g_abs, abs_mul]
  rcases sgnR_sq lam with h | h <;> rw [h] <;> simp [abs_of_pos hz0]

/-- **Lower bound by an affine minorant.** -/
theorem env_ge_affine {lam c s : ℝ} (hs : 0 ≤ s) (hmin : ∀ z, 0 ≤ z → z ≤ 1 → c + s * z ≤ g n z)
    (h : |lam| ≤ 1) : c + s * |lam| ≤ env n lam := by
  have : Nonempty (Cand lam) := ⟨point lam h⟩
  refine le_ciInf fun k => ?_
  unfold value
  have h1 : ∀ v, k.θ v * (c + s * |k.z v|) ≤ k.θ v * g n (k.z v) := fun v => by
    rw [← g_abs]
    exact mul_le_mul_of_nonneg_left (hmin _ (abs_nonneg _) (k.z_le v)) (k.θ_nonneg v)
  have h2 : |lam| ≤ ∑ v, k.θ v * |k.z v| := by
    have e : |lam| = |∑ v, k.θ v * k.z v| := by rw [k.mean]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun v _ => ?_))
    rw [abs_mul, abs_of_nonneg (k.θ_nonneg v)]
  calc c + s * |lam| ≤ c + s * ∑ v, k.θ v * |k.z v| := by gcongr
    _ = ∑ v, k.θ v * (c + s * |k.z v|) := by
      simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, k.θ_sum, Finset.mul_sum]; ring_nf
    _ ≤ ∑ v, k.θ v * g n (k.z v) := sum_le_sum fun v _ => h1 v

/-- **`n − 1` bits for the sharp relation.** -/
theorem wyner_one (hn : 0 < n) : wyner n 1 = (n - 1) * Real.log 2 := by
  rw [wyner_eq hn (by simp)]
  have hu : env n 1 ≤ n * Real.log 2 := by rw [← g_one]; exact env_le_g n (by simp)
  have hl : n * Real.log 2 ≤ env n 1 := by
    have := env_ge_affine (n := n) (lam := 1) (c := n * Real.log 2 - n * Real.log 2) (s := 0)
      le_rfl (fun z _ _ => by simpa using g_nonneg n z) (by simp)
    -- the only law on `[−1, 1]` with mean `1` sits at `1`
    have : Nonempty (Cand 1) := ⟨point 1 (by simp)⟩
    refine le_ciInf fun k => ?_
    have hz : ∀ v, k.θ v * (1 - k.z v) = 0 := by
      have hsum : ∑ v, k.θ v * (1 - k.z v) = 0 := by
        simp only [mul_sub, mul_one, sum_sub_distrib, k.θ_sum, k.mean, sub_self]
      exact fun v => (sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (k.θ_nonneg v)
        (by linarith [(abs_le.mp (k.z_le v)).2])).1 hsum v (mem_univ v)
    have : ∀ v, k.θ v * g n (k.z v) = k.θ v * (n * Real.log 2) := by
      intro v
      rcases mul_eq_zero.mp (hz v) with h | h
      · rw [h]; ring
      · rw [show k.z v = 1 by linarith, g_one]
    unfold value
    simp only [this, ← Finset.sum_mul, k.θ_sum, one_mul, le_refl]
  rw [le_antisymm hu hl, fN_one]; ring

/-- **The linear regime**: if `κ z ≤ g_n(z)` on `[0, 1]` with equality at `z₀ > 0`, then
`C_n(λ) = κ|λ| − f(λ)` for `|λ| ≤ z₀`. -/
theorem wyner_line (hn : 0 < n) {κ z₀ lam : ℝ} (hκ : 0 ≤ κ) (hmin : ∀ z, 0 ≤ z → z ≤ 1 → κ * z ≤ g n z)
    (hz0 : 0 < z₀) (hz1 : z₀ ≤ 1) (htouch : g n z₀ = κ * z₀) (hl : |lam| ≤ z₀) :
    wyner n lam = κ * |lam| - fN lam := by
  have h1 : |lam| ≤ 1 := hl.trans hz1
  rw [wyner_eq hn h1]
  have hu := env_le_chord hn hz0 hz1 hl
  rw [htouch] at hu
  have hl' := env_ge_affine (n := n) (c := 0) (s := κ) hκ (fun z h0 h1 => by simpa using hmin z h0 h1) h1
  have : |lam| / z₀ * (κ * z₀) = κ * |lam| := by field_simp
  rw [this] at hu
  simp only [zero_add] at hl'
  linarith

/-- **The curved regime**: if an affine minorant with nonnegative slope touches `g_n` at `|λ|`,
then `C_n(λ) = g_n(λ) − f(λ)`. -/
theorem wyner_support (hn : 0 < n) {c s lam : ℝ} (hs : 0 ≤ s)
    (hmin : ∀ z, 0 ≤ z → z ≤ 1 → c + s * z ≤ g n z) (h : |lam| ≤ 1) (htouch : c + s * |lam| = g n lam) :
    wyner n lam = g n lam - fN lam := by
  rw [wyner_eq hn h]
  have := env_ge_affine hs hmin h
  have := env_le_g n h
  linarith

end

end ObeliskV6.Analysis.Games.ParityWyner
