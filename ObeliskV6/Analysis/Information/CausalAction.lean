import Mathlib

/-!
# The causal action is a collision-entropy deficit, and at spin dimension one it reads the
# commutator of two dualities

Mathlib. A reading: it takes the spectral-variance functional proportional to Finster's causal
Lagrangian on eigenvalue moduli, `L = Σ |λᵢ|² − (Σ |λᵢ|)² / N` over `N = 2n` eigenvalues of a
product `xy` (spin dimension `n`), with spectral weight `W = Σ |λᵢ|` (F. Finster, *The Continuum
Limit of Causal Fermion Systems*, Fundam. Theor. Phys. 186, Springer 2016, §1.1; Finster's own
normalisation carries a conventional prefactor `1/(4n)` = `1/(2N)` relative to `L` here). Here the
moduli are a vector `a : ι → ℝ`, `a ≥ 0`, with `N = card ι`. (In the two-duality section below,
`A, B` are general real `2×2` traceless involutions `A² = B² = I`, which need not be symmetric.)

**The action is a collision deficit, at every `N`.**
* `action_div`: for `a ≥ 0` with `W > 0`, letting `p = a / W` be the normalised spectral weights,
  `L / W² = Σ pᵢ² − 1/N`, and `Σ pᵢ² = 2^{−H₂(p)}` (`collision_eq`), so
  `L / W² = 2^{−H₂(p)} − 1/N`. (When all moduli vanish, `W = 0` and there is no normalised spectral
  probability law.)
* `two_mul_action`: `2N·L = Σᵢ Σⱼ (aᵢ − aⱼ)²`; hence for nonempty `ι`, `action_nonneg` and
  `action_eq_zero_iff`: `L = 0` exactly when all moduli are equal, i.e. `H₂(p) = log₂ N` when
  `W > 0`. At `N = 2` (`n = 1`): one bit.

**Two moduli.** `action_two`: `L = (a − b)²/2`; `action_two_div`: `L/W² = C − ½` with
`C = p₊² + p₋²`. So at spin dimension one, `L > 0` exactly when the collision entropy of the
spectral law is below one bit (`action_two_pos_iff`), exactly the hypothesis of the one-bit theorem
(`Bridges.Information.OneBit.one_bit`), and `L = 0` exactly at one bit, its sharp case. On a law of
two weights `C > ½` says the weights differ, i.e. one of them is a majority, so the two bits are
the same threshold read on different laws: here the spectral weights of `xy`, there the responses.

**Two dualities.** Let `A, B` be real `2×2` traceless involutions (`A² = B² = I`; the two
dualities are such, `Forms.HarmonicQuadruple`), `g = tr(AB)/2`.
* `comm_entries`, `comm_sq`: `[A, B] = [[p, q], [r, −p]]` squares to `(p² + qr) I`, and
  `p² + qr = 4(g² − 1)`; `half_trace` computes `g`; `det_AB`: `det AB = 1`.
* `hyperbolic_action`: for `|g| > 1` the eigenvalues `g ± √(g² − 1)` of `AB` are real with product
  `1`, and the action on their moduli is `2(g² − 1)`: half the commutator's square.
* `elliptic_action`: for `|g| ≤ 1` the eigenvalues `g ± i√(1 − g²)` have modulus `1`, and the
  action is `0`.
So `L(A, B) = ½ max(q, 0)` with `[A, B]² = q I`: the causal action is positive exactly when the
commutator of the two dualities squares to a positive multiple of `I` (two real distinct eigenlines
of `AB`), and zero when `q ≤ 0` (which includes commuting pairs `[A, B] = 0`, non-commuting pairs
sharing a single port `Forms.SharedPort`, and elliptic pairs `q < 0`).
* `odds_hyperbolic`: the spectral law of `AB` has odds `|λ₊|/|λ₋| = λ₊²`, the multiplier of the
  composite on the line; with `λ₊ = e^{d}` (`cosh d = |g|`), `L/W² = ½ tanh² d`.
-/

namespace ObeliskV6.Analysis.Information.CausalAction

open Real Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Spectral weight `W = Σ aᵢ`. -/
def W (a : ι → ℝ) : ℝ := ∑ i, a i

/-- The causal Lagrangian on moduli: `Σ aᵢ² − (Σ aᵢ)² / N`, `N = card ι`. -/
def action (a : ι → ℝ) : ℝ := ∑ i, a i ^ 2 - W a ^ 2 / Fintype.card ι

/-- The collision probability `Σ pᵢ²`. -/
def collision (p : ι → ℝ) : ℝ := ∑ i, p i ^ 2

/-- `2^{−H₂}` is the collision probability, with `H₂ = −log₂ C`. -/
theorem collision_eq {p : ι → ℝ} (h : 0 < collision p) :
    (2 : ℝ) ^ (-(-logb 2 (collision p))) = collision p := by
  rw [neg_neg, rpow_logb (by norm_num) (by norm_num) h]

/-- **`L / W² = Σ pᵢ² − 1/N`.** -/
theorem action_div {a : ι → ℝ} (hW : W a ≠ 0) :
    action a / W a ^ 2 = collision (fun i => a i / W a) - 1 / Fintype.card ι := by
  unfold action collision
  have h2 : W a ^ 2 ≠ 0 := pow_ne_zero 2 hW
  rw [sub_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow]
  · field_simp

/-- **`2N·L = Σᵢ Σⱼ (aᵢ − aⱼ)²`.** -/
theorem two_mul_action (a : ι → ℝ) :
    2 * Fintype.card ι * action a = ∑ i, ∑ j, (a i - a j) ^ 2 := by
  unfold action W
  by_cases hN : (Fintype.card ι : ℝ) = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hN)
    simp
  have e : ∑ i, ∑ j, (a i - a j) ^ 2 =
      2 * Fintype.card ι * ∑ i, a i ^ 2 - 2 * ((∑ i, a i) * (∑ j, a j)) := by
    have t : ∀ i j, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := fun _ _ => by ring
    simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [e]
  field_simp

theorem action_nonneg [Nonempty ι] (a : ι → ℝ) : 0 ≤ action a := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := two_mul_action a
  have hs : 0 ≤ ∑ i, ∑ j, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- **`L = 0` exactly when all moduli are equal.** -/
theorem action_eq_zero_iff [Nonempty ι] (a : ι → ℝ) : action a = 0 ↔ ∀ i j, a i = a j := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := two_mul_action a
  constructor
  · intro h0 i j
    rw [h0, mul_zero] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h.symm i (Finset.mem_univ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz j (Finset.mem_univ _)
    nlinarith [sq_nonneg (a i - a j)]
  · intro he
    have : ∑ i, ∑ j, (a i - a j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [he i j]; ring
    rw [this] at h
    have : (2 * Fintype.card ι : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left this

/-! ## Spin dimension one -/

/-- **Two moduli: `L = (a − b)²/2`.** -/
theorem action_two (a b : ℝ) : action ![a, b] = (a - b) ^ 2 / 2 := by
  simp [action, W, Fin.sum_univ_two]; ring

/-- **`L/W² = C − ½`.** -/
theorem action_two_div {a b : ℝ} (hW : a + b ≠ 0) :
    action ![a, b] / (a + b) ^ 2 = ((a / (a + b)) ^ 2 + (b / (a + b)) ^ 2) - 1 / 2 := by
  rw [action_two]; field_simp; ring

/-- **At spin dimension one the action is positive exactly below one bit.** -/
theorem action_two_pos_iff {a b : ℝ} (hW : 0 < a + b) :
    0 < action ![a, b] ↔ 1 / 2 < (a / (a + b)) ^ 2 + (b / (a + b)) ^ 2 := by
  have h := action_two_div hW.ne'
  have hW2 : 0 < (a + b) ^ 2 := by positivity
  constructor
  · intro hp
    have : 0 < action ![a, b] / (a + b) ^ 2 := div_pos hp hW2
    linarith
  · intro hc
    have : 0 < action ![a, b] / (a + b) ^ 2 := by linarith
    exact (div_pos_iff_of_pos_right hW2).mp this

/-! ## Two dualities -/

/-- The commutator of `A = [[a, b], [c, −a]]` and `B = [[a', b'], [c', −a']]` is traceless:
`[[p, q], [r, −p]]` with `p = bc' − cb'`, `q = 2(ab' − ba')`, `r = 2(ca' − ac')`. -/
theorem comm_entries (a b c a' b' c' : ℝ) :
    !![a, b; c, -a] * !![a', b'; c', -a'] - !![a', b'; c', -a'] * !![a, b; c, -a] =
      !![b * c' - c * b', 2 * (a * b' - b * a'); 2 * (c * a' - a * c'), -(b * c' - c * b')] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `tr(AB)/2`. -/
theorem half_trace (a b c a' b' c' : ℝ) :
    (!![a, b; c, -a] * !![a', b'; c', -a'] : Matrix (Fin 2) (Fin 2) ℝ).trace / 2 =
      a * a' + (b * c' + c * b') / 2 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `det(AB) = 1`, so the characteristic polynomial of `AB` is `λ² − 2gλ + 1`. -/
theorem det_AB {a b c a' b' c' : ℝ} (hA : a ^ 2 + b * c = 1) (hB : a' ^ 2 + b' * c' = 1) :
    (!![a, b; c, -a] * !![a', b'; c', -a'] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  linear_combination (a' ^ 2 + b' * c') * hA + hB

/-- **`[A, B]² = 4(g² − 1) I`** for traceless involutions (`a² + bc = 1`, `a'² + b'c' = 1`):
a traceless `[[p, q], [r, −p]]` squares to `(p² + qr) I`, and here `p² + qr = 4(g² − 1)`. -/
theorem comm_sq {a b c a' b' c' : ℝ} (hA : a ^ 2 + b * c = 1) (hB : a' ^ 2 + b' * c' = 1) :
    (b * c' - c * b') ^ 2 + 2 * (a * b' - b * a') * (2 * (c * a' - a * c')) =
      4 * ((a * a' + (b * c' + c * b') / 2) ^ 2 - 1) := by
  linear_combination (-(4 * a' ^ 2) - 4 * b' * c') * hA - 4 * hB

/-- **Hyperbolic pair:** for `|g| > 1` the roots `g ± √(g² − 1)` of `λ² − 2gλ + 1` (the eigenvalues
of `AB`, `det AB = 1`) have product `1`, and the action on their moduli is `2(g² − 1)`, half of
`[A, B]²`. -/
theorem hyperbolic_action {g : ℝ} (hg : 1 < g ^ 2) :
    let s := sqrt (g ^ 2 - 1)
    (g + s) * (g - s) = 1 ∧ (g + s) ^ 2 - 2 * g * (g + s) + 1 = 0 ∧
      (g - s) ^ 2 - 2 * g * (g - s) + 1 = 0 ∧
      action ![|g + s|, |g - s|] = 2 * (g ^ 2 - 1) := by
  intro s
  have hs : s ^ 2 = g ^ 2 - 1 := sq_sqrt (by linarith)
  have hp : (g + s) * (g - s) = 1 := by nlinarith
  refine ⟨hp, by nlinarith, by nlinarith, ?_⟩
  rw [action_two]
  have hpos : 0 < (g + s) * (g - s) := by rw [hp]; norm_num
  have e : (|g + s| - |g - s|) ^ 2 = (g + s + -(g - s)) ^ 2 ∨
      (|g + s| - |g - s|) ^ 2 = (g + s - (g - s)) ^ 2 := by
    rcases (mul_pos_iff.mp hpos) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; rw [abs_of_pos h1, abs_of_pos h2]
    · right; rw [abs_of_neg h1, abs_of_neg h2]; ring
  rcases e with e | e <;> rw [e] <;> nlinarith

/-- **Elliptic pair:** for `|g| ≤ 1` the roots `g ± i√(1 − g²)` have modulus `1`, and the action is
`0`. -/
theorem elliptic_action {g : ℝ} (hg : g ^ 2 ≤ 1) :
    let z : ℂ := ⟨g, sqrt (1 - g ^ 2)⟩
    z ^ 2 - 2 * g * z + 1 = 0 ∧ ‖z‖ = 1 ∧ ‖(starRingEnd ℂ) z‖ = 1 ∧
      action ![‖z‖, ‖(starRingEnd ℂ) z‖] = 0 := by
  intro z
  have hs : sqrt (1 - g ^ 2) ^ 2 = 1 - g ^ 2 := sq_sqrt (by linarith)
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z]
    rw [show g * g + sqrt (1 - g ^ 2) * sqrt (1 - g ^ 2) = 1 by nlinarith, sqrt_one]
  have hc : ‖(starRingEnd ℂ) z‖ = 1 := by rw [Complex.norm_conj, hn]
  refine ⟨?_, hn, hc, ?_⟩
  · have hs' : sqrt (1 - g * g) * sqrt (1 - g * g) = 1 - g * g :=
      mul_self_sqrt (by nlinarith)
    apply Complex.ext <;> simp [z, sq] <;> nlinarith
  · rw [hn, hc, action_two]; norm_num

/-- **Odds of the spectral law:** with `λ₊ = e^d`, `λ₋ = e^{−d}`, the weights are
`(e^d, e^{−d})/(2 cosh d)`, their odds are `e^{2d}` (the multiplier of `AB`), and
`L/W² = ½ tanh² d`. -/
theorem odds_hyperbolic (d : ℝ) :
    exp d / exp (-d) = exp (2 * d) ∧
      action ![exp d, exp (-d)] / (exp d + exp (-d)) ^ 2 = tanh d ^ 2 / 2 := by
  refine ⟨by rw [← exp_sub]; ring_nf, ?_⟩
  rw [action_two, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have : 0 < exp d + exp (-d) := by positivity
  field_simp

end

end ObeliskV6.Analysis.Information.CausalAction
