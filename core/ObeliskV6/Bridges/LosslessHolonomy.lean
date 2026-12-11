import ObeliskV6.Bridges.SelfDualHolonomy

/-!
# Join: a lossless scatterer is a holonomy that keeps an exterior form

Lean core only, over the Gaussian rationals `ℚ(i)`, on `Bridges.SelfDualHolonomy` (the self-dual
`SL(2, ℂ)` holonomy of complex ports acting on the Hermitian forms by `Q ↦ g Q g†`).
**Reading** (a scattering model, which the invariants do not give): a one-dimensional scatterer with
transfer matrix `W = ⟨a, b, c, d⟩`, `det W = 1`, acting on the pair (right-moving, left-moving) of
wave amplitudes: a unit wave in from the left, reflected `r`, transmitted `t`, with
`(1, r) = W (t, 0)`, i.e. `1 = a t`, `r = c t`. This is the complex counterpart of
`Analysis.TunnellingHolonomy` (the real slice).

**Lossless is keeping an exterior form.** The current is the Hermitian form `Z = diag(1, −1)`, an
**exterior** form: `det Z = −1` (`Zc_exterior`). The scatterer is lossless when `W` keeps it,
`W† Z W = Z` (`Keeps`). With `det W = 1` this holds exactly when `d = ā`, `b = c̄` and
`|a|² − |c|² = 1` (`lossless_iff`): `W ∈ SU(1,1)`. Then
* `transmission`: `|t|² |a|² = 1` and `|r|² + |t|² = 1`;
* `inv_trans_cosh`: `4|a|² = 2 + tr(W ω₀ W†)` with `ω₀ = I`, i.e. `1/T = (1 + cosh d)/2` with
  `cosh d = tr(W W†)/2 = ⟨I, W I W†⟩/det I` the Lorentz pairing of the centre with its image: `d` is
  the distance the holonomy moves the centre of the forms;
* `resonance_iff`: `T = 1` (`c = 0`) exactly when `W I W† = I`: the holonomy fixes the centre.

**A holonomy that keeps any invertible form has real trace** (`trace_real`). From `W† K W = K`
and `det W = 1`, `W† K = K adj W`, and then `conj(tr W) · det K = tr W · det K`. So a holonomy
whose trace is not real keeps no invertible form at all, Hermitian or not: it has no lossless
reading (only one with gain or loss).

**The square of complex ports** (`square_lossless_real`). By `PortTransport.square_trace` its
holonomy has trace `−(x + 1/x)`, `x = [a,b][c,d]/([a,d][b,c])`. If it keeps an invertible form then
`x + 1/x` is real, which holds exactly when `x` is real or `|x|² = 1` (`real_add_inv_iff`). Real `x`
is the tunnelling square of `TunnellingHolonomy` (rate `2|log x|`); `|x| = 1` gives
`x + 1/x = 2 Re x`, `|Re x| ≤ 1`: an elliptic or parabolic square, which transmits; any other cross-
ratio is loxodromic and keeps no form.

**What is known and what is added.** Lossless transfer matrices form `SU(1,1)`, keeping the current
`diag(1, −1)`, and act on the unit disc: Monzón, Sánchez-Soto et al., Opt. Commun. (1999);
Sánchez-Soto, Monzón, Barriuso, Cariñena, Phys. Rep. (2012). That an element of `SL(2, ℂ)` keeping a
form has real trace is standard. Added here, the reading: lossless as keeping an exterior form of the
Hermitian forms, resonance as fixing the centre of the forms, and the sorting of the complex square
by its cross-ratio into tunnelling (`x` real), transmitting (`|x| = 1`) and not lossless.
-/
namespace ObeliskV6.Bridges.LosslessHolonomy

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Bridges.LorentzCone
open ObeliskV6.Bridges.PortTransport
open ObeliskV6.Bridges.SelfDualHolonomy
open Obelisk.ExteriorField

/-- `W` keeps the form `K`: `W† K W = K`. -/
def Keeps (W K : MC) : Prop := (dagger W).mul (K.mul W) = K

/-- The trace. -/
def trM (M : MC) : GQ := M.a + M.d

/-- The adjugate. -/
def adjM (M : MC) : MC := ⟨M.d, -M.b, -M.c, M.a⟩

theorem conj_sub (a b : GQ) : conj (a - b) = conj a - conj b := by ext <;> simp <;> grind

theorem conj_one : conj (1 : GQ) = 1 := by ext <;> simp

theorem conj_zero : conj (0 : GQ) = 0 := by ext <;> simp

/-- **The current is an exterior form:** `det Z = −1`. -/
theorem Zc_exterior : detM Zc = -1 := by simp only [detM, Zc]; grind

/-- **Lossless is `SU(1,1)`.** -/
theorem lossless_iff (W : MC) (hdet : detM W = 1) :
    Keeps W Zc ↔ (W.d = conj W.a ∧ W.b = conj W.c ∧ conj W.a * W.a - conj W.c * W.c = 1) := by
  obtain ⟨a, b, c, d⟩ := W
  simp only [detM] at hdet
  simp only [Keeps, dagger, Zc, M2.mul, M2.mk.injEq]
  constructor
  · rintro ⟨h11, h12, -, -⟩
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · rintro ⟨hd, hb, h11⟩
    subst hd hb
    simp only [conj_conj']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The transmission of a lossless transfer:** `|t|²|a|² = 1`, `|r|² + |t|² = 1`. -/
theorem transmission {a c t r : GQ} (h11 : conj a * a - conj c * c = 1) (ht : 1 = a * t)
    (hr : r = c * t) :
    (conj t * t) * (conj a * a) = 1 ∧ conj r * r + conj t * t = 1 := by
  have hc : 1 = conj a * conj t := by rw [← GQ.conj_mul, ← ht, conj_one]
  have h1 : (conj t * t) * (conj a * a) = 1 := by grind
  refine ⟨h1, ?_⟩
  rw [hr, GQ.conj_mul]
  grind

/-- **`1/T = (1 + cosh d)/2`:** `4|a|² = 2 + tr(W I W†)` for `W ∈ SU(1,1)`. -/
theorem inv_trans_cosh (a c : GQ) (h11 : conj a * a - conj c * c = 1) :
    4 * (conj a * a) =
      2 + trM (lorentz ⟨a, conj c, c, conj a⟩ ObeliskV6.Bridges.ConeField.idM) := by
  simp only [trM, lorentz, dagger, M2.mul, ObeliskV6.Bridges.ConeField.idM, conj_conj']
  grind

/-- **Resonance is fixing the centre:** for `W ∈ SU(1,1)`, `c = 0` exactly when `W I W† = I`. -/
theorem resonance_iff (a c : GQ) (h11 : conj a * a - conj c * c = 1) :
    c = 0 ↔ lorentz ⟨a, conj c, c, conj a⟩ ObeliskV6.Bridges.ConeField.idM =
      ObeliskV6.Bridges.ConeField.idM := by
  simp only [lorentz, dagger, M2.mul, ObeliskV6.Bridges.ConeField.idM, conj_conj', M2.mk.injEq]
  constructor
  · rintro rfl
    simp only [conj_zero] at h11 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · rintro ⟨h1, -, -, -⟩
    have : c * conj c = 0 := by grind
    exact zero_of_mul_conj c this

/-! ## Keeping a form forces a real trace -/

theorem mul_adj (W : MC) (hdet : detM W = 1) : W.mul (adjM W) = ObeliskV6.Bridges.ConeField.idM := by
  obtain ⟨a, b, c, d⟩ := W
  simp only [detM] at hdet
  simp only [adjM, M2.mul, ObeliskV6.Bridges.ConeField.idM, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_id (A : MC) : A.mul ObeliskV6.Bridges.ConeField.idM = A := by
  obtain ⟨a, b, c, d⟩ := A
  simp only [M2.mul, ObeliskV6.Bridges.ConeField.idM, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **A holonomy keeping an invertible form has real trace:**
`conj(tr W) · det K = tr W · det K`. -/
theorem trace_real (W K : MC) (hdet : detM W = 1) (hkeep : (dagger W).mul (K.mul W) = K) :
    conj (trM W) * detM K = trM W * detM K := by
  have h1 : (dagger W).mul K = K.mul (adjM W) := by
    calc (dagger W).mul K = ((dagger W).mul K).mul (W.mul (adjM W)) := by
          rw [mul_adj W hdet, mul_id]
      _ = ((dagger W).mul (K.mul W)).mul (adjM W) := by
          simp only [mul_assoc']
      _ = K.mul (adjM W) := by rw [hkeep]
  obtain ⟨a, b, c, d⟩ := W
  obtain ⟨k1, k2, k3, k4⟩ := K
  simp only [dagger, adjM, M2.mul, M2.mk.injEq] at h1
  obtain ⟨e1, e2, e3, e4⟩ := h1
  simp only [trM, detM, GQ.conj_add]
  have := congrArg (· * k4) e1
  have := congrArg (· * k3) e2
  have := congrArg (· * k2) e3
  have := congrArg (· * k1) e4
  grind

/-- **`x + 1/x` is real exactly when `x` is real or `|x|² = 1`.** -/
theorem real_add_inv_iff (x : GQ) (hx : x ≠ 0) :
    conj (x + x⁻¹) = x + x⁻¹ ↔ x.im = 0 ∨ GQ.normSq x = 1 := by
  have hn : GQ.normSq x ≠ 0 := GQ.normSq_ne x hx
  have hinv : x⁻¹ = ⟨x.re / GQ.normSq x, -x.im / GQ.normSq x⟩ := rfl
  rw [hinv]
  constructor
  · intro h
    have him := congrArg GQ.im h
    simp only [GQ.conj_im, GQ.add_im] at him
    by_cases h0 : x.im = 0
    · exact Or.inl h0
    · right
      have e : x.im * (GQ.normSq x - 1) = 0 := by
        have : x.im - x.im / GQ.normSq x = 0 := by grind
        have h2 : x.im / GQ.normSq x * GQ.normSq x = x.im := Rat.div_mul_cancel hn
        grind
      rcases Rat.mul_eq_zero.mp e with h | h
      · exact absurd h h0
      · grind
  · rintro (h | h)
    · ext <;> simp [h] <;> grind
    · ext
      · simp
      · simp [h] <;> grind

/-- **A unimodular `x` gives `x + 1/x = 2 Re x`, `|Re x| ≤ 1`:** an elliptic or parabolic
square. -/
theorem square_unit (x : GQ) (h : GQ.normSq x = 1) :
    x + x⁻¹ = ⟨2 * x.re, 0⟩ ∧ x.re * x.re ≤ 1 := by
  have hinv : x⁻¹ = ⟨x.re / GQ.normSq x, -x.im / GQ.normSq x⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [hinv, h]; ext <;> simp <;> grind
  · simp only [GQ.normSq] at h
    have := ObeliskV6.Forms.Hermitian.sqnn x.im
    grind

/-- The trace of the holonomy's matrix is `PortTransport`'s `trace2`. -/
theorem trM_mat (f : P → P) : trM (mat f) = trace2 f := by
  simp only [trM, mat, trace2, bracket, e1, e2]; grind

/-- **A square of complex ports that keeps an invertible form has `x + 1/x` real**, so `x` is
real (it tunnels) or `|x|² = 1` (it transmits). -/
theorem square_lossless_real (a b c d : P) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hcd : bracket c d ≠ 0) (hda : bracket d a ≠ 0) (K : MC) (hK : detM K ≠ 0)
    (hdet : detM (mat (squareHol a b c d)) = 1)
    (hkeep : (dagger (mat (squareHol a b c d))).mul (K.mul (mat (squareHol a b c d))) = K) :
    let x := bracket a b * bracket c d / (bracket a d * bracket b c)
    x.im = 0 ∨ GQ.normSq x = 1 := by
  intro x
  have had : bracket a d ≠ 0 := fun h => hda (by simp only [bracket] at h ⊢; grind)
  have hP : bracket a b * bracket c d ≠ 0 := fun h => by
    rcases GQ.mul_eq_zero h with h | h
    · exact hab h
    · exact hcd h
  have hQ : bracket a d * bracket b c ≠ 0 := fun h => by
    rcases GQ.mul_eq_zero h with h | h
    · exact had h
    · exact hbc h
  have hx : x ≠ 0 := by
    intro h0
    have : bracket a b * bracket c d = x * (bracket a d * bracket b c) := by
      have := Lean.Grind.Field.mul_inv_cancel hQ
      simp only [x]; grind
    rw [h0] at this; apply hP; grind
  have htr := square_trace a b c d hab hbc hcd hda
  have hreal := trace_real _ K hdet hkeep
  rw [trM_mat] at hreal
  have hK' := Lean.Grind.Field.mul_inv_cancel hK
  have hreal' : conj (trace2 (squareHol a b c d)) = trace2 (squareHol a b c d) := by
    have := congrArg (· * (detM K)⁻¹) hreal
    grind
  have hsq : trace2 (squareHol a b c d) = -(x + x⁻¹) := by
    have h1 := Lean.Grind.Field.mul_inv_cancel hP
    have h2 := Lean.Grind.Field.mul_inv_cancel hQ
    have hxi : x⁻¹ = bracket a d * bracket b c / (bracket a b * bracket c d) := by
      simp only [x]; grind
    rw [hxi]; simp only [x]
    grind
  apply (real_add_inv_iff x hx).mp
  have : conj (-(x + x⁻¹)) = -(x + x⁻¹) := by rw [← hsq]; exact hreal'
  have hneg : ∀ z : GQ, conj (-z) = -conj z := fun z => by ext <;> simp
  rw [hneg] at this
  grind

end ObeliskV6.Bridges.LosslessHolonomy
