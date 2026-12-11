import Mathlib
import ObeliskV6.Analysis.Information.MemoryContact
import ObeliskV6.Analysis.Information.MemoryPolygon

/-!
# Contact rigidity at the bisector placement

Mathlib, over `ℂ`. A reading, on the plane geometry of `Analysis.Information.MemoryPolygon`, the
companion of `Analysis.Information.MemoryContact` (the index placement). The two damped
reflections are `A v = a·v̄` and `B v = a·ω·v̄`, `ω = η²` with `η` a unit complex number; the
reflection `R v = η·v̄` about the bisector of their axes swaps them (`R A R = B`). The memory
invariant is `𝓘 = 2a²(1 + Re ω)`.

A polygon with vertices `v i` (`i : ZMod k`), turning counter-clockwise, has edge `i` through
`v i` and `v (i + 1)`, written by its polar point `p i` (the edge line is `{y : Re(p̄ᵢ y) = 1}`).
The pair is in **bisector-placement contact** (`BisectorContact`) when for every edge `i`, `A`
sends vertex `c − i` onto edge `i` and `B` sends vertex `c + 1 − i` onto edge `i`: the contact
pattern with shift `1` of every extremal polygon found numerically on the bisector side
(OPEN.md, the memory ladder). Vertex `ℓ`'s two images then land on the two edges meeting at
vertex `c + 1 − ℓ`.

Proved:
* `bisector_regular`: if the polygon is in bisector contact and is carried to itself by the
  bisector reflection, `v (c + 1 − j) = η·v̄ⱼ` (`Mirror`), then it is an orbit of one rotation
  `ρ`, `ρ ^ k = 1`, `|ρ| = 1`, and **`a²(1 + Re(ρω̄)) = 1 + Re ρ`**. With `ρ = e^{iφ}`,
  `ω = e^{2iψ}` this is `a²cos²(φ/2 − ψ) = cos²(φ/2)` (`threshold_cos`): at winding one,
  `φ = 2π/k`, `ψ = π/m`, it is `a = cos(π/k)/cos(π/k − π/m)`, the bisector threshold of
  `MemoryPolygon.polygon_invariant_bisector`.
* `mirror_step`, `mirror_of_one`: in bisector contact **the mirror propagates**: if one vertex pair
  `j₀ ↔ c + 1 − j₀` is mirrored, `v (c + 1 − j₀) = η·v̄_{j₀}`, every pair is (edge `i` and the
  mirror of edge `c − i` share the points `vᵢ`, `aη·vᵢ`, so they are one line, and that line pins
  `vᵢ₊₁ = η·v̄_{c−i}`). So `bisector_regular_of_one`: one mirrored pair is enough for rigidity;
  when the pairing fixes a vertex (`2j₀ = c + 1`, always for odd `k`) the condition is that this
  vertex lies on the bisector.
* `bisector_index`: then `𝓘·(1 + Re(ρω̄)) = 2(1 + Re ρ)(1 + Re ω)`, the memory invariant of
  `MemoryPolygon.index_bisector`.

The steps: by the mirror, `B`'s contact on edge `i` is `Re(aη · p̄ᵢvᵢ) = 1` and `A`'s is
`Re(aη̄ · p̄ᵢvᵢ₊₁) = 1`; with incidence (`Re(p̄ᵢvᵢ) = Re(p̄ᵢvᵢ₊₁) = 1`) each of the two numbers
`p̄ᵢvᵢ`, `p̄ᵢvᵢ₊₁` is pinned (`pin`), so their ratio `vᵢ₊₁/vᵢ` is one `ρ`. The pinned numbers
then fix `a` (`threshold_alg`).
-/

namespace ObeliskV6.Analysis.Information.MemoryBisector

open Complex ComplexConjugate

/-- **A number is pinned by two real parts.** `Re w = 1`, `Re(β w) = 1`, `Im β ≠ 0` fix `w`. -/
theorem pin (β w w' : ℂ) (hβ : β.im ≠ 0) (h1 : w.re = 1) (h2 : (β * w).re = 1)
    (h1' : w'.re = 1) (h2' : (β * w').re = 1) : w = w' := by
  simp only [mul_re] at h2 h2'
  apply Complex.ext (h1.trans h1'.symm)
  rw [h1] at h2; rw [h1'] at h2'
  exact mul_left_cancel₀ hβ (by linarith)

/-- **The threshold, algebraically.** If `Re N = 1`, `Re(ρN) = 1`, `Re(aηN) = 1` with `|ρ| = |η| = 1`
and `Im ρ ≠ 0`, then `a²(1 + Re(ρ·conj(η²))) = 1 + Re ρ`. -/
theorem threshold_alg (a : ℝ) (ρ η N : ℂ) (hρ : normSq ρ = 1) (hη : normSq η = 1)
    (hρi : ρ.im ≠ 0) (h1 : N.re = 1) (h2 : (ρ * N).re = 1) (h3 : ((a : ℂ) * η * N).re = 1) :
    a ^ 2 * (1 + (ρ * conj (η ^ 2)).re) = 1 + ρ.re := by
  rw [normSq_apply] at hρ hη
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, pow_two] at h2 h3 ⊢
  rw [h1] at h2 h3
  set x := ρ.re; set y := ρ.im; set u := η.re; set w := η.im; set s := N.im
  have hs : s * y = x - 1 := by linarith
  -- `a · D = y`, `D = u y − w (x − 1)`
  have hD : a * (u * y - w * (x - 1)) = y := by
    have : a * (u - w * s) = 1 := by linarith
    rw [← hs]; linear_combination y * this
  have hDne : u * y - w * (x - 1) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hD; exact hρi hD.symm
  have key : (1 + x) * (u * y - w * (x - 1)) ^ 2 -
      y ^ 2 * (1 + x * (u * u - w * w) + 2 * u * w * y) =
      y ^ 2 * (u * u + w * w - 1) + w * (-2 * u * y + w * x - w) * (x * x + y * y - 1) := by
    ring
  have h4 : x * x + y * y - 1 = 0 := by linarith
  have h5 : u * u + w * w - 1 = 0 := by linarith
  rw [h4, h5, mul_zero, mul_zero, add_zero] at key
  have main : a ^ 2 * (1 + x * (u * u - w * w) + 2 * u * w * y) = 1 + x := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hDne)
    have hsq : (a * (u * y - w * (x - 1))) ^ 2 = y ^ 2 := by rw [hD]
    linear_combination (1 + x * (u * u - w * w) + 2 * u * w * y) * hsq - key
  linear_combination main

variable {k : ℕ}

/-- Bisector-placement contact of the two damped reflections with the polygon `v`, polar `p`:
`A` sends vertex `c − i`, and `B` vertex `c + 1 − i`, onto edge `i`. -/
structure BisectorContact (v p : ZMod k → ℂ) (c : ZMod k) (a : ℝ) (ω : ℂ) : Prop where
  inc0 : ∀ i, (conj (p i) * v i).re = 1
  inc1 : ∀ i, (conj (p i) * v (i + 1)).re = 1
  contA : ∀ i, (conj (p i) * (a * conj (v (c - i)))).re = 1
  contB : ∀ i, (conj (p i) * (a * ω * conj (v (c + 1 - i)))).re = 1

/-- The polygon is carried to itself by the bisector reflection `v ↦ η·v̄`, relabelled by the
involution `j ↦ c + 1 − j`. -/
def Mirror (v : ZMod k → ℂ) (c : ZMod k) (η : ℂ) : Prop := ∀ j, v (c + 1 - j) = η * conj (v j)

section
variable {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}

/-- Under the mirror, `B`'s contact on edge `i` reads `Re(aη · p̄ᵢvᵢ) = 1`. -/
theorem contB_mirror (h : BisectorContact v p c a (η ^ 2)) (hm : Mirror v c η)
    (hη : normSq η = 1) (i : ZMod k) : ((a : ℂ) * η * (conj (p i) * v i)).re = 1 := by
  have := h.contB i
  rw [hm i, map_mul, conj_conj] at this
  have hηη : η * conj η = 1 := by rw [mul_conj, hη, ofReal_one]
  have e : conj (p i) * ((a : ℂ) * η ^ 2 * (conj η * v i)) =
      (a : ℂ) * η * (conj (p i) * v i) * (η * conj η) := by ring
  rw [e, hηη, mul_one] at this
  exact this

/-- Under the mirror, `A`'s contact on edge `i` reads `Re(aη̄ · p̄ᵢvᵢ₊₁) = 1`. -/
theorem contA_mirror (h : BisectorContact v p c a (η ^ 2)) (hm : Mirror v c η)
    (i : ZMod k) : ((a : ℂ) * conj η * (conj (p i) * v (i + 1))).re = 1 := by
  have := h.contA i
  have e : c - i = c + 1 - (i + 1) := by ring
  rw [e, hm (i + 1), map_mul, conj_conj] at this
  rw [← this]; ring_nf

/-- **Contact rigidity at the bisector placement.** A mirror-symmetric polygon in bisector contact
is an orbit of one rotation `ρ`, `ρ ^ k = 1`, `|ρ| = 1`, and `a²(1 + Re(ρω̄)) = 1 + Re ρ`. -/
theorem bisector_regular [NeZero k] (h : BisectorContact v p c a (η ^ 2)) (hm : Mirror v c η)
    (ha : a ≠ 0) (hη : normSq η = 1) (hηi : η.im ≠ 0)
    (ccw : ∀ i, 0 < (conj (v i) * v (i + 1)).im) :
    ∃ ρ : ℂ, (∀ i, v (i + 1) = ρ * v i) ∧ ρ ^ k = 1 ∧ normSq ρ = 1 ∧
      a ^ 2 * (1 + (ρ * conj (η ^ 2)).re) = 1 + ρ.re := by
  have hb1 : ((a : ℂ) * η).im ≠ 0 := by
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; exact mul_ne_zero ha hηi
  have hb2 : ((a : ℂ) * conj η).im ≠ 0 := by
    simp only [mul_im, ofReal_re, ofReal_im, conj_im, zero_mul, add_zero]
    exact mul_ne_zero ha (neg_ne_zero.mpr hηi)
  set N := conj (p 0) * v 0
  set M := conj (p 0) * v (0 + 1)
  have hN : ∀ i, conj (p i) * v i = N := fun i =>
    pin _ _ _ hb1 (h.inc0 i) (contB_mirror h hm hη i) (h.inc0 0) (contB_mirror h hm hη 0)
  have hM : ∀ i, conj (p i) * v (i + 1) = M := fun i =>
    pin _ _ _ hb2 (h.inc1 i) (contA_mirror h hm i) (h.inc1 0) (contA_mirror h hm 0)
  have hp : ∀ i, conj (p i) ≠ 0 := by
    intro i h0; have := h.inc0 i; rw [h0, zero_mul, zero_re] at this; exact zero_ne_one this
  have hv : ∀ i, v i ≠ 0 := by
    intro i h0; have := ccw i; rw [h0, map_zero, zero_mul, zero_im] at this; exact lt_irrefl _ this
  have hN0 : N ≠ 0 := by rw [← hN 0]; exact mul_ne_zero (hp 0) (hv 0)
  set ρ := M / N with hρdef
  have step : ∀ i, v (i + 1) = ρ * v i := by
    intro i
    apply mul_left_cancel₀ (hp i)
    rw [hM i, show conj (p i) * (ρ * v i) = ρ * (conj (p i) * v i) by ring, hN i, hρdef,
      div_mul_cancel₀ _ hN0]
  have pow : ∀ n : ℕ, v n = ρ ^ n * v 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, step, ih]; ring
  have hρk : ρ ^ k = 1 := by
    have := pow k
    rw [ZMod.natCast_self] at this
    have h' : (1 - ρ ^ k) * v 0 = 0 := by rw [sub_mul, one_mul, ← this]; ring
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact (sub_eq_zero.mp h1).symm
    · exact absurd h1 (hv 0)
  have hρn : normSq ρ = 1 := by
    have hk : k ≠ 0 := NeZero.ne k
    have : normSq ρ ^ k = 1 := by rw [← map_pow, hρk, map_one]
    exact (pow_eq_one_iff_of_nonneg (normSq_nonneg ρ) hk).mp this
  have hρi : ρ.im ≠ 0 := by
    intro h0
    have c0 := ccw 0
    rw [step 0] at c0
    have e : conj (v 0) * (ρ * v 0) = ρ * (normSq (v 0) : ℂ) := by
      rw [normSq_eq_conj_mul_self]; ring
    rw [e, im_mul_ofReal, h0, zero_mul] at c0
    exact lt_irrefl _ c0
  refine ⟨ρ, step, hρk, hρn, ?_⟩
  apply threshold_alg a ρ η N hρn hη hρi (by rw [← hN 0]; exact h.inc0 0)
  · rw [← hN 0, ← mul_assoc, mul_comm ρ, mul_assoc, ← step 0]; exact h.inc1 0
  · rw [← hN 0]; exact contB_mirror h hm hη 0

/-- **The memory invariant at bisector contact:** `𝓘·(1 + Re(ρω̄)) = 2(1 + Re ρ)(1 + Re ω)`. -/
theorem bisector_index [NeZero k] (h : BisectorContact v p c a (η ^ 2)) (hm : Mirror v c η)
    (ha : a ≠ 0) (hη : normSq η = 1) (hηi : η.im ≠ 0)
    (ccw : ∀ i, 0 < (conj (v i) * v (i + 1)).im) :
    ∃ ρ : ℂ, (∀ i, v (i + 1) = ρ * v i) ∧ ρ ^ k = 1 ∧
      2 * a ^ 2 * (1 + (η ^ 2).re) * (1 + (ρ * conj (η ^ 2)).re) =
        2 * (1 + ρ.re) * (1 + (η ^ 2).re) := by
  obtain ⟨ρ, hs, hk, -, hth⟩ := bisector_regular h hm ha hη hηi ccw
  exact ⟨ρ, hs, hk, by rw [← hth]; ring⟩

/-- **The mirror propagates along the polygon.** In bisector contact, if the mirror relation holds
at vertex `i` (`v (c + 1 − i) = η·v̄ᵢ`), it holds at vertex `i + 1`. Edge `i` and the mirror image
of edge `c − i` both pass through `vᵢ` and `aη·vᵢ`, so they coincide (`pin`); that line then
carries both `vᵢ₊₁` and `η·v̄_{c−i}` together with their `aη̄`-multiples, which pins them equal. -/
theorem mirror_step (h : BisectorContact v p c a (η ^ 2)) (ha : a ≠ 0) (hη : normSq η = 1)
    (hηi : η.im ≠ 0) (hv : ∀ j, v j ≠ 0) (i : ZMod k)
    (hi : v (c + 1 - i) = η * conj (v i)) : v (c + 1 - (i + 1)) = η * conj (v (i + 1)) := by
  have hηη : η * conj η = 1 := by rw [mul_conj, hη, ofReal_one]
  have hηη' : conj η * η = 1 := by rw [mul_comm, hηη]
  have hb1 : ((a : ℂ) * η).im ≠ 0 := by
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; exact mul_ne_zero ha hηi
  have hb2 : ((a : ℂ) * conj η).im ≠ 0 := by
    simp only [mul_im, ofReal_re, ofReal_im, conj_im, zero_mul, add_zero]
    exact mul_ne_zero ha (neg_ne_zero.mpr hηi)
  have hre : ∀ z : ℂ, (conj z).re = z.re := fun z => conj_re z
  set p' := p (c - i)
  -- step 1: edge `i` through `vᵢ` and `aη·vᵢ`
  have e1 : (conj (p i) * v i).re = 1 := h.inc0 i
  have e2 : ((a : ℂ) * η * (conj (p i) * v i)).re = 1 := by
    have := h.contB i
    rw [hi, map_mul, conj_conj] at this
    rw [← this]; congr 1
    linear_combination (-(a : ℂ) * η * conj (p i) * v i) * hηη
  -- step 2: the mirror of edge `c − i` through the same two points
  have f1 : (conj η * p' * v i).re = 1 := by
    have := h.inc0 (c - i + 0)
    rw [add_zero] at this
    have := h.inc1 (c - i)
    rw [show c - i + 1 = c + 1 - i by ring, hi] at this
    rw [← hre, ← this]; congr 1; simp only [map_mul, conj_conj]; ring
  have f2 : ((a : ℂ) * η * (conj η * p' * v i)).re = 1 := by
    have := h.contA (c - i)
    rw [show c - (c - i) = i by ring] at this
    rw [← hre, ← this]; congr 1
    simp only [map_mul, conj_conj, conj_ofReal]
    linear_combination ((a : ℂ) * conj p' * conj (v i)) * hηη'
  -- step 3: the two lines coincide
  have hpq : conj (p i) = conj η * p' :=
    mul_right_cancel₀ (hv i) (pin _ _ _ hb1 e1 e2 f1 f2)
  -- step 4: `vᵢ₊₁` and `u = η·v̄_{c−i}` with their `aη̄`-multiples on edge `i`
  set u := η * conj (v (c - i))
  have g1 : (conj (p i) * v (i + 1)).re = 1 := h.inc1 i
  have g2 : ((a : ℂ) * conj η * (conj (p i) * v (i + 1))).re = 1 := by
    have := h.contB (c - i)
    rw [show c + 1 - (c - i) = i + 1 by ring] at this
    rw [hpq, ← hre, ← this]; congr 1
    simp only [map_mul, conj_conj, conj_ofReal]
    ring
  have g3 : (conj (p i) * u).re = 1 := by
    have := h.inc0 (c - i)
    rw [hpq, ← hre, ← this]; congr 1
    simp only [u, map_mul, conj_conj]
    linear_combination (conj p' * v (c - i)) * hηη
  have g4 : ((a : ℂ) * conj η * (conj (p i) * u)).re = 1 := by
    have := h.contA i
    rw [← this]; congr 1
    simp only [u]
    linear_combination ((a : ℂ) * conj (p i) * conj (v (c - i))) * hηη'
  have hp0 : conj (p i) ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_re] at e1; exact zero_ne_one e1
  have huv : v (i + 1) = u := mul_left_cancel₀ hp0 (pin _ _ _ hb2 g1 g2 g3 g4)
  rw [show c + 1 - (i + 1) = c - i by ring, huv]
  simp only [u, map_mul, conj_conj]
  linear_combination (-(v (c - i))) * hηη

/-- **Mirror at one vertex gives the mirror everywhere.** -/
theorem mirror_of_one [NeZero k] (h : BisectorContact v p c a (η ^ 2)) (ha : a ≠ 0)
    (hη : normSq η = 1) (hηi : η.im ≠ 0) (hv : ∀ j, v j ≠ 0) (j₀ : ZMod k)
    (h₀ : v (c + 1 - j₀) = η * conj (v j₀)) : Mirror v c η := by
  have hn : ∀ n : ℕ, v (c + 1 - (j₀ + n)) = η * conj (v (j₀ + n)) := by
    intro n; induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]; exact mirror_step h ha hη hηi hv _ ih
  intro j
  have := hn (j - j₀).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- **Contact rigidity at the bisector placement, from one mirrored vertex.** A polygon in bisector
contact with one vertex pair `j₀ ↔ c + 1 − j₀` mirrored across the bisector (for a vertex fixed by
the pairing, that vertex lies on the bisector) is an orbit of one rotation `ρ`, `ρ ^ k = 1`,
`|ρ| = 1`, and `a²(1 + Re(ρω̄)) = 1 + Re ρ`. -/
theorem bisector_regular_of_one [NeZero k] (h : BisectorContact v p c a (η ^ 2)) (ha : a ≠ 0)
    (hη : normSq η = 1) (hηi : η.im ≠ 0) (ccw : ∀ i, 0 < (conj (v i) * v (i + 1)).im)
    (j₀ : ZMod k) (h₀ : v (c + 1 - j₀) = η * conj (v j₀)) :
    ∃ ρ : ℂ, (∀ i, v (i + 1) = ρ * v i) ∧ ρ ^ k = 1 ∧ normSq ρ = 1 ∧
      a ^ 2 * (1 + (ρ * conj (η ^ 2)).re) = 1 + ρ.re := by
  have hv : ∀ i, v i ≠ 0 := by
    intro i h0; have := ccw i; rw [h0, map_zero, zero_mul, zero_im] at this
    exact lt_irrefl _ this
  exact bisector_regular h (mirror_of_one h ha hη hηi hv j₀ h₀) ha hη hηi ccw

end

/-- **The threshold in angles.** `a²(1 + cos(φ − 2ψ)) = 1 + cos φ` is `a²cos²(φ/2 − ψ) = cos²(φ/2)`;
at `φ = 2π/k`, `ψ = π/m` it is the bisector threshold `a·cos(π/k − π/m) = cos(π/k)`. -/
theorem threshold_cos (a φ ψ : ℝ) :
    a ^ 2 * (1 + Real.cos (φ - 2 * ψ)) = 1 + Real.cos φ ↔
      a ^ 2 * Real.cos (φ / 2 - ψ) ^ 2 = Real.cos (φ / 2) ^ 2 := by
  have e1 : Real.cos (φ - 2 * ψ) = 2 * Real.cos (φ / 2 - ψ) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have e2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  rw [e1, e2]; constructor <;> intro h <;> linarith

end ObeliskV6.Analysis.Information.MemoryBisector
