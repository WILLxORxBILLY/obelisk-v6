import Mathlib

/-!
# Contact rigidity at the index placement: the contact pattern forces the index

Mathlib, over `ℂ`. A reading, on the plane geometry of `Analysis.Information.MemoryPolygon`.
Response means are complex numbers; the two damped reflections are `v ↦ a·v̄` and
`v ↦ a·ω·v̄` (`ω = e^{2iθ}` a unit complex number, `Im ω ≠ 0`), and their memory invariant is
`𝓘 = 2a²(1 + Re ω)` (`Bridges.Information.MemoryInvariant`: `𝓘 = 2(1 + g)` on dualities, scaled
by `a²`, with `g = Re ω`).

A polygon with vertices `v i` (`i : ZMod k`), turning counter-clockwise (`Im(v̄ᵢ vᵢ₊₁) > 0`), has
edge `i` through `v i` and `v (i + 1)`, written by its polar point `p i`: the edge line is
`{y : Re(p̄ᵢ y) = 1}`. The pair is in **index-placement contact** (`IndexContact`) when for every
edge `i` both images of the vertex `v (c − i)` lie on edge `i`: the contact pattern of every
extremal polygon found numerically on the index side.

Proved (`index_contact_regular`): then there is `ρ` with `v (i + 1) = ρ · v i` for every `i`,
`ρ ^ k = 1`, `|ρ| = 1`, and **`𝓘 = 2 + 2·Re ρ`**. So the polygon is regular, its vertices an
orbit of the rotation `ρ = e^{2πin/k}`, and `𝓘 = 4cos²(πn/k)`: the contact pattern forces the
memory invariant onto the index ladder. At winding one, `𝓘 = 4cos²(π/k)`, the threshold of
`MemoryPolygon.index_at_threshold`.

The steps: both contacts pin `w = p i · v (c − i)` to one number `Z` (`pin`), with
`|Z|² = 2/(a²(1 + Re ω))` (`normSq_pin`); incidence then reads `Re(Z̄ · v_ℓ · v_j) = |v_ℓ|²` for
`ℓ + j ∈ {c, c + 1}` (`incidence_rel`), symmetric in `ℓ, j`, so all radii are equal
(`radius_step`); with equal radii `Z̄ v_ℓ v_j` has fixed real part and modulus, and the
counter-clockwise turn fixes the sign of its imaginary part, so all consecutive ratios agree.
-/

namespace ObeliskV6.Analysis.Information.MemoryContact

open Complex ComplexConjugate

/-- **Both contacts pin one number.** Two solutions of `a·Re w = 1`, `a·Re(ω̄ w) = 1` agree. -/
theorem pin (a : ℝ) (ω w w' : ℂ) (hωi : ω.im ≠ 0)
    (h1 : a * w.re = 1) (h2 : a * (conj ω * w).re = 1)
    (h1' : a * w'.re = 1) (h2' : a * (conj ω * w').re = 1) : w = w' := by
  simp only [mul_re, conj_re, conj_im] at h2 h2'
  have hre : w.re = w'.re := by
    have ha : a ≠ 0 := by rintro rfl; simp at h1
    exact mul_left_cancel₀ ha (h1.trans h1'.symm)
  apply Complex.ext hre
  have : ω.im * (a * w.im) = ω.im * (a * w'.im) := by rw [hre] at h2; nlinarith
  have ha : a ≠ 0 := by rintro rfl; simp at h1
  have := mul_left_cancel₀ hωi this
  exact mul_left_cancel₀ ha this

/-- `|Z|² = 2/(a²(1 + Re ω))` for the pinned number. -/
theorem normSq_pin (a : ℝ) (ω w : ℂ) (ha : a ≠ 0) (hω : normSq ω = 1) (hωi : ω.im ≠ 0)
    (h1 : a * w.re = 1) (h2 : a * (conj ω * w).re = 1) :
    normSq w * (a ^ 2 * (1 + ω.re)) = 2 := by
  simp only [mul_re, conj_re, conj_im] at h2
  rw [normSq_apply] at hω ⊢
  have hre : w.re = 1 / a := by field_simp; linarith
  have him : ω.im * w.im = (1 - ω.re) / a := by
    rw [hre] at h2; field_simp at h2 ⊢; linarith
  have hwim : w.im = (1 - ω.re) / (a * ω.im) := by
    have h' := him
    field_simp at h' ⊢
    linarith
  rw [hre, hwim]
  field_simp
  nlinarith [hω]

variable {k : ℕ}

/-- Index-placement contact of the two damped reflections with the polygon `v`, polar points `p`. -/
structure IndexContact (v p : ZMod k → ℂ) (c : ZMod k) (a : ℝ) (ω : ℂ) : Prop where
  inc0 : ∀ i, (conj (p i) * v i).re = 1
  inc1 : ∀ i, (conj (p i) * v (i + 1)).re = 1
  contA : ∀ i, (conj (p i) * (a * conj (v (c - i)))).re = 1
  contB : ∀ i, (conj (p i) * (a * ω * conj (v (c - i)))).re = 1

section
variable {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {ω : ℂ}

theorem contA_re (h : IndexContact v p c a ω) (i : ZMod k) : a * (p i * v (c - i)).re = 1 := by
  have := h.contA i
  have e : conj (p i) * (a * conj (v (c - i))) = (a : ℂ) * conj (p i * v (c - i)) := by
    rw [map_mul]; ring
  rw [e, re_ofReal_mul, conj_re] at this; exact this

theorem contB_re (h : IndexContact v p c a ω) (i : ZMod k) :
    a * (conj ω * (p i * v (c - i))).re = 1 := by
  have := h.contB i
  have e : conj (p i) * (a * ω * conj (v (c - i))) =
      (a : ℂ) * conj (conj ω * (p i * v (c - i))) := by
    simp only [map_mul, conj_conj]; ring
  rw [e, re_ofReal_mul, conj_re] at this; exact this

/-- All the pinned numbers agree. -/
theorem pinned (h : IndexContact v p c a ω) (hωi : ω.im ≠ 0) (i : ZMod k) :
    p i * v (c - i) = p 0 * v (c - 0) :=
  pin a ω _ _ hωi (contA_re h i) (contB_re h i) (contA_re h 0) (contB_re h 0)

/-- **Incidence after pinning:** `Re(Z̄ · v_ℓ · v_j) = |v_ℓ|²`, `ℓ = c − i`, `j` an end of edge `i`. -/
theorem incidence_rel (i j : ZMod k) (hij : (conj (p i) * v j).re = 1) :
    (conj (p i * v (c - i)) * v (c - i) * v j).re = normSq (v (c - i)) := by
  have e : conj (p i * v (c - i)) * v (c - i) * v j =
      conj (p i) * v j * (normSq (v (c - i)) : ℂ) := by
    rw [normSq_eq_conj_mul_self, map_mul]; ring
  rw [e, re_mul_ofReal, hij, one_mul]

/-- **One step of equal radii:** `|v (i + 1)| = |v i|`. -/
theorem radius_step (h : IndexContact v p c a ω) (hωi : ω.im ≠ 0) (i : ZMod k) :
    normSq (v (i + 1)) = normSq (v i) := by
  set Z := p 0 * v (c - 0)
  have pz : ∀ j, p j * v (c - j) = Z := fun j => pinned h hωi j
  -- pairs with sum `c`
  have r1 := incidence_rel (c := c) i i (h.inc0 i)
  have r2 := incidence_rel (c := c) (c - i) (c - i) (h.inc0 (c - i))
  rw [pz] at r1 r2
  rw [show c - (c - i) = i by ring] at r2
  -- pairs with sum `c + 1`
  have r3 := incidence_rel (c := c) i (i + 1) (h.inc1 i)
  have r4 := incidence_rel (c := c) (c - i - 1) (c - i - 1 + 1) (h.inc1 (c - i - 1))
  rw [pz] at r3 r4
  rw [show c - (c - i - 1) = i + 1 by ring, show c - i - 1 + 1 = c - i by ring] at r4
  have s1 : normSq (v (c - i)) = normSq (v i) := by
    rw [← r1, ← r2]; ring_nf
  have s2 : normSq (v (c - i)) = normSq (v (i + 1)) := by
    rw [← r3, ← r4]; ring_nf
  rw [← s2, s1]


/-- **All radii are equal.** -/
theorem radii_equal [NeZero k] (h : IndexContact v p c a ω) (hωi : ω.im ≠ 0) (i : ZMod k) :
    normSq (v i) = normSq (v 0) := by
  have hn : ∀ n : ℕ, normSq (v n) = normSq (v 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, radius_step h hωi, ih]
  rw [← ZMod.natCast_zmod_val i]; exact hn _

/-- **Contact rigidity at the index placement.** The polygon is an orbit of one rotation `ρ`,
`ρ ^ k = 1`, and the memory invariant `𝓘 = 2a²(1 + Re ω)` equals `2 + 2·Re ρ`. -/
theorem index_contact_regular [NeZero k] (h : IndexContact v p c a ω) (ha : 0 < a)
    (hω : normSq ω = 1) (hωi : ω.im ≠ 0) (ccw : ∀ i, 0 < (conj (v i) * v (i + 1)).im) :
    ∃ ρ : ℂ, (∀ i, v (i + 1) = ρ * v i) ∧ ρ ^ k = 1 ∧ normSq ρ = 1 ∧
      2 * a ^ 2 * (1 + ω.re) = 2 + 2 * ρ.re := by
  set Z := p 0 * v (c - 0) with hZdef
  have pz : ∀ j, p j * v (c - j) = Z := fun j => pinned h hωi j
  have hZre : a * Z.re = 1 := contA_re h 0
  have hnZ : normSq Z * (a ^ 2 * (1 + ω.re)) = 2 :=
    normSq_pin a ω Z ha.ne' hω hωi (contA_re h 0) (contB_re h 0)
  have hZ0 : Z ≠ 0 := by rintro hz; rw [hz] at hZre; simp at hZre
  set r := normSq (v 0) with hr
  have rad : ∀ j, normSq (v j) = r := fun j => radii_equal h hωi j
  have hvc : v (c - 0) ≠ 0 := by intro hv; apply hZ0; rw [hZdef, hv, mul_zero]
  have hrpos : 0 < r := by rw [← rad (c - 0)]; exact normSq_pos.mpr hvc
  have hv : ∀ j, v j ≠ 0 := fun j hj => by
    have := rad j; rw [hj, map_zero] at this; linarith
  -- `ζ i = Z̄ v_ℓ v_i`, `ζ' i = Z̄ v_ℓ v_{i+1}`
  set W : ZMod k → ℂ := fun i => conj Z * v (c - i) with hW
  have hW0 : ∀ i, W i ≠ 0 := fun i => mul_ne_zero ((map_ne_zero _).mpr hZ0) (hv _)
  have reζ : ∀ i, (W i * v i).re = r := by
    intro i; have := incidence_rel (c := c) i i (h.inc0 i); rw [pz] at this
    simp only [hW]; rw [this, rad]
  have reζ' : ∀ i, (W i * v (i + 1)).re = r := by
    intro i; have := incidence_rel (c := c) i (i + 1) (h.inc1 i); rw [pz] at this
    simp only [hW]; rw [this, rad]
  have nζ : ∀ i j, normSq (W i * v j) = normSq Z * r * r := by
    intro i j; simp only [hW, normSq_mul, normSq_conj, rad]
  -- `ζ' = conj ζ`
  have flip : ∀ i, W i * v (i + 1) = conj (W i * v i) := by
    intro i
    have e1 := reζ i; have e2 := reζ' i
    have n1 := nζ i i; have n2 := nζ i (i + 1)
    rw [normSq_apply] at n1 n2
    have hsq : (W i * v (i + 1)).im ^ 2 = (W i * v i).im ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hh | hh
    · -- same imaginary part would give `v (i + 1) = v i`
      exfalso
      have : W i * v (i + 1) = W i * v i := Complex.ext (e2.trans e1.symm) hh
      have := mul_left_cancel₀ (hW0 i) this
      have c0 := ccw i; rw [this] at c0
      have : (conj (v i) * v i).im = 0 := by rw [mul_im, conj_re, conj_im]; ring
      linarith
    · apply Complex.ext
      · rw [conj_re, e2, e1]
      · rw [conj_im]; linarith
  -- the counter-clockwise turn makes `Im ζ < 0`
  have imneg : ∀ i, (W i * v i).im < 0 := by
    intro i
    have key : conj (v i) * v (i + 1) * (normSq (W i) : ℂ) = conj (W i * v i) ^ 2 := by
      rw [normSq_eq_conj_mul_self, sq]
      have gen : ∀ w x y : ℂ, conj x * y * (conj w * w) = conj (w * x) * (w * y) := by
        intro w x y; rw [map_mul]; ring
      have e0 := gen (W i) (v i) (v (i + 1))
      rw [e0, flip i]
    have e : (conj (W i * v i) ^ 2).im = -2 * (W i * v i).re * (W i * v i).im := by
      rw [sq, mul_im, conj_re, conj_im]; ring
    have hc := congrArg Complex.im key
    rw [im_mul_ofReal, e, reζ] at hc
    have hnW : 0 < normSq (W i) := normSq_pos.mpr (hW0 i)
    have := mul_pos (ccw i) hnW
    nlinarith
  -- all `ζ i` agree
  have ζeq : ∀ i, W i * v i = W 0 * v 0 := by
    intro i
    have n1 := nζ i i; have n0 := nζ 0 0
    rw [normSq_apply] at n1 n0
    have hre : (W i * v i).re = (W 0 * v 0).re := by rw [reζ, reζ]
    have hsq : (W i * v i).im ^ 2 = (W 0 * v 0).im ^ 2 := by rw [hre] at n1; nlinarith
    have h1 := imneg i; have h0 := imneg 0
    apply Complex.ext hre
    nlinarith [sq_nonneg ((W i * v i).im - (W 0 * v 0).im), sq_nonneg ((W i * v i).im + (W 0 * v 0).im)]
  set ζ := W 0 * v 0 with hζ
  have hζ0 : ζ ≠ 0 := mul_ne_zero (hW0 0) (hv 0)
  refine ⟨conj ζ / ζ, ?_, ?_, ?_, ?_⟩
  · intro i
    have a1 := ζeq i
    have a2 := flip i
    rw [a1] at a2
    field_simp
    have : v (i + 1) * (W i * v i) = W i * v (i + 1) * v i := by ring
    rw [a1] at this; rw [this, a2]
  · have step : ∀ i, v (i + 1) = conj ζ / ζ * v i := by
      intro i
      have a1 := ζeq i
      have a2 := flip i
      rw [a1] at a2
      field_simp
      have : v (i + 1) * (W i * v i) = W i * v (i + 1) * v i := by ring
      rw [a1] at this; rw [this, a2]
    have pow : ∀ n : ℕ, v n = (conj ζ / ζ) ^ n * v 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, step, ih]; ring
    have := pow k
    rw [ZMod.natCast_self] at this
    have h0 := hv 0
    have : (1 - (conj ζ / ζ) ^ k) * v 0 = 0 := by rw [sub_mul, one_mul, ← this]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact (sub_eq_zero.mp h1).symm
    · exact absurd h1 h0
  · rw [map_div₀, normSq_conj, div_self (normSq_pos.mpr hζ0).ne']
  · have nz := nζ 0 0
    have re0 := reζ 0
    rw [← hζ] at nz re0
    rw [div_re, conj_re, conj_im, re0]
    have hnζ : normSq ζ = ζ.re ^ 2 + ζ.im ^ 2 := by rw [normSq_apply]; ring
    rw [re0] at hnζ
    have hpos : 0 < normSq ζ := normSq_pos.mpr hζ0
    rw [nz] at hpos ⊢
    have hnZpos : 0 < normSq Z := normSq_pos.mpr hZ0
    field_simp
    nlinarith [hnZ, hnζ, nz]

end

end ObeliskV6.Analysis.Information.MemoryContact
