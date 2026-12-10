import ObeliskV6.Forms.HarmonicQuadruple

/-!
# Forms — one symmetric binary form: signature, roots, factors and contacts

Lean core only. Rational arithmetic.

Every symmetric 2 × 2 form is `Q = tI + xX + zZ = [[t + z, x], [x, t − z]]`, with `X`, `Z` the
two swaps of `Forms.HarmonicQuadruple`. Its value at `(u, v)` is
`q(u, v) = (t + z)u² + 2xuv + (t − z)v²` (`val`).

**Stated choices** (as in `Forms.HarmonicQuadruple`): positive mixtures are the states
`ρ = ½(I + xX + zZ)`; the comparison is against the invariant state `ω = ½I`, the only state fixed
by both swaps (`HarmonicQuadruple.invariant_form_iff`); the removed fraction `h` is a free number.

**Proved.**
1. `det_eq`: `det Q = t² − x² − z²`. `remainder_matrix`, `four_det_remainder`: the remainder
   `D = ρ − hω` is the form with `t = (1 − h)/2`, and `4 det D = (1 − h)² − x² − z²`.
2. The classification by sign of determinant and trace:
   `psd_iff` (`q ≥ 0` everywhere ⟺ `t ≥ 0`, `det ≥ 0`), `posDef_iff` (`q > 0` off zero ⟺
   `t > 0`, `det > 0`), `indefinite_iff` (`q` takes both signs ⟺ `det < 0`), `zero_iff`
   (`q ≡ 0` ⟺ `Q = 0`).
3. Roots, read projectively: `posDef_no_root` (none inside); `rank_one_is_square` and
   `square_is_rank_one` (the boundary forms are exactly `λ ℓ²`, `λ ≠ 0`, `ℓ ≠ 0`);
   `rank_one_one_root` (all roots of a boundary form are one point); `indefinite_two_roots`
   (when `−det` is a square `s²`, `s ≠ 0`, the form is `ℓ₁ℓ₂` with `ℓ₁`, `ℓ₂` not proportional);
   `three_roots_zero` (three distinct roots force `Q = 0`; `zero_iff`: the zero form has every
   point as a root).
4. `factor_of_root`: a root `e` gives the factor `ℓ_e(u, v) = e₁v − e₂u`.
   `share_root_iff_share_factor`: two forms have a common root exactly when they have a common
   linear factor.
5. **Contacts.** For a root `e = (u, v)` of `Q`, `N = u² + v²`, the contact is the form
   `C_e = tI + p_x X + p_z Z` with `(p_x, p_z) = −t(2uv, u² − v²)/N` (`contact`): the boundary
   form at the same trace with its double root at `e`. `contact_rank_one`, `contact_root`;
   `root_contact`, `root_iff_contact`: `e` is a root of `Q` exactly when `x p_x + z p_z = t²`
   (`t ≠ 0` for the converse);
   `tangency`: `(x − p_x)p_x + (z − p_z)p_z = 0`, in trace form `tr((Q − C_e) C_e) = 0`
   (`tangency_trace`); `contact_eq_iff`: two roots give the same contact exactly when they are
   the same point (`t ≠ 0`); `shared_root_shared_contact`: two forms at one level with a common
   root have the same contact.
6. **Coalescence.** `contacts_sum`, `contacts_gap`: two distinct contacts `p₁ ≠ p₂` of `(x, z)` at
   level `t` satisfy `r²(p₁ + p₂) = 2t²(x, z)` and `r²|p₁ − p₂|² = 4t²(r² − t²)`, `r² = x² + z²`;
   so the gap closes exactly as `r² → t²`.
7. **The largest removable share.** `remainder_psd_iff`: for `0 ≤ r`, `r² = x² + z²`, the
   remainder `ρ − hω` is positive semidefinite exactly when `h ≤ 1 − r`; `remainder_at_max`: at
   `h = 1 − r` it has determinant zero. `decomposition`: for `h < 1`, `ρ = hω + (1 − h)σ` with
   `σ = D/(1 − h)` of trace one, and `σ` is positive semidefinite exactly when `D` is.
-/
namespace ObeliskV6.Forms.BinaryForm

/-- `Q = tI + xX + zZ`. -/
structure Form where
  t : Rat
  x : Rat
  z : Rat
  deriving DecidableEq, Repr

namespace Form

def matrix (Q : Form) : HarmonicQuadruple.M2 Rat := ⟨Q.t + Q.z, Q.x, Q.x, Q.t - Q.z⟩

def val (Q : Form) (u v : Rat) : Rat :=
  (Q.t + Q.z) * (u * u) + 2 * Q.x * (u * v) + (Q.t - Q.z) * (v * v)

def det (Q : Form) : Rat := Q.t * Q.t - Q.x * Q.x - Q.z * Q.z

def PSD (Q : Form) : Prop := ∀ u v, 0 ≤ Q.val u v
def PosDef (Q : Form) : Prop := ∀ u v, (u ≠ 0 ∨ v ≠ 0) → 0 < Q.val u v
def Indefinite (Q : Form) : Prop := (∃ u v, 0 < Q.val u v) ∧ (∃ u v, Q.val u v < 0)
def IsZero (Q : Form) : Prop := Q.t = 0 ∧ Q.x = 0 ∧ Q.z = 0

/-- The trace pairing `tr(Q Q') = 2(tt' + xx' + zz')`, halved. -/
def pair (Q Q' : Form) : Rat := Q.t * Q'.t + Q.x * Q'.x + Q.z * Q'.z

end Form

open Form

/-! ## Helpers -/

theorem mdc (a b : Rat) (h : a ≠ 0) : a * (b / a) = b := by grind
theorem mlc (a b c : Rat) (h : a ≠ 0) (e : a * b = a * c) : b = c := by grind
theorem ddi (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) : a / b = c / d ↔ a * d = c * b := by grind

theorem sq_nn (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem sq_pos (a : Rat) (h : a ≠ 0) : 0 < a * a := by
  have h1 := sq_nn a
  have h2 : a * a ≠ 0 := by
    intro e; rcases Rat.mul_eq_zero.mp e with e | e <;> exact h e
  grind

theorem mul_pos' (a b : Rat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 := Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)
  have h2 : a * b ≠ 0 := by
    intro e; rcases Rat.mul_eq_zero.mp e with e | e <;> grind
  grind

theorem mul_nn_of_nonpos (a b : Rat) (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind)
  grind

/-- `(t + z) q = ((t + z)u + xv)² + det · v²`. -/
theorem complete_left (Q : Form) (u v : Rat) :
    (Q.t + Q.z) * Q.val u v = ((Q.t + Q.z) * u + Q.x * v) * ((Q.t + Q.z) * u + Q.x * v) +
      Q.det * (v * v) := by
  simp only [val, det]; grind

/-- `(t − z) q = ((t − z)v + xu)² + det · u²`. -/
theorem complete_right (Q : Form) (u v : Rat) :
    (Q.t - Q.z) * Q.val u v = ((Q.t - Q.z) * v + Q.x * u) * ((Q.t - Q.z) * v + Q.x * u) +
      Q.det * (u * u) := by
  simp only [val, det]; grind

theorem det_eq (Q : Form) :
    HarmonicQuadruple.det Q.matrix = Q.det := by
  simp only [HarmonicQuadruple.det, matrix, det]; grind

/-- `ρ − hω` with `ρ = ½(I + xX + zZ)`, `ω = ½I`. -/
def remainder (x z h : Rat) : Form := ⟨(1 - h) / 2, x / 2, z / 2⟩

theorem remainder_matrix (x z h : Rat) :
    (remainder x z h).matrix =
      ⟨(HarmonicQuadruple.rho x z).a - h / 2, (HarmonicQuadruple.rho x z).b,
        (HarmonicQuadruple.rho x z).c, (HarmonicQuadruple.rho x z).d - h / 2⟩ := by
  simp only [matrix, remainder, HarmonicQuadruple.rho, HarmonicQuadruple.M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem four_det_remainder (x z h : Rat) :
    4 * (remainder x z h).det = (1 - h) * (1 - h) - x * x - z * z := by
  simp only [det, remainder]; grind

/-! ## Signature -/

theorem val_one_zero (Q : Form) : Q.val 1 0 = Q.t + Q.z := by simp only [val]; grind
theorem val_zero_one (Q : Form) : Q.val 0 1 = Q.t - Q.z := by simp only [val]; grind
theorem val_left (Q : Form) : Q.val Q.x (-(Q.t + Q.z)) = (Q.t + Q.z) * Q.det := by
  simp only [val, det]; grind
theorem val_right (Q : Form) : Q.val (-(Q.t - Q.z)) Q.x = (Q.t - Q.z) * Q.det := by
  simp only [val, det]; grind

theorem psd_iff (Q : Form) : Q.PSD ↔ 0 ≤ Q.t ∧ 0 ≤ Q.det := by
  constructor
  · intro h
    have a := h 1 0; have b := h 0 1
    rw [val_one_zero] at a; rw [val_zero_one] at b
    refine ⟨by grind, ?_⟩
    by_cases hp : 0 < Q.t + Q.z
    · have c := h Q.x (-(Q.t + Q.z)); rw [val_left] at c
      refine Classical.byContradiction fun hd => ?_
      have := mul_pos' (Q.t + Q.z) (-Q.det) hp (by grind)
      grind
    · by_cases hm : 0 < Q.t - Q.z
      · have c := h (-(Q.t - Q.z)) Q.x; rw [val_right] at c
        refine Classical.byContradiction fun hd => ?_
        have := mul_pos' (Q.t - Q.z) (-Q.det) hm (by grind)
        grind
      · have ht : Q.t = 0 := by grind
        have hz : Q.z = 0 := by grind
        have c1 := h 1 1; have c2 := h 1 (-1)
        simp only [val] at c1 c2
        have hx : Q.x = 0 := by grind
        simp only [det, ht, hz, hx]; grind
  · rintro ⟨ht, hd⟩ u v
    by_cases hp : 0 < Q.t + Q.z
    · have e := complete_left Q u v
      have s1 := sq_nn ((Q.t + Q.z) * u + Q.x * v)
      have s2 := Rat.mul_nonneg hd (sq_nn v)
      refine Classical.byContradiction fun hn => ?_
      have := mul_pos' (Q.t + Q.z) (-Q.val u v) hp (by grind)
      grind
    · by_cases hm : 0 < Q.t - Q.z
      · have e := complete_right Q u v
        have s1 := sq_nn ((Q.t - Q.z) * v + Q.x * u)
        have s2 := Rat.mul_nonneg hd (sq_nn u)
        refine Classical.byContradiction fun hn => ?_
        have := mul_pos' (Q.t - Q.z) (-Q.val u v) hm (by grind)
        grind
      · have ht0 : Q.t = 0 := by grind
        have hz : Q.z = 0 := by grind
        have hx : Q.x * Q.x = 0 := by simp only [det, ht0, hz] at hd; have := sq_nn Q.x; grind
        have hx0 : Q.x = 0 := by rcases Rat.mul_eq_zero.mp hx with e | e <;> exact e
        simp only [val, ht0, hz, hx0]; grind

theorem posDef_iff (Q : Form) : Q.PosDef ↔ 0 < Q.t ∧ 0 < Q.det := by
  constructor
  · intro h
    have a := h 1 0 (Or.inl (by decide)); have b := h 0 1 (Or.inr (by decide))
    rw [val_one_zero] at a; rw [val_zero_one] at b
    refine ⟨by grind, ?_⟩
    have c := h Q.x (-(Q.t + Q.z)) (Or.inr (by grind)); rw [val_left] at c
    refine Classical.byContradiction fun hd => ?_
    have := Rat.mul_nonneg (Rat.le_of_lt a) (show 0 ≤ -Q.det by grind)
    grind
  · rintro ⟨ht, hd⟩ u v huv
    -- `t + z > 0`: `(t + z)(t − z) = det + x² > 0` and `(t + z) + (t − z) = 2t > 0`.
    have hp : 0 < Q.t + Q.z := by
      refine Classical.byContradiction fun hn => ?_
      have hm : Q.t - Q.z > 0 := by grind
      have := Rat.mul_nonneg (show 0 ≤ -(Q.t + Q.z) by grind) (Rat.le_of_lt hm)
      have hx := sq_nn Q.x
      have : (Q.t + Q.z) * (Q.t - Q.z) = Q.det + Q.x * Q.x := by simp only [det]; grind
      grind
    have e := complete_left Q u v
    have s1 := sq_nn ((Q.t + Q.z) * u + Q.x * v)
    rcases huv with hu | hv
    · by_cases hv : v = 0
      · subst hv
        have := sq_pos u hu
        have := mul_pos' (Q.t + Q.z) (u * u) hp this
        simp only [val]; grind
      · have s2 := mul_pos' Q.det (v * v) hd (sq_pos v hv)
        refine Classical.byContradiction fun hn => ?_
        have := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0 ≤ -Q.val u v by grind)
        grind
    · have s2 := mul_pos' Q.det (v * v) hd (sq_pos v hv)
      refine Classical.byContradiction fun hn => ?_
      have := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0 ≤ -Q.val u v by grind)
      grind

/-- The negative of a form. -/
def Form.neg (Q : Form) : Form := ⟨-Q.t, -Q.x, -Q.z⟩

theorem val_neg (Q : Form) (u v : Rat) : Q.neg.val u v = -Q.val u v := by
  simp only [val, neg]; grind
theorem det_neg (Q : Form) : Q.neg.det = Q.det := by simp only [det, neg]; grind

theorem indefinite_iff (Q : Form) : Q.Indefinite ↔ Q.det < 0 := by
  constructor
  · rintro ⟨⟨u, v, hp⟩, ⟨u', v', hn⟩⟩
    refine Classical.byContradiction fun hd => ?_
    by_cases ht : 0 ≤ Q.t
    · have := (psd_iff Q).mpr ⟨ht, by grind⟩ u' v'; grind
    · have := (psd_iff Q.neg).mpr ⟨by simp only [neg]; grind, by rw [det_neg]; grind⟩ u v
      rw [val_neg] at this; grind
  · intro hd
    by_cases hp : 0 < Q.t + Q.z
    · refine ⟨⟨1, 0, by rw [val_one_zero]; exact hp⟩, ⟨Q.x, -(Q.t + Q.z), ?_⟩⟩
      rw [val_left]
      have := mul_pos' (Q.t + Q.z) (-Q.det) hp (by grind); grind
    · by_cases hm : Q.t + Q.z < 0
      · refine ⟨⟨Q.x, -(Q.t + Q.z), ?_⟩, ⟨1, 0, by rw [val_one_zero]; exact hm⟩⟩
        rw [val_left]
        have := mul_pos' (-(Q.t + Q.z)) (-Q.det) (by grind) (by grind); grind
      · have h0 : Q.t + Q.z = 0 := by grind
        have hx : Q.x ≠ 0 := by
          intro hx
          have : Q.det = (Q.t + Q.z) * (Q.t - Q.z) - Q.x * Q.x := by simp only [det]; grind
          rw [h0, hx] at this; grind
        have key : ∀ w : Rat, Q.val (w / (2 * Q.x) - (Q.t - Q.z) / (2 * Q.x)) 1 = w := by
          intro w
          simp only [val]
          have : (2 * Q.x) * ((w - (Q.t - Q.z)) / (2 * Q.x)) = w - (Q.t - Q.z) := by
            exact mdc _ _ (by grind)
          rw [show Q.t + Q.z = 0 from h0]
          grind
        exact ⟨⟨_, _, by rw [key 1]; decide⟩, ⟨_, _, by rw [key (-1)]; decide⟩⟩

theorem zero_iff (Q : Form) : (∀ u v, Q.val u v = 0) ↔ Q.IsZero := by
  constructor
  · intro h
    have a := h 1 0; have b := h 0 1; have c := h 1 1
    simp only [val] at a b c
    refine ⟨by grind, by grind, by grind⟩
  · rintro ⟨ht, hx, hz⟩ u v; simp only [val, ht, hx, hz]; grind

/-! ## Roots -/

theorem posDef_no_root (Q : Form) (ht : 0 < Q.t) (hd : 0 < Q.det) (u v : Rat)
    (h : Q.val u v = 0) : u = 0 ∧ v = 0 := by
  refine Classical.byContradiction fun hn => ?_
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_cases hu : u = 0
    · exact Or.inr (fun hv => hn ⟨hu, hv⟩)
    · exact Or.inl hu
  have := (posDef_iff Q).mpr ⟨ht, hd⟩ u v huv
  grind

/-- The form `λ(pu + qv)²`. -/
def square (lam p q : Rat) : Form := ⟨lam * (p * p + q * q) / 2, lam * p * q, lam * (p * p - q * q) / 2⟩

theorem square_val (lam p q u v : Rat) :
    (square lam p q).val u v = lam * ((p * u + q * v) * (p * u + q * v)) := by
  simp only [val, square]; grind

theorem square_is_rank_one (lam p q : Rat) : (square lam p q).det = 0 := by
  simp only [det, square]; grind

/-- **Boundary forms are squares.** A nonzero form of determinant zero is `λ ℓ²`. -/
theorem rank_one_is_square (Q : Form) (hd : Q.det = 0) (hz : ¬ Q.IsZero) :
    ∃ lam p q : Rat, lam ≠ 0 ∧ (p ≠ 0 ∨ q ≠ 0) ∧ ∀ u v, Q.val u v = lam * ((p * u + q * v) * (p * u + q * v)) := by
  by_cases hp : Q.t + Q.z = 0
  · have hx : Q.x = 0 := by
      have : Q.det = (Q.t + Q.z) * (Q.t - Q.z) - Q.x * Q.x := by simp only [det]; grind
      rw [hp] at this
      have : Q.x * Q.x = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
    have hm : Q.t - Q.z ≠ 0 := by
      intro hm; apply hz; refine ⟨by grind, hx, by grind⟩
    refine ⟨Q.t - Q.z, 0, 1, hm, Or.inr (by decide), fun u v => ?_⟩
    simp only [val, hx]; rw [show Q.t + Q.z = 0 from hp]; grind
  · refine ⟨1 / (Q.t + Q.z), Q.t + Q.z, Q.x, ?_, Or.inl hp, fun u v => ?_⟩
    · grind
    · have e := complete_left Q u v
      rw [hd] at e
      have : Q.val u v = (1 / (Q.t + Q.z)) * ((Q.t + Q.z) * Q.val u v) := by
        rw [← Rat.mul_assoc, Rat.div_mul_cancel hp]; grind
      rw [this, e]; grind

/-- Points `e`, `e'` of the line are the same. -/
def Same (u v u' v' : Rat) : Prop := u * v' - v * u' = 0

/-- **One root on the boundary.** -/
theorem rank_one_one_root (Q : Form) (hd : Q.det = 0) (hz : ¬ Q.IsZero) (u v u' v' : Rat)
    (h : Q.val u v = 0) (h' : Q.val u' v' = 0) : Same u v u' v' := by
  obtain ⟨lam, p, q, hl, hpq, hf⟩ := rank_one_is_square Q hd hz
  rw [hf] at h h'
  have l1 : p * u + q * v = 0 := by
    rcases Rat.mul_eq_zero.mp h with e | e
    · exact absurd e hl
    · rcases Rat.mul_eq_zero.mp e with e | e <;> exact e
  have l2 : p * u' + q * v' = 0 := by
    rcases Rat.mul_eq_zero.mp h' with e | e
    · exact absurd e hl
    · rcases Rat.mul_eq_zero.mp e with e | e <;> exact e
  simp only [Same]
  have a : p * (u * v' - v * u') = 0 := by grind
  have b : q * (u * v' - v * u') = 0 := by grind
  rcases hpq with hp | hq
  · rcases Rat.mul_eq_zero.mp a with e | e
    · exact absurd e hp
    · exact e
  · rcases Rat.mul_eq_zero.mp b with e | e
    · exact absurd e hq
    · exact e

/-- **Two roots outside.** When `det Q = −s²`, `s ≠ 0`, `t + z ≠ 0`:
`(t + z) q = ℓ₁ ℓ₂`, `ℓ₁ = (t + z)u + (x + s)v`, `ℓ₂ = (t + z)u + (x − s)v`, not proportional. -/
theorem indefinite_two_roots (Q : Form) (s : Rat) (hs : s ≠ 0) (hd : Q.det = -(s * s))
    (hp : Q.t + Q.z ≠ 0) :
    (∀ u v, (Q.t + Q.z) * Q.val u v =
      ((Q.t + Q.z) * u + (Q.x + s) * v) * ((Q.t + Q.z) * u + (Q.x - s) * v)) ∧
      ¬ Same (Q.t + Q.z) (Q.x + s) (Q.t + Q.z) (Q.x - s) ∧
      Q.val (-(Q.x + s)) (Q.t + Q.z) = 0 ∧ Q.val (-(Q.x - s)) (Q.t + Q.z) = 0 ∧
      ¬ Same (-(Q.x + s)) (Q.t + Q.z) (-(Q.x - s)) (Q.t + Q.z) := by
  have hf : ∀ u v, (Q.t + Q.z) * Q.val u v =
      ((Q.t + Q.z) * u + (Q.x + s) * v) * ((Q.t + Q.z) * u + (Q.x - s) * v) := by
    intro u v; rw [complete_left, hd]; grind
  have root : ∀ w, (w = Q.x + s ∨ w = Q.x - s) → Q.val (-w) (Q.t + Q.z) = 0 := by
    intro w hw
    have e := hf (-w) (Q.t + Q.z)
    have : (Q.t + Q.z) * Q.val (-w) (Q.t + Q.z) = 0 := by rw [e]; rcases hw with rfl | rfl <;> grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · exact absurd e hp
    · exact e
  have ns : (Q.t + Q.z) * (2 * s) ≠ 0 := by
    intro e; rcases Rat.mul_eq_zero.mp e with e | e
    · exact hp e
    · exact hs (by grind)
  refine ⟨hf, ?_, root _ (Or.inl rfl), root _ (Or.inr rfl), ?_⟩ <;>
    (simp only [Same]; intro e; apply ns; grind)

/-! ## Factors -/

/-- **The factor of a root.** -/
theorem factor_of_root (Q : Form) (e1 e2 : Rat) (he : e1 ≠ 0 ∨ e2 ≠ 0) (h : Q.val e1 e2 = 0) :
    ∃ α β : Rat, ∀ u v, Q.val u v = (e1 * v - e2 * u) * (α * u + β * v) := by
  by_cases h2 : e2 = 0
  · subst h2
    have e1ne : e1 ≠ 0 := by rcases he with h | h; exact h; exact absurd rfl h
    have hA : Q.t + Q.z = 0 := by
      simp only [val] at h
      have : (Q.t + Q.z) * (e1 * e1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e
      · exact e
      · exact absurd (by rcases Rat.mul_eq_zero.mp e with e | e <;> exact e) e1ne
    refine ⟨2 * Q.x / e1, (Q.t - Q.z) / e1, fun u v => ?_⟩
    simp only [val]
    have a : e1 * (2 * Q.x / e1) = 2 * Q.x := mdc _ _ e1ne
    have b : e1 * ((Q.t - Q.z) / e1) = Q.t - Q.z := mdc _ _ e1ne
    rw [hA]; grind
  · refine ⟨-(Q.t + Q.z) / e2, (-(Q.t + Q.z) * e1 / e2 - 2 * Q.x) / e2, fun u v => ?_⟩
    simp only [val] at h ⊢
    have a : e2 * (-(Q.t + Q.z) / e2) = -(Q.t + Q.z) := mdc _ _ h2
    have b : e2 * (-(Q.t + Q.z) * e1 / e2) = -(Q.t + Q.z) * e1 := mdc _ _ h2
    have c : e2 * ((-(Q.t + Q.z) * e1 / e2 - 2 * Q.x) / e2) =
        -(Q.t + Q.z) * e1 / e2 - 2 * Q.x := mdc _ _ h2
    -- Multiply the target by `e2²` and use the three cancellations and the root.
    have key : e2 * e2 * ((Q.t + Q.z) * (u * u) + 2 * Q.x * (u * v) + (Q.t - Q.z) * (v * v)) =
        e2 * e2 * ((e1 * v - e2 * u) * (-(Q.t + Q.z) / e2 * u +
          (-(Q.t + Q.z) * e1 / e2 - 2 * Q.x) / e2 * v)) := by
      grind
    have e22 : e2 * e2 ≠ 0 := by
      intro e; rcases Rat.mul_eq_zero.mp e with e | e <;> exact h2 e
    exact mlc _ _ _ e22 key

/-- **Three roots force the zero form.** -/
theorem three_roots_zero (Q : Form) (u1 v1 u2 v2 u3 v3 : Rat)
    (h1 : Q.val u1 v1 = 0) (h2 : Q.val u2 v2 = 0) (h3 : Q.val u3 v3 = 0)
    (d12 : ¬ Same u1 v1 u2 v2) (d13 : ¬ Same u1 v1 u3 v3) (d23 : ¬ Same u2 v2 u3 v3) :
    Q.IsZero := by
  have ne1 : u1 ≠ 0 ∨ v1 ≠ 0 := by
    by_cases hu : u1 = 0
    · right; intro hv; apply d12; simp only [Same, hu, hv]; grind
    · exact Or.inl hu
  obtain ⟨α, β, hf⟩ := factor_of_root Q u1 v1 ne1 h1
  have m2 : α * u2 + β * v2 = 0 := by
    rw [hf] at h2
    rcases Rat.mul_eq_zero.mp h2 with e | e
    · exact absurd (by simp only [Same]; grind) d12
    · exact e
  have m3 : α * u3 + β * v3 = 0 := by
    rw [hf] at h3
    rcases Rat.mul_eq_zero.mp h3 with e | e
    · exact absurd (by simp only [Same]; grind) d13
    · exact e
  have a : α * (u2 * v3 - v2 * u3) = 0 := by grind
  have b : β * (u2 * v3 - v2 * u3) = 0 := by grind
  have hα : α = 0 := by rcases Rat.mul_eq_zero.mp a with e | e; exact e; exact absurd e d23
  have hβ : β = 0 := by rcases Rat.mul_eq_zero.mp b with e | e; exact e; exact absurd e d23
  apply (zero_iff Q).mp
  intro u v; rw [hf, hα, hβ]; grind

/-- **Common root ⟺ common linear factor.** -/
theorem share_root_iff_share_factor (Q₁ Q₂ : Form) :
    (∃ e1 e2 : Rat, (e1 ≠ 0 ∨ e2 ≠ 0) ∧ Q₁.val e1 e2 = 0 ∧ Q₂.val e1 e2 = 0) ↔
      (∃ p q : Rat, (p ≠ 0 ∨ q ≠ 0) ∧ ∃ α₁ β₁ α₂ β₂ : Rat, ∀ u v,
        Q₁.val u v = (p * u + q * v) * (α₁ * u + β₁ * v) ∧
          Q₂.val u v = (p * u + q * v) * (α₂ * u + β₂ * v)) := by
  constructor
  · rintro ⟨e1, e2, he, h1, h2⟩
    obtain ⟨a1, b1, f1⟩ := factor_of_root Q₁ e1 e2 he h1
    obtain ⟨a2, b2, f2⟩ := factor_of_root Q₂ e1 e2 he h2
    refine ⟨-e2, e1, by rcases he with h | h; exact Or.inr h; exact Or.inl (by grind),
      a1, b1, a2, b2, fun u v => ⟨?_, ?_⟩⟩
    · rw [f1]; grind
    · rw [f2]; grind
  · rintro ⟨p, q, hpq, a1, b1, a2, b2, hf⟩
    refine ⟨-q, p, by rcases hpq with h | h; exact Or.inr h; exact Or.inl (by grind), ?_, ?_⟩
    · rw [(hf _ _).1]; grind
    · rw [(hf _ _).2]; grind

/-! ## Contacts -/

/-- The contact of the root `e = (u, v)`: the boundary form at the same trace with its double
root at `e`. -/
def contact (Q : Form) (u v : Rat) : Form :=
  ⟨Q.t, -Q.t * (2 * u * v) / (u * u + v * v), -Q.t * (u * u - v * v) / (u * u + v * v)⟩

theorem norm_ne (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) : u * u + v * v ≠ 0 := by
  have a := sq_nn u; have b := sq_nn v
  rcases h with h | h
  · have := sq_pos u h; grind
  · have := sq_pos v h; grind

/-- `(2uv)² + (u² − v²)² = (u² + v²)²`. -/
theorem doubling (u v : Rat) :
    (2 * u * v) * (2 * u * v) + (u * u - v * v) * (u * u - v * v) =
      (u * u + v * v) * (u * u + v * v) := by grind

theorem contact_rank_one (Q : Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
    (contact Q u v).det = 0 := by
  have hN := norm_ne u v h
  simp only [det, contact]
  have hd := doubling u v
  generalize hN' : u * u + v * v = N at *
  grind

/-- The value of a form with Bloch part `(a, b)` and trace `t` at `(u, v)`. -/
theorem val_bloch (Q : Form) (u v : Rat) :
    Q.val u v = Q.t * (u * u + v * v) + Q.x * (2 * u * v) + Q.z * (u * u - v * v) := by
  simp only [val]; grind

theorem contact_root (Q : Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
    (contact Q u v).val u v = 0 := by
  have hN := norm_ne u v h
  rw [val_bloch]; simp only [contact]
  have hd := doubling u v
  generalize hN' : u * u + v * v = N at *
  grind

/-- The Bloch part of the contact, `p = −t n(e)/N`, written as `N p = −t n(e)`. -/
theorem contact_scaled (Q : Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
    (u * u + v * v) * (contact Q u v).x = -Q.t * (2 * u * v) ∧
      (u * u + v * v) * (contact Q u v).z = -Q.t * (u * u - v * v) := by
  have hN := norm_ne u v h
  simp only [contact]
  exact ⟨mdc _ _ hN, mdc _ _ hN⟩

/-- **Roots are contacts.** If `e` is a root of `Q` then `x p_x + z p_z = t²`. -/
theorem root_contact (Q : Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) (hr : Q.val u v = 0) :
    Q.x * (contact Q u v).x + Q.z * (contact Q u v).z = Q.t * Q.t := by
  have hN := norm_ne u v h
  obtain ⟨a, b⟩ := contact_scaled Q u v h
  rw [val_bloch] at hr
  generalize (contact Q u v).x = px at *
  generalize (contact Q u v).z = pz at *
  generalize hN' : u * u + v * v = N at *
  apply mlc _ _ _ hN
  have k : N * (Q.x * px + Q.z * pz) = Q.x * (N * px) + Q.z * (N * pz) := by grind
  rw [k, a, b]; grind

/-- **Roots are contacts**, both ways, at a level `t ≠ 0`. -/
theorem root_iff_contact (Q : Form) (ht : Q.t ≠ 0) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
    Q.val u v = 0 ↔ Q.x * (contact Q u v).x + Q.z * (contact Q u v).z = Q.t * Q.t := by
  refine ⟨root_contact Q u v h, fun e => ?_⟩
  have hN := norm_ne u v h
  obtain ⟨a, b⟩ := contact_scaled Q u v h
  rw [val_bloch]
  generalize (contact Q u v).x = px at *
  generalize (contact Q u v).z = pz at *
  generalize hN' : u * u + v * v = N at *
  have k : Q.x * (N * px) + Q.z * (N * pz) = N * (Q.t * Q.t) := by rw [← e]; grind
  rw [a, b] at k
  have : Q.t * (Q.t * N + Q.x * (2 * u * v) + Q.z * (u * u - v * v)) = Q.t * 0 := by grind
  exact mlc _ _ _ ht this

/-- The contact has the same trace and lies on the circle `p_x² + p_z² = t²`. -/
theorem contact_circle (Q : Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) :
    (contact Q u v).t = Q.t ∧
      (contact Q u v).x * (contact Q u v).x + (contact Q u v).z * (contact Q u v).z = Q.t * Q.t := by
  refine ⟨rfl, ?_⟩
  have := contact_rank_one Q u v h
  simp only [det] at this
  have ht : (contact Q u v).t = Q.t := rfl
  grind

/-- **Tangency.** `(x − p_x)p_x + (z − p_z)p_z = 0` at every root. -/
theorem tangency (Q : Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) (hr : Q.val u v = 0) :
    (Q.x - (contact Q u v).x) * (contact Q u v).x + (Q.z - (contact Q u v).z) * (contact Q u v).z
      = 0 := by
  have a := root_contact Q u v h hr
  have b := (contact_circle Q u v h).2
  grind

/-- **Tangency, in the trace pairing.** `tr((Q − C_e) C_e) = 0`. -/
theorem tangency_trace (Q : Form) (u v : Rat) (h : u ≠ 0 ∨ v ≠ 0) (hr : Q.val u v = 0) :
    pair ⟨Q.t - (contact Q u v).t, Q.x - (contact Q u v).x, Q.z - (contact Q u v).z⟩
      (contact Q u v) = 0 := by
  have := tangency Q u v h hr
  simp only [pair]
  have ht : (contact Q u v).t = Q.t := rfl
  rw [ht]; grind

/-- **A shared root at one level is a shared contact.** The contact depends only on the level
and the root. -/
theorem shared_root_shared_contact (Q₁ Q₂ : Form) (ht : Q₁.t = Q₂.t) (u v : Rat) :
    contact Q₁ u v = contact Q₂ u v := by
  simp only [contact, ht]

/-- **Distinct roots, distinct contacts.** For `t ≠ 0`, two roots give the same contact exactly
when they are the same point. -/
theorem contact_eq_iff (Q : Form) (ht : Q.t ≠ 0) (u v u' v' : Rat) (h : u ≠ 0 ∨ v ≠ 0)
    (h' : u' ≠ 0 ∨ v' ≠ 0) : contact Q u v = contact Q u' v' ↔ Same u v u' v' := by
  have hN := norm_ne u v h
  have hN' := norm_ne u' v' h'
  obtain ⟨a, b⟩ := contact_scaled Q u v h
  obtain ⟨a', b'⟩ := contact_scaled Q u' v' h'
  simp only [Same]
  constructor
  · intro e
    have ex : (contact Q u v).x = (contact Q u' v').x := by rw [e]
    have ez : (contact Q u v).z = (contact Q u' v').z := by rw [e]
    generalize (contact Q u v).x = px at *
    generalize (contact Q u v).z = pz at *
    generalize (contact Q u' v').x = px' at *
    generalize (contact Q u' v').z = pz' at *
    subst ex ez
    -- `n(e) N' = n(e') N` (after cancelling `t`), so `n·n' = N N'`, hence `2D² = 0`.
    have c1 : Q.t * ((2 * u * v) * (u' * u' + v' * v')) = Q.t * ((2 * u' * v') * (u * u + v * v)) := by
      grind
    have c2 : Q.t * ((u * u - v * v) * (u' * u' + v' * v')) =
        Q.t * ((u' * u' - v' * v') * (u * u + v * v)) := by grind
    have d1 := mlc _ _ _ ht c1
    have d2 := mlc _ _ _ ht c2
    have : 2 * ((u * v' - v * u') * (u * v' - v * u')) * (u * u + v * v) = 0 := by
      have k := doubling u' v'
      grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · have : (u * v' - v * u') * (u * v' - v * u') = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
    · exact absurd e hN
  · intro e
    simp only [contact, Form.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · rw [ddi _ _ _ _ hN hN']; grind
    · rw [ddi _ _ _ _ hN hN']; grind

/-! ## Coalescence -/

/-- Two vectors orthogonal to one nonzero vector of the plane are parallel. -/
theorem parallel_of_perp (d1 d2 a1 a2 b1 b2 : Rat) (hd : d1 ≠ 0 ∨ d2 ≠ 0)
    (ha : d1 * a1 + d2 * a2 = 0) (hb : d1 * b1 + d2 * b2 = 0) : a1 * b2 - a2 * b1 = 0 := by
  have e1 : d1 * (a1 * b2 - a2 * b1) = 0 := by grind
  have e2 : d2 * (a1 * b2 - a2 * b1) = 0 := by grind
  rcases hd with h | h
  · rcases Rat.mul_eq_zero.mp e1 with e | e; exact absurd e h; exact e
  · rcases Rat.mul_eq_zero.mp e2 with e | e; exact absurd e h; exact e

/-- **The two contacts are symmetric about the meridian of `(x, z)`.** -/
theorem contacts_sum (x z t p1 p2 q1 q2 : Rat)
    (c1 : p1 * p1 + p2 * p2 = t * t) (c2 : q1 * q1 + q2 * q2 = t * t)
    (d1 : x * p1 + z * p2 = t * t) (d2 : x * q1 + z * q2 = t * t) (hne : p1 ≠ q1 ∨ p2 ≠ q2) :
    (x * x + z * z) * (p1 + q1) = 2 * (t * t) * x ∧
      (x * x + z * z) * (p2 + q2) = 2 * (t * t) * z := by
  have hd : p1 - q1 ≠ 0 ∨ p2 - q2 ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (by grind)
    · exact Or.inr (by grind)
  have par := parallel_of_perp (p1 - q1) (p2 - q2) (p1 + q1) (p2 + q2) x z hd (by grind) (by grind)
  -- Lagrange: `r² w = (w·v) v + (w × v) Jv`.
  constructor <;> grind

theorem contacts_gap (x z t p1 p2 q1 q2 : Rat)
    (c1 : p1 * p1 + p2 * p2 = t * t) (c2 : q1 * q1 + q2 * q2 = t * t)
    (d1 : x * p1 + z * p2 = t * t) (d2 : x * q1 + z * q2 = t * t) (hne : p1 ≠ q1 ∨ p2 ≠ q2) :
    (x * x + z * z) * ((p1 - q1) * (p1 - q1) + (p2 - q2) * (p2 - q2)) =
      4 * (t * t) * (x * x + z * z - t * t) := by
  obtain ⟨s1, s2⟩ := contacts_sum x z t p1 p2 q1 q2 c1 c2 d1 d2 hne
  -- `|p − q|² = 2|p|² + 2|q|² − |p + q|²` and `r⁴ |p + q|² = 4t⁴ r²`.
  have e : (x * x + z * z) * ((p1 - q1) * (p1 - q1) + (p2 - q2) * (p2 - q2)) =
      (x * x + z * z) * (4 * (t * t)) -
        (x * x + z * z) * ((p1 + q1) * (p1 + q1) + (p2 + q2) * (p2 + q2)) := by grind
  have f : (x * x + z * z) * ((x * x + z * z) * ((p1 + q1) * (p1 + q1) + (p2 + q2) * (p2 + q2))) =
      (x * x + z * z) * (4 * (t * t) * (t * t)) := by
    have : (x * x + z * z) * ((x * x + z * z) * ((p1 + q1) * (p1 + q1) + (p2 + q2) * (p2 + q2))) =
        ((x * x + z * z) * (p1 + q1)) * ((x * x + z * z) * (p1 + q1)) +
          ((x * x + z * z) * (p2 + q2)) * ((x * x + z * z) * (p2 + q2)) := by grind
    rw [this, s1, s2]; grind
  by_cases hr : x * x + z * z = 0
  · have hx : x = 0 := by
      have := sq_nn x; have := sq_nn z
      have : x * x = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
    have hz : z = 0 := by
      have := sq_nn x; have := sq_nn z
      have : z * z = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
    subst hx hz
    have : t * t = 0 := by grind
    rw [hr, this]; grind
  · have g := mlc _ _ _ hr f
    rw [e, g]; grind

/-! ## The largest removable share of the invariant state -/

/-- **`h_max = 1 − r`.** For `0 ≤ r`, `r² = x² + z²`, `0 ≤ h`: `ρ − hω` is positive semidefinite
exactly when `h ≤ 1 − r`. -/
theorem remainder_psd_iff (x z h r : Rat) (hr : 0 ≤ r) (hrr : r * r = x * x + z * z) :
    (remainder x z h).PSD ↔ h ≤ 1 - r := by
  rw [psd_iff]
  simp only [remainder, det]
  constructor
  · rintro ⟨ht, hdet⟩
    refine Classical.byContradiction fun hn => ?_
    have a : 0 ≤ 1 - h := by grind
    have k3 := mul_pos' (r - (1 - h)) r (by grind) (by grind)
    have k4 := Rat.mul_nonneg (show 0 ≤ r - (1 - h) by grind) a
    grind
  · intro hh
    have a : 0 ≤ 1 - h := by grind
    have k1 := Rat.mul_nonneg (show 0 ≤ (1 - h) - r by grind) a
    have k2 := Rat.mul_nonneg (show 0 ≤ (1 - h) - r by grind) hr
    refine ⟨by grind, by grind⟩

theorem remainder_at_max (x z r : Rat) (hrr : r * r = x * x + z * z) :
    (remainder x z (1 - r)).det = 0 := by
  have := four_det_remainder x z (1 - r)
  grind

/-- **The decomposition `ρ = hω + (1 − h)σ`.** For `h < 1`, `σ = D/(1 − h)` has trace one (its
`t` is `1/2`) and is positive semidefinite exactly when `D` is. -/
theorem decomposition (x z h : Rat) (hh : h < 1) :
    let σ : Form := ⟨1 / 2, x / 2 / (1 - h), z / 2 / (1 - h)⟩
    (∀ u v, (remainder x z h).val u v = (1 - h) * σ.val u v) ∧
      (σ.PSD ↔ (remainder x z h).PSD) := by
  intro σ
  have hne : (1 - h) ≠ 0 := by grind
  have key : ∀ u v, (remainder x z h).val u v = (1 - h) * σ.val u v := by
    intro u v
    simp only [val, remainder, σ]
    have a : (1 - h) * (x / 2 / (1 - h)) = x / 2 := mdc _ _ hne
    have b : (1 - h) * (z / 2 / (1 - h)) = z / 2 := mdc _ _ hne
    grind
  refine ⟨key, ⟨fun h1 u v => ?_, fun h1 u v => ?_⟩⟩
  · rw [key]; exact Rat.mul_nonneg (by grind) (h1 u v)
  · have := h1 u v
    rw [key] at this
    refine Classical.byContradiction fun hn => ?_
    have := mul_pos' (1 - h) (-σ.val u v) (by grind) (by grind)
    grind

end ObeliskV6.Forms.BinaryForm
