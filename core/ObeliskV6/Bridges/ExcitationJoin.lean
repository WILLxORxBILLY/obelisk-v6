import Obelisk.SharedPorts
import ObeliskV6.Forms.PortCrossRatio

/-!
# Join: an excitation is a port element, its cross is the commutator, and linking is a negative
# cross-ratio

Lean core only. Rational arithmetic. Joins the invariants-side `Obelisk.ExteriorField`,
`Obelisk.Distinctions` and `Obelisk.SharedPorts` (ports, brackets, excitations, the cross of two
excitations) to the matrix-side `ObeliskV6.Forms.Traceless`, `Forms.SharedPort` and
`Forms.PortCrossRatio`. No choice is added: a port `(u, v)` is the pair `(u, v)`.

**One object, two dresses.**
* `bracket_agree`: `ExteriorField.bracket` is `HarmonicQuadruple.bracket`.
* `form_agree`: the form of the excitation `(p, q)` is the fixed-direction quadratic of
  `portElt p q`. An excitation is the traceless element whose fixed directions are its two ports.
* `norm_agree`: `4ac − h² = −4 sq (portElt p q)`.
* `cross_agree`: the cross of two excitations is `−2` times the fixed-direction quadratic of the
  commutator `[portElt p q, portElt r s]`.
* `sq_comm_eq_resultant`: **`sq [A, B]` is the resultant `[r p][s p][r q][s q]`.** So the
  trichotomy of `SharedPorts` is the sign of the square of the commutator
  (`trichotomy_agree`): shared port ⟺ `[A, B]² = 0`, linked ⟺ `[A, B]` interior,
  neither ⟺ `[A, B]` exterior. `distinctions_agree`: the two pairs of distinctions are linked,
  and their commutator is interior (`PortCrossRatio.comm_XZ`).

**Linking is a negative cross-ratio.**
* `resultant_crossRatio`: `resultant = χ · ([p s][q r])²`, `χ` the cross-ratio of the four ports.
* `commutator_trichotomy`: for two exterior elements with no shared port, `[A, B]` is interior
  exactly when `χ < 0` and exterior exactly when `χ > 0`.
* `interleave_iff`: for ports `(p, 1), (q, 1), (r, 1), (s, 1)` on the affine line, `χ < 0`
  exactly when one of `r`, `s` lies strictly between `p` and `q` and the other does not: the two
  pairs interleave.
-/
namespace ObeliskV6.Bridges.ExcitationJoin

open Obelisk.ExteriorField Obelisk.SharedPorts
open ObeliskV6.Forms.HarmonicQuadruple renaming bracket → hbr
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Traceless.Traceless
open ObeliskV6.Forms.PortCrossRatio

/-- A port as a pair. -/
def pr (p : Port Rat) : Rat × Rat := (p.u, p.v)

/-- The port element of an excitation. -/
def elt (E : Excitation Rat) : Traceless := portElt (pr E.p) (pr E.q)

theorem bracket_agree (p q : Port Rat) :
    Obelisk.ExteriorField.bracket p q = hbr (pr p) (pr q) := by
  simp only [Obelisk.ExteriorField.bracket, hbr, pr]

theorem form_agree (E : Excitation Rat) (w : Port Rat) :
    form E w = (elt E).fixPoly w.u w.v := by
  rw [elt, fixPoly_portElt]; simp only [form, Obelisk.ExteriorField.bracket, hbr, pr]

theorem norm_agree (E : Excitation Rat) : norm E = -4 * (elt E).sq := by
  rw [norm_eq, elt, sq_portElt]; simp only [Obelisk.ExteriorField.bracket, hbr, pr]; grind

/-- **The cross is the commutator.** -/
theorem cross_agree (E F : Excitation Rat) (w : Port Rat) :
    cross E F w = -2 * (comm (elt E) (elt F)).fixPoly w.u w.v := by
  simp only [cross, elt, portElt, comm, fixPoly, Obelisk.ExteriorField.bracket, pr]; grind

/-- **The square of the commutator is the resultant.** -/
theorem sq_comm_eq_resultant (E F : Excitation Rat) :
    (comm (elt E) (elt F)).sq = resultant E F := by
  simp only [resultant, form, elt, portElt, comm, Traceless.sq, Obelisk.ExteriorField.bracket, pr]
  grind

theorem trichotomy_agree (E F : Excitation Rat) :
    (Shares E F ↔ (comm (elt E) (elt F)).sq = 0) ∧
      (Linked E F ↔ (comm (elt E) (elt F)).sq < 0) ∧
      (0 < resultant E F ↔ 0 < (comm (elt E) (elt F)).sq) := by
  rw [sq_comm_eq_resultant, shares_iff]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem distinctions_agree :
    Linked (Obelisk.Distinctions.isPair : Excitation Rat) Obelisk.Distinctions.bothPair ∧
      (comm (elt Obelisk.Distinctions.isPair) (elt Obelisk.Distinctions.bothPair)).sq < 0 ∧
      (comm Xt Zt).sq < 0 := by
  refine ⟨distinctions_linked, (trichotomy_agree _ _).2.1.mp distinctions_linked, ?_⟩
  rw [comm_XZ.2.1]; decide

/-! ## Linking is a negative cross-ratio -/

theorem resultant_crossRatio (P Q R S : Rat × Rat) (hd : hbr P S * hbr Q R ≠ 0) :
    resultant ⟨⟨P.1, P.2⟩, ⟨Q.1, Q.2⟩⟩ ⟨⟨R.1, R.2⟩, ⟨S.1, S.2⟩⟩ =
      crossRatio P Q R S * ((hbr P S * hbr Q R) * (hbr P S * hbr Q R)) := by
  simp only [resultant, form, crossRatio, Obelisk.ExteriorField.bracket]
  generalize hD : hbr P S * hbr Q R = D at *
  have : hbr P R * hbr Q S / D * (D * D) = hbr P R * hbr Q S * D := by grind
  rw [this, ← hD]; simp only [hbr]; grind

/-- For `D ≠ 0`, `x · D²` has the sign of `x`. -/
theorem sign_mul_sq (x D : Rat) (hD : D ≠ 0) : (x * (D * D) < 0 ↔ x < 0) ∧ (0 < x * (D * D) ↔ 0 < x) := by
  have hp := ObeliskV6.Forms.BinaryForm.sq_pos D hD
  constructor
  · constructor
    · intro h; refine Classical.byContradiction fun hn => ?_
      have := Rat.mul_nonneg (show 0 ≤ x by grind) (Rat.le_of_lt hp); grind
    · intro h; have := ObeliskV6.Forms.BinaryForm.mul_pos' (-x) (D * D) (by grind) hp; grind
  · constructor
    · intro h; refine Classical.byContradiction fun hn => ?_
      have := Rat.mul_nonneg (show 0 ≤ -x by grind) (Rat.le_of_lt hp); grind
    · intro h; exact ObeliskV6.Forms.BinaryForm.mul_pos' x (D * D) h hp

/-- **The commutator's field is the sign of the cross-ratio.** For `A = portElt P Q`,
`B = portElt R S` with no shared port: `[A, B]` is interior exactly when `χ < 0`, exterior exactly
when `χ > 0`. -/
theorem commutator_trichotomy (P Q R S : Rat × Rat) (hd : hbr P S * hbr Q R ≠ 0) :
    ((comm (portElt P Q) (portElt R S)).sq < 0 ↔ crossRatio P Q R S < 0) ∧
      (0 < (comm (portElt P Q) (portElt R S)).sq ↔ 0 < crossRatio P Q R S) := by
  have e := sq_comm_eq_resultant ⟨⟨P.1, P.2⟩, ⟨Q.1, Q.2⟩⟩ ⟨⟨R.1, R.2⟩, ⟨S.1, S.2⟩⟩
  simp only [elt, pr] at e
  rw [e, resultant_crossRatio P Q R S hd]
  exact sign_mul_sq _ _ hd

/-- `a b < 0` exactly when `a`, `b` have opposite strict signs. -/
theorem mul_neg_iff (a b : Rat) : a * b < 0 ↔ (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0) := by
  constructor
  · intro h
    have ha0 : a ≠ 0 := by intro e; subst e; grind
    have hb0 : b ≠ 0 := by intro e; subst e; grind
    by_cases ha : a < 0
    · by_cases hb : b < 0
      · have := ObeliskV6.Forms.BinaryForm.mul_pos' (-a) (-b) (by grind) (by grind); grind
      · exact Or.inl ⟨ha, by grind⟩
    · by_cases hb : b < 0
      · exact Or.inr ⟨by grind, hb⟩
      · have := ObeliskV6.Forms.BinaryForm.mul_pos' a b (by grind) (by grind); grind
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have := ObeliskV6.Forms.BinaryForm.mul_pos' (-a) b (by grind) hb; grind
    · have := ObeliskV6.Forms.BinaryForm.mul_pos' a (-b) ha (by grind); grind

/-- `x` lies strictly between `p` and `q` (`p < q`) exactly when `(p − x)(q − x) < 0`. -/
theorem between_iff (p q x : Rat) (hpq : p < q) : (p - x) * (q - x) < 0 ↔ (p < x ∧ x < q) := by
  rw [mul_neg_iff]; constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by grind, by grind⟩
    · exfalso; grind
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨by grind, by grind⟩

/-- **Linked is interleaved.** On the affine line, with `p < q` and `r, s` distinct from `p, q`:
`χ < 0` exactly when one of `r`, `s` is strictly between `p` and `q` and the other is not. -/
theorem interleave_iff (p q r s : Rat) (hpq : p < q) (hr1 : r ≠ p) (hr2 : r ≠ q)
    (hs1 : s ≠ p) (hs2 : s ≠ q) :
    crossRatio (p, 1) (q, 1) (r, 1) (s, 1) < 0 ↔
      ((p < r ∧ r < q) ∧ ¬ (p < s ∧ s < q)) ∨ (¬ (p < r ∧ r < q) ∧ (p < s ∧ s < q)) := by
  have hd : hbr (p, 1) (s, 1) * hbr (q, 1) (r, 1) ≠ 0 := by
    simp only [hbr]; intro e
    rcases Rat.mul_eq_zero.mp e with e | e <;> grind
  -- `χ · D² = (p − r)(q − r) · (p − s)(q − s)`.
  have key : crossRatio (p, 1) (q, 1) (r, 1) (s, 1) < 0 ↔ ((p - r) * (q - r)) * ((p - s) * (q - s)) < 0 := by
    have := (sign_mul_sq (crossRatio (p, 1) (q, 1) (r, 1) (s, 1)) _ hd).1
    rw [← this]
    have e : crossRatio (p, 1) (q, 1) (r, 1) (s, 1) *
        ((hbr (p, 1) (s, 1) * hbr (q, 1) (r, 1)) * (hbr (p, 1) (s, 1) * hbr (q, 1) (r, 1))) =
        ((p - r) * (q - r)) * ((p - s) * (q - s)) := by
      generalize hD : hbr (p, 1) (s, 1) * hbr (q, 1) (r, 1) = D at *
      simp only [crossRatio]; rw [hD]
      have : hbr (p, 1) (r, 1) * hbr (q, 1) (s, 1) / D * (D * D) =
          hbr (p, 1) (r, 1) * hbr (q, 1) (s, 1) * D := by grind
      rw [this, ← hD]; simp only [hbr]; grind
    rw [e]
  rw [key, mul_neg_iff, ← between_iff p q r hpq, ← between_iff p q s hpq]
  have nr : (p - r) * (q - r) ≠ 0 := by
    intro e; rcases Rat.mul_eq_zero.mp e with e | e <;> grind
  have ns : (p - s) * (q - s) ≠ 0 := by
    intro e; rcases Rat.mul_eq_zero.mp e with e | e <;> grind
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, by grind⟩
    · exact Or.inr ⟨by grind, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, by grind⟩
    · exact Or.inr ⟨by grind, h2⟩

end ObeliskV6.Bridges.ExcitationJoin
