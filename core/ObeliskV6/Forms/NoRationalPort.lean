import ObeliskV6.Forms.BinaryForm

/-!
# Over the rationals an exterior element can have no port

Lean core only. The main theorem's count of ports (two for an exterior element, one on the
boundary, none inside, every direction at `A`) needs, for the exterior, that `−det` be a square in
the ground field (`Traceless.exterior_two_ports` assumes `A.sq = s²`); over `ℝ` every exterior
element has two. Over `ℚ` this fails, and this module gives the witness.

* `three_dvd_sq`, `no_sqrt3`: `a² = 3b²` has only `b = 0` in integers (descent).
* `remainder_exterior`: the cell `(r, h) = (1, 1/2)` read with `(x, z) = (1, 0)` has remainder
  `D = ⟨1/4, 1/2, 0⟩` with `det D = −3/16`: an exterior element.
* `no_rational_port`: its value `(u² + 4uw + w²)/4` vanishes at no nonzero rational direction:
  this exterior element has no rational port.
-/
namespace ObeliskV6.Forms.NoRationalPort

open ObeliskV6.Forms.BinaryForm

theorem three_dvd_sq (a : Int) (h : 3 ∣ a * a) : 3 ∣ a := by
  have e : a = a % 3 + 3 * (a / 3) := by omega
  have hr : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  obtain ⟨m, hm⟩ := h
  generalize a % 3 = r at e hr
  generalize a / 3 = k at e
  subst e
  rcases hr with rfl | rfl | rfl
  · exact ⟨k, by omega⟩
  · have : (0 + 3 * k) * (0 + 3 * k) = 3 * (3 * k * k) := by grind
    exfalso
    have : (1 + 3 * k) * (1 + 3 * k) = 3 * (3 * k * k + 2 * k) + 1 := by grind
    omega
  · exfalso
    have : (2 + 3 * k) * (2 + 3 * k) = 3 * (3 * k * k + 4 * k + 1) + 1 := by grind
    omega

/-- `a² = 3b²` has only the zero solution in integers (descent). -/
theorem no_sqrt3 (a b : Int) (h : a * a = 3 * (b * b)) : b = 0 := by
  obtain ⟨a', ha⟩ := three_dvd_sq a ⟨b * b, h⟩
  subst ha
  have h2 : b * b = 3 * (a' * a') := by grind
  obtain ⟨b', hb'⟩ := three_dvd_sq b ⟨a' * a', h2⟩
  subst hb'
  have h3 : a' * a' = 3 * (b' * b') := by grind
  by_cases z : b' = 0
  · subst z; simp
  · exact absurd (no_sqrt3 a' b' h3) z
termination_by b.natAbs
decreasing_by
  have e : b.natAbs = 3 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
  have : 0 < b'.natAbs := Int.natAbs_pos.mpr z
  omega

/-- **An exterior element with no rational port.** The cell `(r, h) = (1, 1/2)` read with
`(x, z) = (1, 0)` has remainder `D = ⟨1/4, 1/2, 0⟩` (exterior: `det D = −3/16`); its value
`(u² + 4uw + w²)/4` vanishes at no nonzero rational direction. -/
theorem no_rational_port (u w : Rat) (h : (remainder 1 0 (1 / 2)).val u w = 0) : u = 0 ∧ w = 0 := by
  simp only [remainder, Form.val] at h
  have h' : (u + 2 * w) * (u + 2 * w) = 3 * (w * w) := by grind
  -- clear denominators: u + 2w = n/d, w = m/e
  by_cases hw : w = 0
  · subst hw; refine ⟨?_, rfl⟩
    have : u * u = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with z | z <;> exact z
  · exfalso
    have hq2 : (u + 2 * w) / w * ((u + 2 * w) / w) = 3 := by grind
    generalize (u + 2 * w) / w = q at hq2
    have hself : q = (q.num : Rat) / (q.den : Rat) := by
      rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have hd : (q.den : Rat) ≠ 0 := by
      have := q.den_nz
      intro e; apply this; exact_mod_cast e
    rw [hself] at hq2
    have hR : (q.num : Rat) * q.num = 3 * ((q.den : Rat) * q.den) := by grind
    have hZ : q.num * q.num = 3 * ((q.den : Int) * q.den) := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      have : ((3 : Int) : Rat) = 3 := rfl
      rw [this]; exact hR
    have := no_sqrt3 _ _ hZ
    have := q.den_nz
    omega

theorem remainder_exterior : (remainder 1 0 (1 / 2)).det = -3 / 16 := by
  simp only [remainder, Form.det]; grind

end ObeliskV6.Forms.NoRationalPort
