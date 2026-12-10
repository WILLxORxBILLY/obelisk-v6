import ObeliskV6.Forms.BoundaryResponse
import ObeliskV6.Bridges.Information.OneBit
import ObeliskV6.Bridges.DualityResponse

/-!
# Join: the bit of the two lifts, and the modular group from two boundary flows

Lean core only.

**1. One bit from the double cover of the projective exterior.** An exterior element `A` and `−A`
are the same point of the projective exterior and have the same two ports (`lifts_same_ports`),
but they order them oppositely: `A` has eigenvalue `+[P,Q]/2` on `P` and `−[P,Q]/2` on `Q`, `−A` the
reverse (`lifts_order_ports`). So the ordered pairs of ports cover the projective exterior twice,
the two lifts exchanging the labels. `lifts_same_response`: both lifts give the same response
(harmonic conjugation sees the unordered pair only). An exchange-symmetric choice between the lifts
is the law `½ · lift + ½ · other`, whose collision probability is exactly `½` (`lift_law_one_bit`,
from `OneBit.two_point_attains`): exactly one bit, the threshold of `OneBit.one_bit`, where its
conclusion can fail (`OneBit.one_bit_sharp`). In the frame `{0, ∞}` the exchange of the two labels is
`x ↦ 1/x`, acting on multipliers by `u ↦ u⁻¹`; its fixed multipliers are exactly `±1`
(`OneBit.self_inverse`), and `−1` is the harmonic one, cross-ratio `−1`: the bit of the lifts and the
harmonic response meet at the one point the exchange fixes (`exchange_fixes_harmonic`).

**2. Three ports give the modular group.** `T = I + N₁` and `U = I + N₂`, with `N₁`, `N₂` boundary
elements (square zero), are the parabolic maps of the three directions `∞, 0, 1`.
`generate_SL2Z`: **every integer matrix of determinant 1 is a product of `T`, `U` and their
inverses** (the Euclidean algorithm on the first column). `S_is_dual`: `S = T U⁻¹ T` is the inverse
of `Bridges.DualityResponse`'s interior generator `XZ`: the duality `S` of `SL(2, ℤ)` is the
interior element `J`. Harmonic reflections from `{0, 1, ∞}` give `−1, 2, 1/2`
(`BoundaryResponse.farey_reflections`), the first steps of the Farey tessellation, whose
orientation-preserving symmetries are `PSL(2, ℤ)` (cited, not proved here).
-/
namespace ObeliskV6.Bridges.ModularCover

open ObeliskV6.Forms.HarmonicQuadruple (M2 bracket)
open ObeliskV6.Forms.PortCrossRatio (portElt)
open ObeliskV6.Forms.HarmonicResponse (respond portElt_eigen)

/-! ## 1. The two lifts -/

def negT (A : ObeliskV6.Forms.Traceless.Traceless) : ObeliskV6.Forms.Traceless.Traceless :=
  ⟨-A.a, -A.b, -A.c⟩

theorem lifts_same_ports (P Q : Rat × Rat) (u w : Rat) :
    (negT (portElt P Q)).fixPoly u w = 0 ↔ (portElt P Q).fixPoly u w = 0 := by
  simp only [negT, ObeliskV6.Forms.Traceless.Traceless.fixPoly]
  constructor <;> intro h <;> grind

theorem lifts_order_ports (P Q : Rat × Rat) :
    (negT (portElt P Q)).app P.1 P.2 = (-(bracket P Q / 2) * P.1, -(bracket P Q / 2) * P.2) ∧
      (negT (portElt P Q)).app Q.1 Q.2 = (bracket P Q / 2 * Q.1, bracket P Q / 2 * Q.2) := by
  obtain ⟨h1, h2⟩ := portElt_eigen P Q
  simp only [negT, ObeliskV6.Forms.Traceless.Traceless.app, Prod.mk.injEq] at h1 h2 ⊢
  obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

theorem lifts_same_response (P Q R : Rat × Rat) :
    (negT (portElt P Q)).app R.1 R.2 = (-(respond P Q R).1, -(respond P Q R).2) ∧
      respond Q P R = respond P Q R := by
  refine ⟨?_, by simp only [respond]; rw [ObeliskV6.Forms.PortCrossRatio.portElt_symm]⟩
  simp only [negT, respond, ObeliskV6.Forms.Traceless.Traceless.app, Prod.mk.injEq]
  constructor <;> grind

/-- **An even choice between the two lifts has collision probability `½`: one bit.** -/
theorem lift_law_one_bit :
    ObeliskV6.Bridges.Information.OneBit.lsum [-1, 1]
        (fun u => (if u = -1 then (1 / 2 : Rat) else 1 - 1 / 2) *
          (if u = -1 then (1 / 2 : Rat) else 1 - 1 / 2)) = 1 / 2 := by
  rw [ObeliskV6.Bridges.Information.OneBit.two_point_attains]; grind

/-- The exchange `u ↦ u⁻¹` fixes exactly `±1`, and `−1` is the harmonic response. -/
theorem exchange_fixes_harmonic (u : Rat) (h0 : u ≠ 0) (h : u = u⁻¹) :
    (u = 1 ∨ u = -1) ∧ ((-1 : Rat) = (-1 : Rat)⁻¹) :=
  ⟨ObeliskV6.Bridges.Information.OneBit.self_inverse h0 h, by grind⟩

/-! ## 2. The modular group -/

def T : M2 Int := ⟨1, 1, 0, 1⟩
def Ti : M2 Int := ⟨1, -1, 0, 1⟩
def U : M2 Int := ⟨1, 0, 1, 1⟩
def Ui : M2 Int := ⟨1, 0, -1, 1⟩

/-- The products of `T`, `U` and their inverses. -/
inductive Gen : M2 Int → Prop
  | one : Gen M2.one
  | t (M : M2 Int) : Gen M → Gen (T.mul M)
  | ti (M : M2 Int) : Gen M → Gen (Ti.mul M)
  | u (M : M2 Int) : Gen M → Gen (U.mul M)
  | ui (M : M2 Int) : Gen M → Gen (Ui.mul M)

def detI (M : M2 Int) : Int := M.a * M.d - M.b * M.c

theorem T_Ti (M : M2 Int) : Ti.mul (T.mul M) = M := by
  obtain ⟨a, b, c, d⟩ := M; simp only [T, Ti, M2.mul, M2.mk.injEq]; omega
theorem Ti_T (M : M2 Int) : T.mul (Ti.mul M) = M := by
  obtain ⟨a, b, c, d⟩ := M; simp only [T, Ti, M2.mul, M2.mk.injEq]; omega
theorem U_Ui (M : M2 Int) : Ui.mul (U.mul M) = M := by
  obtain ⟨a, b, c, d⟩ := M; simp only [U, Ui, M2.mul, M2.mk.injEq]; omega
theorem Ui_U (M : M2 Int) : U.mul (Ui.mul M) = M := by
  obtain ⟨a, b, c, d⟩ := M; simp only [U, Ui, M2.mul, M2.mk.injEq]; omega

/-- `Gen` is closed under multiplying on the right by a generated matrix is not needed; what is
used: if `T M`, `T⁻¹ M`, `U M` or `U⁻¹ M` is generated, so is `M`. -/
theorem gen_of_T (M : M2 Int) (h : Gen (T.mul M)) : Gen M := by rw [← T_Ti M]; exact Gen.ti _ h
theorem gen_of_Ti (M : M2 Int) (h : Gen (Ti.mul M)) : Gen M := by rw [← Ti_T M]; exact Gen.t _ h
theorem gen_of_U (M : M2 Int) (h : Gen (U.mul M)) : Gen M := by rw [← U_Ui M]; exact Gen.ui _ h
theorem gen_of_Ui (M : M2 Int) (h : Gen (Ui.mul M)) : Gen M := by rw [← Ui_U M]; exact Gen.u _ h

theorem unit_int {a d : Int} (h : a * d = 1) : a = 1 ∨ a = -1 := by
  have h2 : a.natAbs * d.natAbs = 1 := by rw [← Int.natAbs_mul, h]; rfl
  have : a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h2
  omega

/-- `[[1, k], [0, 1]]` is generated. -/
theorem gen_Tpow (k : Int) : Gen ⟨1, k, 0, 1⟩ := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · induction n with
    | zero => exact Gen.one
    | succ m ih =>
      have := Gen.t _ ih
      simp only [T, M2.mul] at this
      have e : (⟨1 * 1 + 1 * 0, 1 * (m : Int) + 1 * 1, 0 * 1 + 1 * 0, 0 * (m : Int) + 1 * 1⟩ : M2 Int) =
          ⟨1, ((m + 1 : Nat) : Int), 0, 1⟩ := by simp only [M2.mk.injEq]; omega
      rw [e] at this; exact this
  · induction n with
    | zero => exact Gen.one
    | succ m ih =>
      have := Gen.ti _ ih
      simp only [Ti, M2.mul] at this
      have e : (⟨1 * 1 + -1 * 0, 1 * -(m : Int) + -1 * 1, 0 * 1 + 1 * 0, 0 * -(m : Int) + 1 * 1⟩ : M2 Int) =
          ⟨1, -((m + 1 : Nat) : Int), 0, 1⟩ := by simp only [M2.mk.injEq]; omega
      rw [e] at this; exact this

/-- `−I = (T U⁻¹ T)²` is generated, and so is `[[−1, k], [0, −1]]`. -/
theorem gen_negTpow (k : Int) : Gen ⟨-1, k, 0, -1⟩ := by
  -- `[[−1, k], [0, −1]] = (T U⁻¹ T)(T U⁻¹ T) [[1, −k], [0, 1]]`.
  have h := gen_Tpow (-k)
  have h1 := Gen.t _ (Gen.ui _ (Gen.t _ (Gen.t _ (Gen.ui _ (Gen.t _ h)))))
  have e : T.mul (Ui.mul (T.mul (T.mul (Ui.mul (T.mul ⟨1, -k, 0, 1⟩))))) = ⟨-1, k, 0, -1⟩ := by
    simp only [T, Ui, M2.mul, M2.mk.injEq]; omega
  rw [e] at h1; exact h1

/-- **`T` and `U` generate `SL(2, ℤ)`.** -/
theorem generate_SL2Z (M : M2 Int) (hM : detI M = 1) : Gen M := by
  -- Strong induction on `|a| + |c|`.
  suffices ∀ n : Nat, ∀ M : M2 Int, detI M = 1 → M.a.natAbs + M.c.natAbs ≤ n → Gen M from
    this _ M hM (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro M hM hn
    have ha : M.a = 0 := by omega
    have hc : M.c = 0 := by omega
    simp only [detI, ha, hc] at hM; omega
  | succ n ih =>
    intro M hM hn
    obtain ⟨a, b, c, d⟩ := M
    simp only [detI] at hM
    simp only at hn
    by_cases hc : c = 0
    · subst hc
      have : a * d = 1 := by omega
      rcases unit_int this with ha | ha
      · subst ha
        have hd : d = 1 := by omega
        subst hd; exact gen_Tpow b
      · subst ha
        have hd : d = -1 := by omega
        subst hd; exact gen_negTpow b
    · by_cases ha : a = 0
      · subst ha
        apply gen_of_T
        apply gen_of_Ui
        rcases unit_int (show c * (-b) = 1 by grind) with h | h
        · subst h
          have hb : b = -1 := by omega
          subst hb
          have e : Ui.mul (T.mul ⟨0, -1, 1, d⟩) = ⟨1, d - 1, 0, 1⟩ := by
            simp only [T, Ui, M2.mul, M2.mk.injEq]; omega
          rw [e]; exact gen_Tpow _
        · subst h
          have hb : b = 1 := by omega
          subst hb
          have e : Ui.mul (T.mul ⟨0, 1, -1, d⟩) = ⟨-1, 1 + d, 0, -1⟩ := by
            simp only [T, Ui, M2.mul, M2.mk.injEq]; omega
          rw [e]; exact gen_negTpow _
      · -- Both nonzero: one Euclidean step lowers `|a| + |c|`.
        by_cases hle : c.natAbs ≤ a.natAbs
        · by_cases hs : (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0)
          · apply gen_of_Ti
            apply ih
            · simp only [detI, Ti, M2.mul]; grind
            · simp only [Ti, M2.mul]; omega
          · apply gen_of_T
            apply ih
            · simp only [detI, T, M2.mul]; grind
            · simp only [T, M2.mul]; omega
        · by_cases hs : (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0)
          · apply gen_of_Ui
            apply ih
            · simp only [detI, Ui, M2.mul]; grind
            · simp only [Ui, M2.mul]; omega
          · apply gen_of_U
            apply ih
            · simp only [detI, U, M2.mul]; grind
            · simp only [U, M2.mul]; omega

/-- **`S = T U⁻¹ T` is the inverse of the interior generator `XZ`.** -/
theorem S_is_dual :
    (T.mul Ui).mul T = ⟨0, 1, -1, 0⟩ ∧
      ((T.mul Ui).mul T).mul ObeliskV6.Bridges.DualityResponse.mXZ = M2.one := by decide

end ObeliskV6.Bridges.ModularCover
