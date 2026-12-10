import ObeliskV6.Analysis.Substrate.PairingMirrors

/-!
# The angle between the two pairing mirrors is not a rational angle

Follows `PairingMirrors`. For a line with two fusion channels and `d² = 2 + 2cos(2π/n)`, the
cosine of the angle between the two pairing mirrors is `−c/(1 + c)`, `c = cos(2π/n)`.

Proved
- `cos_rational_angle_ne`: for every `n ≥ 5` other than 6 and 10, and all naturals `a`, `b > 0`,
  `cos(πa/b)(1 + c) + c ≠ 0`. So that cosine is not the cosine of any rational multiple of `π`.

How. If it were, an integer polynomial would vanish at the root of unity `ζ = exp(2πi/(2bn))`.
It then vanishes at `ζ^g` for every `g` coprime to `2bn`
(`IsPrimitiveRoot.minpoly_eq_pow_coprime`). Choose `g` congruent modulo `n` to the `j` of
`exists_coprime_between`. At `ζ^g` the relation would need a cosine larger than 1.

Still to write: the two levels `n = 6, 10` (`k = 4, 8`), where the cosine of the double angle is
`−7/9` and `−3/5`; and the statement in terms of `pairRotation`: its powers are never the identity.
-/

namespace Obelisk.Substrate

open Polynomial Real

noncomputable section

private theorem key_alg (a a' b b' : ℂ) (ha : a * a' = 1) (hb : b * b' = 1) :
    (b ^ 2 + 1) * (a ^ 2 + 2 * a + 1) + 2 * b * (a ^ 2 + 1) =
      a * b * ((b + b') * (2 + a + a') + 2 * (a + a')) := by
  linear_combination (-(a * (2 + a + a'))) * hb - (b ^ 2 + 2 * b + 1) * ha

private theorem exp_pow_cos (φ : ℝ) (m : ℕ) :
    Complex.exp (φ * Complex.I) ^ m + Complex.exp (-((m * φ : ℝ) : ℂ) * Complex.I) =
      2 * ((Real.cos (m * φ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem exp_pow_mul_inv (φ : ℝ) (m : ℕ) :
    Complex.exp (φ * Complex.I) ^ m * Complex.exp (-((m * φ : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  have h : (m : ℂ) * ((φ : ℂ) * Complex.I) + -((m * φ : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [h, Complex.exp_zero]

/-- The value of the polynomial of the relation at a point of the unit circle. -/
private theorem unit_eval (φ : ℝ) (A B : ℕ) :
    (Complex.exp (φ * Complex.I) ^ (2 * B) + 1) *
        (Complex.exp (φ * Complex.I) ^ (2 * A) + 2 * Complex.exp (φ * Complex.I) ^ A + 1) +
      2 * Complex.exp (φ * Complex.I) ^ B * (Complex.exp (φ * Complex.I) ^ (2 * A) + 1) =
      4 * (Complex.exp (φ * Complex.I) ^ A * Complex.exp (φ * Complex.I) ^ B) *
        ((Real.cos (B * φ) * (1 + Real.cos (A * φ)) + Real.cos (A * φ) : ℝ) : ℂ) := by
  have hA := exp_pow_cos φ A
  have hB := exp_pow_cos φ B
  have key := key_alg _ _ _ _ (exp_pow_mul_inv φ A) (exp_pow_mul_inv φ B)
  rw [pow_mul', pow_mul']
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
  linear_combination key +
    (Complex.exp (φ * Complex.I) ^ A * Complex.exp (φ * Complex.I) ^ B *
      (2 + Complex.exp (φ * Complex.I) ^ A + Complex.exp (-((A * φ : ℝ) : ℂ) * Complex.I))) * hB +
    (Complex.exp (φ * Complex.I) ^ A * Complex.exp (φ * Complex.I) ^ B *
      (2 * ((Real.cos (B * φ) : ℝ) : ℂ) + 2)) * hA

/-- The integer polynomial that vanishes at `z` on the unit circle exactly when
`cos(Bφ)(1 + cos(Aφ)) + cos(Aφ) = 0`. -/
private def relPoly (A B : ℕ) : ℤ[X] :=
  (X ^ (2 * B) + 1) * (X ^ (2 * A) + 2 * X ^ A + 1) + 2 * X ^ B * (X ^ (2 * A) + 1)

private theorem aeval_relPoly (z : ℂ) (A B : ℕ) :
    aeval z (relPoly A B) =
      (z ^ (2 * B) + 1) * (z ^ (2 * A) + 2 * z ^ A + 1) + 2 * z ^ B * (z ^ (2 * A) + 1) := by
  have h2 : (aeval z) (2 : ℤ[X]) = 2 := map_ofNat (aeval z) 2
  simp [relPoly, h2]

private theorem relPoly_unit (φ : ℝ) (A B : ℕ) :
    aeval (Complex.exp (φ * Complex.I)) (relPoly A B) = 0 ↔
      Real.cos (B * φ) * (1 + Real.cos (A * φ)) + Real.cos (A * φ) = 0 := by
  rw [aeval_relPoly, unit_eval]
  have hne : (4 : ℂ) * (Complex.exp (φ * Complex.I) ^ A * Complex.exp (φ * Complex.I) ^ B) ≠ 0 :=
    mul_ne_zero (by norm_num)
      (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (pow_ne_zero _ (Complex.exp_ne_zero _)))
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hne
    · exact_mod_cast h1
  · intro h
    rw [h]
    simp

/-- A unit modulo `n` lifts to a number coprime to any multiple of `n`. -/
private theorem exists_coprime_lift (n N j : ℕ) (hN : 0 < N) (hdvd : n ∣ N)
    (hj : Nat.Coprime j n) : ∃ g : ℕ, Nat.Coprime g N ∧ g ≡ j [MOD n] := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hdvd (ZMod.unitOfCoprime j hj)
  refine ⟨(v : ZMod N).val, ZMod.val_coe_unit_coprime v, ?_⟩
  have h1 : ((ZMod.unitsMap hdvd v : (ZMod n)ˣ) : ZMod n) = (j : ZMod n) := by
    rw [hv]
    rfl
  have h2 : (((v : ZMod N).val : ℕ) : ZMod n) = (j : ZMod n) := by
    rw [← h1]
    simp [ZMod.unitsMap, ZMod.natCast_val]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2

/-- **No rational angle.** For `n ≥ 5` other than 6 and 10, the number `−c/(1 + c)` with
`c = cos(2π/n)` is not the cosine of a rational multiple of `π`: for all naturals `a` and
`b > 0`, `cos(πa/b)(1 + c) + c ≠ 0`. -/
theorem cos_rational_angle_ne (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) (a b : ℕ)
    (hb : 0 < b) :
    Real.cos (π * a / b) * (1 + Real.cos (2 * π / n)) + Real.cos (2 * π / n) ≠ 0 := by
  intro hrel
  obtain ⟨j, hj, hj1, hj2⟩ := exists_coprime_between n hn h6 h10
  have hn0 : 0 < n := by omega
  have hN : 0 < 2 * b * n := by positivity
  obtain ⟨g, hg, hgj⟩ := exists_coprime_lift n (2 * b * n) j hN (Dvd.intro_left _ rfl) hj
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  -- the primitive root
  set φ : ℝ := 2 * π / ((2 * b * n : ℕ) : ℝ) with hφ
  have hζ : IsPrimitiveRoot (Complex.exp (φ * Complex.I)) (2 * b * n) := by
    have h := Complex.isPrimitiveRoot_exp (2 * b * n) hN.ne'
    have e : (φ : ℂ) * Complex.I = 2 * π * Complex.I / ((2 * b * n : ℕ) : ℂ) := by
      rw [hφ]
      push_cast
      ring
    rw [e]
    exact h
  -- the relation at the root
  have hA : ((2 * b : ℕ) : ℝ) * φ = 2 * π / n := by
    rw [hφ]
    push_cast
    field_simp
  have hB : ((a * n : ℕ) : ℝ) * φ = π * a / b := by
    rw [hφ]
    push_cast
    field_simp
  have h0 : aeval (Complex.exp (φ * Complex.I)) (relPoly (2 * b) (a * n)) = 0 := by
    rw [relPoly_unit, hA, hB]
    exact hrel
  -- carry it to the conjugate root
  have hint : IsIntegral ℤ (Complex.exp (φ * Complex.I)) := hζ.isIntegral hN
  have hdvd := minpoly.isIntegrallyClosed_dvd hint h0
  rw [hζ.minpoly_eq_pow_coprime hg] at hdvd
  have hg0 : aeval (Complex.exp (φ * Complex.I) ^ g) (relPoly (2 * b) (a * n)) = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  have hpow : Complex.exp (φ * Complex.I) ^ g = Complex.exp (((g * φ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, relPoly_unit] at hg0
  -- the angle of the conjugate
  have hcos : Real.cos (((2 * b : ℕ) : ℝ) * (g * φ)) = Real.cos (2 * π * j / n) := by
    have hgq : g = j + n * (g / n) := by
      have h1 := Nat.div_add_mod g n
      have h2 : g % n = j := by
        have h3 : g % n = j % n := hgj
        rw [h3]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    have e : ((2 * b : ℕ) : ℝ) * (g * φ) = 2 * π * j / n + ((g / n : ℕ) : ℝ) * (2 * π) := by
      have hgR : (g : ℝ) = (j : ℝ) + (n : ℝ) * ((g / n : ℕ) : ℝ) := by exact_mod_cast hgq
      rw [mul_left_comm, hA, hgR]
      field_simp
    rw [e, Real.cos_add_nat_mul_two_pi]
  rw [hcos] at hg0
  -- the conjugate cosine lies in (-1, -1/2)
  have hjR : (n : ℝ) < 3 * j := by exact_mod_cast hj1
  have hjR2 : 2 * (j : ℝ) < n := by exact_mod_cast hj2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hang1 : 2 * π / 3 < 2 * π * j / n := by
    rw [div_lt_div_iff₀ (by norm_num) hnpos]
    nlinarith [Real.pi_pos]
  have hang2 : 2 * π * j / n < π := by
    rw [div_lt_iff₀ hnpos]
    nlinarith [Real.pi_pos]
  have hc1 : Real.cos (2 * π * j / n) < -1 / 2 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ 2 * π / 3) hang2.le hang1
    have h3 : Real.cos (2 * π / 3) = -1 / 2 := by
      have e : 2 * π / 3 = π - π / 3 := by ring
      rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    linarith
  have hc2 : -1 < Real.cos (2 * π * j / n) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by positivity : (0 : ℝ) ≤ 2 * π * j / n) le_rfl hang2
    rw [Real.cos_pi] at h
    exact h
  have hC := Real.cos_le_one (((a * n : ℕ) : ℝ) * (g * φ))
  nlinarith [hC, hc1, hc2]

end

end Obelisk.Substrate
