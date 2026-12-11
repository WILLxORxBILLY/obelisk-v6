import ObeliskV6.Analysis.Substrate.QueryBudget
import ObeliskV6.Bridges.SetpointRatio

/-!
# Inert-prime valuation signatures for `ℚ(√2)` joint ports, sufficient memory, and the semialgebraic no-go

Mathlib, over `ℚ` and `ℝ`. Completes items 4 and 6 of the native joint-ports reading, joining
`Bridges.SetpointRatio` (`cylRatio`, `ratio_mul`), `Forms.JointPorts` / `Forms.QuaternionSplit`
(`joint_iff_norm`, `split_iff_norm`), and `Analysis.Substrate.QueryBudget` (`equalityAns`,
`memory_lower`).

**Reading.** A cylinder depth `d ∈ (−1, 1)` carries the setpoint ratio `cylRatio d = (1 + d)/(1 − d) > 0`;
meridian fold composition multiplies ratios (`SetpointRatio.ratio_mul`), and joint-port coexistence
with a partner of square class `2` (`A² = 2`) holds iff the ratio is a `ℚ(√2)` norm `u² − 2 v²`
(`QuaternionSplit.split_iff_norm`).

**Proved.**
* **Inert-prime descent (`inert_even_vp`, `two_inert_primes`).** For any prime `p` at which `d : ℤ` is
  not a square modulo `p`, every nonzero rational norm `e = u² − d v²` has even `p`-adic valuation
  `vp p e % 2 = 0` (`sigBit p e = false`). In particular, `d = 2` is inert at `3, 5, 11, 13, 19, 29`.
* **Valuation parity XOR signature (`sigBit_mul_xor`, `cylRatio_compose_xor`).** On nonzero rationals,
  `sigBit p (x · y) = xor (sigBit p x) (sigBit p y)`; under meridian fold composition
  `(x, y) ↦ (x + y)/(1 + x y)`, the `p`-adic parity signature XORs.
* **Exact `n`-prime `ℚ(√2)` norm classification and `2ⁿ`-state memory lower bound
  (`sigVec_familyVal`, `family_isNorm_iff`, `future_compat_iff_eq`, `family_memory_lower`).** For `n`
  distinct primes `p : Fin n → ℕ` inert in `ℚ(√2)`, the family `familyVal p s · t²` (`s : Fin n → Bool`,
  `t ≠ 0`) has signature `s`, is a `ℚ(√2)` norm iff `s = 0`, has pairwise product a `ℚ(√2)` norm iff
  `s = s'`, and requires at least `2ⁿ` memory states for every finite memory sufficient for future
  compatibility probes (`QueryBudget.memory_lower`).
* **Coordinate partner observation (`partner_reads_coordinate_bit`, `native_41_73_partners`).** A fixed
  partner of ratio `q` that is inert mod `p_i` and has `IsNorm q p_j` for all `j ≠ i` reads coordinate
  bit `s i` directly via joint-port norm existence (`IsNorm q (familyVal p s · t²) ↔ s i = false`),
  realising `QueryBudget.coordAns`; on `{1, 3, 5, 15} · (ℚ×)²`, the native `IsCell` cylinder partners
  at `h = 1/21` (ratio `41`, `13² − 41 · 2² = 5`) and `h = 1/37` (ratio `73`, `(11/4)² − 73 · (1/4)² = 3`)
  read bits `0` and `1`.
* **Density of both parity bits and 1D semialgebraic no-go (`even_odd_dense_depths`,
  `SignFormula.constant_on_subinterval`, `no_semialgebraic_sigBit`).** For every prime `p`, rational
  cylinder depths with `sigBit p (cylRatio x) = false` and with `sigBit p (cylRatio x) = true` are
  both dense in every nonempty interval `(d₁, d₂) ⊆ [−1, 1]`. Every finite boolean combination of
  real polynomial sign conditions (`SignFormula`) is constant on some nonempty open rational
  subinterval `(c₁, c₂) ⊆ (d₁, d₂)`, so no such predicate equals `sigBit p (cylRatio x)` on `(d₁, d₂)`.

**The rival.** As recorded in `QueryBudget`, `n` yes/no coordinate queries are optimal across all
yes/no observation models (`QueryBudget.any_lower`), matched both by coordinate joint-port probes and
by classical valuation readout with direct access to the rational input, whereas compatibility-only
probing requires `2ⁿ − 1` queries (`QueryBudget.separation`).
-/

namespace ObeliskV6.Analysis.Substrate.InertValuationSignature

noncomputable section

open ObeliskV6.Bridges.SetpointRatio
open ObeliskV6.Analysis.Substrate.QueryBudget

/-! ## 1. Rational `p`-adic valuation and parity XOR -/

/-- The `p`-adic valuation of a rational number `q`, defined from reduced numerator and denominator. -/
def vp (p : ℕ) (q : ℚ) : ℤ :=
  (multiplicity p q.num.natAbs : ℤ) - (multiplicity p q.den : ℤ)

/-- The `p`-adic valuation parity bit (`true` when `vp p q` is odd). -/
def sigBit (p : ℕ) (q : ℚ) : Bool :=
  decide (vp p q % 2 ≠ 0)

theorem vp_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    vp p (x * y) = vp p x + vp p y := by
  have : Fact p.Prime := ⟨hp⟩
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hnx : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have hny : y.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy)
  have hnxy : (x * y).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hxy)
  have hdx : x.den ≠ 0 := x.den_nz
  have hdy : y.den ≠ 0 := y.den_nz
  have hdxy : (x * y).den ≠ 0 := (x * y).den_nz
  have hcross_rat :
      (((x * y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ)) =
        (x.num : ℚ) * (y.num : ℚ) * ((x * y).den : ℚ) := by
    have ex : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    have ey : y * (y.den : ℚ) = (y.num : ℚ) := Rat.mul_den_eq_num y
    have exy : (x * y) * ((x * y).den : ℚ) = ((x * y).num : ℚ) := Rat.mul_den_eq_num (x * y)
    rw [← ex, ← ey, ← exy]
    ring
  have hcross_int :
      (x * y).num * (x.den : ℤ) * (y.den : ℤ) = x.num * y.num * ((x * y).den : ℤ) := by
    exact_mod_cast hcross_rat
  have hcross_nat' :
      (x * y).num.natAbs * x.den * y.den = x.num.natAbs * y.num.natAbs * (x * y).den := by
    have h1 := congrArg Int.natAbs hcross_int
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
  have hv := congrArg (multiplicity p) hcross_nat'
  rw [Nat.multiplicity_mul (mul_ne_zero hnxy hdx) hdy, Nat.multiplicity_mul hnxy hdx,
    Nat.multiplicity_mul (mul_ne_zero hnx hny) hdxy, Nat.multiplicity_mul hnx hny] at hv
  unfold vp
  omega

theorem vp_div {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    vp p (x / y) = vp p x - vp p y := by
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  have h := vp_mul hp hxy hy
  rw [div_mul_cancel₀ x hy] at h
  omega

theorem vp_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0) :
    ∀ k : ℕ, vp p (x ^ k) = (k : ℤ) * vp p x
  | 0 => by
    simp [vp]
  | k + 1 => by
    rw [pow_succ, vp_mul hp (pow_ne_zero k hx) hx, vp_pow hp hx k]
    push_cast
    ring

theorem vp_prime_self {p : ℕ} (hp : p.Prime) : vp p (p : ℚ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : multiplicity p 1 = 0 := multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
  simp [vp, Rat.num_natCast, Rat.den_natCast, Nat.Prime.multiplicity_self, h1]

theorem vp_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    vp p (q : ℚ) = 0 := by
  have hnd : ¬ p ∣ q := fun hd => hne ((Nat.Prime.dvd_iff_eq hq hp.ne_one).mp hd)
  have h1 : multiplicity p 1 = 0 := multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
  simp [vp, Rat.num_natCast, Rat.den_natCast, multiplicity_eq_zero_of_not_dvd hnd, h1]

theorem vp_int_of_not_dvd {p : ℕ} (hp : p.Prime) {m : ℤ} (hnd : ¬ (p : ℤ) ∣ m) :
    vp p (m : ℚ) = 0 := by
  have hnd_nat : ¬ p ∣ m.natAbs := fun hd => hnd (Int.natCast_dvd.mpr hd)
  have h1 : multiplicity p 1 = 0 := multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
  simp [vp, Rat.num_intCast, Rat.den_intCast, multiplicity_eq_zero_of_not_dvd hnd_nat, h1]

theorem sigBit_mul_xor {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sigBit p (x * y) = xor (sigBit p x) (sigBit p y) := by
  unfold sigBit
  rw [vp_mul hp hx hy]
  by_cases h1 : vp p x % 2 = 0 <;> by_cases h2 : vp p y % 2 = 0
  · have hsum : (vp p x + vp p y) % 2 = 0 := by omega
    simp [h1, h2, hsum]
  · have hsum : (vp p x + vp p y) % 2 ≠ 0 := by omega
    simp [h1, h2, hsum]
  · have hsum : (vp p x + vp p y) % 2 ≠ 0 := by omega
    simp [h1, h2, hsum]
  · have hsum : (vp p x + vp p y) % 2 = 0 := by omega
    simp [h1, h2, hsum]

/-- **Meridian fold composition XORs the `p`-adic valuation parity signature.** -/
theorem cylRatio_compose_xor {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx1 : 1 - x ≠ 0) (hx2 : 1 + x ≠ 0)
    (hy1 : 1 - y ≠ 0) (hy2 : 1 + y ≠ 0)
    (hxy : 1 + x * y ≠ 0) :
    sigBit p (cylRatio ((x + y) / (1 + x * y))) =
      xor (sigBit p (cylRatio x)) (sigBit p (cylRatio y)) := by
  rw [(ratio_mul x y hx1 hy1 hxy).2]
  exact sigBit_mul_xor hp (div_ne_zero hx2 hx1) (div_ne_zero hy2 hy1)

/-! ## 2. Inert-prime descent and the `n`-prime `ℚ(√2)` norm family -/

/-- `e` is a rational norm `u² − d v²` from `ℚ(√d)`. -/
def IsNorm (d e : ℚ) : Prop :=
  ∃ u v : ℚ, e = u * u - d * (v * v)

theorem isNorm_mul (d e₁ e₂ : ℚ) (h₁ : IsNorm d e₁) (h₂ : IsNorm d e₂) :
    IsNorm d (e₁ * e₂) := by
  obtain ⟨u₁, v₁, rfl⟩ := h₁
  obtain ⟨u₂, v₂, rfl⟩ := h₂
  refine ⟨u₁ * u₂ + d * v₁ * v₂, u₁ * v₂ + u₂ * v₁, ?_⟩
  ring

theorem inert_int_dvd {p : ℕ} (hp : p.Prime) (d : ℤ)
    (hinert : ∀ z : ZMod p, z * z ≠ (d : ZMod p))
    (a b : ℤ) (hdvd : (p : ℤ) ∣ a * a - d * (b * b)) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((a * a - d * (b * b) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at hz
  have heq : (a : ZMod p) * (a : ZMod p) = (d : ZMod p) * ((b : ZMod p) * (b : ZMod p)) :=
    sub_eq_zero.mp hz
  have hb0 : (b : ZMod p) = 0 := by
    by_contra hbnz
    have hsq : ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) = (d : ZMod p) := by
      calc ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹)
          = ((a : ZMod p) * (a : ZMod p)) * ((b : ZMod p)⁻¹ * (b : ZMod p)⁻¹) := by ring
        _ = (d : ZMod p) * ((b : ZMod p) * (b : ZMod p)) * ((b : ZMod p)⁻¹ * (b : ZMod p)⁻¹) := by
            rw [heq]
        _ = (d : ZMod p) * (((b : ZMod p) * (b : ZMod p)⁻¹) * ((b : ZMod p) * (b : ZMod p)⁻¹)) := by
            ring
        _ = (d : ZMod p) := by simp [mul_inv_cancel₀ hbnz]
    exact hinert _ hsq
  have ha0 : (a : ZMod p) = 0 := by
    rw [hb0, mul_zero, mul_zero] at heq
    exact mul_self_eq_zero.mp heq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0⟩

private theorem inert_even_int_aux {p : ℕ} (hp : p.Prime) (d : ℤ)
    (hinert : ∀ z : ZMod p, z * z ≠ (d : ZMod p)) :
    ∀ (N : ℕ) (a b : ℤ), a.natAbs + b.natAbs ≤ N → a * a - d * (b * b) ≠ 0 →
      multiplicity p (a * a - d * (b * b)).natAbs % 2 = 0
  | 0, a, b, hle, hne => by
    have ha : a = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hb : b = 0 := Int.natAbs_eq_zero.mp (by omega)
    subst ha hb; simp at hne
  | N + 1, a, b, hle, hne => by
    have : Fact p.Prime := ⟨hp⟩
    by_cases hdvd : (p : ℤ) ∣ a * a - d * (b * b)
    · obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := inert_int_dvd hp d hinert a b hdvd
      have hp2 : 2 ≤ p := hp.two_le
      have hnz_ab : a'.natAbs + b'.natAbs ≠ 0 := by
        intro hz
        have ha0 : a' = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hb0 : b' = 0 := Int.natAbs_eq_zero.mp (by omega)
        subst ha0 hb0; simp [ha', hb'] at hne
      have hsum_lt : a'.natAbs + b'.natAbs ≤ N := by
        have h1 : a.natAbs = p * a'.natAbs := by rw [ha', Int.natAbs_mul, Int.natAbs_natCast]
        have h2 : b.natAbs = p * b'.natAbs := by rw [hb', Int.natAbs_mul, Int.natAbs_natCast]
        have hle' : p * (a'.natAbs + b'.natAbs) ≤ N + 1 := by linarith
        have h3 : 2 * (a'.natAbs + b'.natAbs) ≤ p * (a'.natAbs + b'.natAbs) :=
          Nat.mul_le_mul_right _ hp2
        omega
      have hfac : a * a - d * (b * b) = (p : ℤ) * (p : ℤ) * (a' * a' - d * (b' * b')) := by
        rw [ha', hb']; ring
      have hne' : a' * a' - d * (b' * b') ≠ 0 := by
        intro hz; rw [hfac, hz, mul_zero] at hne; exact hne rfl
      have ih := inert_even_int_aux hp d hinert N a' b' hsum_lt hne'
      have hnat : (a * a - d * (b * b)).natAbs = p * (p * (a' * a' - d * (b' * b')).natAbs) := by
        rw [hfac, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
      have hp0 : p ≠ 0 := hp.ne_zero
      have hna0 : (a' * a' - d * (b' * b')).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne'
      rw [hnat, Nat.multiplicity_mul hp0 (mul_ne_zero hp0 hna0), Nat.multiplicity_mul hp0 hna0,
        Nat.Prime.multiplicity_self]
      omega
    · have hnd_nat : ¬ p ∣ (a * a - d * (b * b)).natAbs :=
        fun hd => hdvd (Int.natCast_dvd.mpr hd)
      rw [multiplicity_eq_zero_of_not_dvd hnd_nat]

/-- **Inert-prime descent:** if `d` is not a square mod `p`, every nonzero rational norm `u² − d v²`
has even `p`-adic valuation. -/
theorem inert_even_vp {p : ℕ} (hp : p.Prime) (d : ℤ)
    (hinert : ∀ z : ZMod p, z * z ≠ (d : ZMod p))
    {e : ℚ} (he : e ≠ 0) (hnorm : IsNorm (d : ℚ) e) :
    vp p e % 2 = 0 ∧ sigBit p e = false := by
  obtain ⟨u, v, rfl⟩ := hnorm
  let D : ℕ := u.den * v.den
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero u.den_nz v.den_nz)
  let A : ℤ := u.num * (v.den : ℤ)
  let B : ℤ := v.num * (u.den : ℤ)
  let Z : ℤ := A * A - d * (B * B)
  have hclear : ((D : ℚ) * (D : ℚ)) * (u * u - (d : ℚ) * (v * v)) = (Z : ℚ) := by
    have hu : u * (u.den : ℚ) = (u.num : ℚ) := Rat.mul_den_eq_num u
    have hv : v * (v.den : ℚ) = (v.num : ℚ) := Rat.mul_den_eq_num v
    push_cast [Z, D, A, B]
    calc ((u.den : ℚ) * (v.den : ℚ) * ((u.den : ℚ) * (v.den : ℚ))) * (u * u - (d : ℚ) * (v * v))
        = (u * (u.den : ℚ)) * (u * (u.den : ℚ)) * ((v.den : ℚ) * (v.den : ℚ)) -
            (d : ℚ) * ((v * (v.den : ℚ)) * (v * (v.den : ℚ)) * ((u.den : ℚ) * (u.den : ℚ))) := by
          ring
      _ = _ := by rw [hu, hv]; ring
  have hZne : Z ≠ 0 := by
    intro hz
    have h0 : ((D : ℚ) * (D : ℚ)) * (u * u - (d : ℚ) * (v * v)) = 0 := by
      rw [hclear, hz]; simp
    exact (mul_ne_zero (mul_ne_zero hD0 hD0) he) h0
  have hevenZ : multiplicity p Z.natAbs % 2 = 0 :=
    inert_even_int_aux hp d hinert (A.natAbs + B.natAbs) A B le_rfl hZne
  have hvpZ : vp p (Z : ℚ) = (multiplicity p Z.natAbs : ℤ) := by
    have h1 : multiplicity p 1 = 0 := multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
    simp [vp, Rat.num_intCast, Rat.den_intCast, h1]
  have hvp_eq := congrArg (vp p) hclear
  rw [vp_mul hp (mul_ne_zero hD0 hD0) he, vp_mul hp hD0 hD0, hvpZ] at hvp_eq
  have hmod : vp p (u * u - (d : ℚ) * (v * v)) % 2 = 0 := by omega
  exact ⟨hmod, by simp [sigBit, hmod]⟩

/-- The six odd primes `< 30` inert in `ℚ(√2)` (`p ≡ ±3 mod 8`). -/
theorem two_inert_primes :
    (∀ z : ZMod 3, z * z ≠ 2) ∧
      (∀ z : ZMod 5, z * z ≠ 2) ∧
      (∀ z : ZMod 11, z * z ≠ 2) ∧
      (∀ z : ZMod 13, z * z ≠ 2) ∧
      (∀ z : ZMod 19, z * z ≠ 2) ∧
      (∀ z : ZMod 29, z * z ≠ 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Representative product `∏_{s i = true} p_i` of an `n`-bit signature `s`. -/
def familyVal {n : ℕ} (p : Fin n → ℕ) (s : Fin n → Bool) : ℚ :=
  ∏ i : Fin n, if s i then (p i : ℚ) else 1

/-- The `n`-bit valuation parity vector of `e` at primes `p₀, …, p_{n−1}`. -/
def sigVec {n : ℕ} (p : Fin n → ℕ) (e : ℚ) (i : Fin n) : Bool :=
  sigBit (p i) e

theorem familyVal_pos {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (s : Fin n → Bool) :
    0 < familyVal p s := by
  unfold familyVal
  apply Finset.prod_pos
  intro i _
  cases s i
  · norm_num
  · simp only [ite_true]; exact Nat.cast_pos.mpr (hp i).pos

theorem vp_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (S : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ S, f i ≠ 0) :
    vp p (∏ i ∈ S, f i) = ∑ i ∈ S, vp p (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [vp]
  | @insert a S ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    have hfS : ∀ i ∈ S, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ S, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfS
    rw [Finset.prod_insert ha, vp_mul hp hfa hprod_ne, Finset.sum_insert ha, ih hfS]

theorem vp_familyVal {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (s : Fin n → Bool) (i : Fin n) :
    vp (p i) (familyVal p s) = if s i then 1 else 0 := by
  unfold familyVal
  rw [vp_finset_prod (hp i) Finset.univ _ (fun j _ => by
    cases s j
    · norm_num
    · exact Nat.cast_ne_zero.mpr (hp j).ne_zero)]
  have hterm : ∀ j : Fin n,
      vp (p i) (if s j then (p j : ℚ) else 1) = if j = i then (if s i then 1 else 0) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      cases s j
      · simp [vp]
      · simp [vp_prime_self (hp j)]
    · cases s j
      · simp [hji, vp]
      · have hne : p j ≠ p i := fun e => hji (hinj e)
        simp [hji, vp_prime_ne (hp i) (hp j) hne]
  simp_rw [hterm]
  simp

/-- **Every element `familyVal p s · t²` (`t ≠ 0`) has `p`-adic parity signature `s`.** -/
theorem sigVec_familyVal {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (s : Fin n → Bool) {t : ℚ} (ht : t ≠ 0) :
    sigVec p (familyVal p s * (t * t)) = s := by
  funext i
  unfold sigVec sigBit
  have hf_ne : familyVal p s ≠ 0 := ne_of_gt (familyVal_pos p hp s)
  rw [vp_mul (hp i) hf_ne (mul_ne_zero ht ht), vp_mul (hp i) ht ht, vp_familyVal p hp hinj s i]
  cases hsi : s i <;> simp <;> omega

/-- **On the `n`-prime inert family, `familyVal p s · t²` is a `ℚ(√2)` norm iff `s = 0`, and a
product of two family elements is a `ℚ(√2)` norm iff their signatures agree.** -/
theorem family_isNorm_iff {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p)
    (hinert : ∀ i, ∀ z : ZMod (p i), z * z ≠ 2) :
    (∀ (s : Fin n → Bool) {t : ℚ}, t ≠ 0 →
      (IsNorm 2 (familyVal p s * (t * t)) ↔ s = fun _ => false)) ∧
    (∀ (s s' : Fin n → Bool) {t₁ t₂ : ℚ}, t₁ ≠ 0 → t₂ ≠ 0 →
      (IsNorm 2 ((familyVal p s * (t₁ * t₁)) * (familyVal p s' * (t₂ * t₂))) ↔ s = s')) := by
  refine ⟨fun s t ht => ?_, fun s s' t₁ t₂ ht₁ ht₂ => ?_⟩
  · constructor
    · intro hnorm
      funext i
      have hf_ne : familyVal p s * (t * t) ≠ 0 :=
        mul_ne_zero (ne_of_gt (familyVal_pos p hp s)) (mul_ne_zero ht ht)
      have hev := (inert_even_vp (hp i) 2 (by simpa using hinert i) hf_ne (by simpa using hnorm)).2
      have hsig := congrFun (sigVec_familyVal p hp hinj s ht) i
      simpa [sigVec, hev] using hsig.symm
    · rintro rfl
      refine ⟨t, 0, ?_⟩
      simp [familyVal]
  · constructor
    · intro hnorm
      funext i
      have h1 : familyVal p s * (t₁ * t₁) ≠ 0 :=
        mul_ne_zero (ne_of_gt (familyVal_pos p hp s)) (mul_ne_zero ht₁ ht₁)
      have h2 : familyVal p s' * (t₂ * t₂) ≠ 0 :=
        mul_ne_zero (ne_of_gt (familyVal_pos p hp s')) (mul_ne_zero ht₂ ht₂)
      have hev := (inert_even_vp (hp i) 2 (by simpa using hinert i) (mul_ne_zero h1 h2)
        (by simpa using hnorm)).2
      rw [sigBit_mul_xor (hp i) h1 h2] at hev
      have hs1 := congrFun (sigVec_familyVal p hp hinj s ht₁) i
      have hs2 := congrFun (sigVec_familyVal p hp hinj s' ht₂) i
      unfold sigVec at hs1 hs2
      rw [hs1, hs2] at hev
      cases h1s : s i <;> cases h2s : s' i <;> simp [h1s, h2s] at hev ⊢
    · rintro rfl
      let T : ℚ := (∏ i : Fin n, if s i then (p i : ℚ) else 1) * t₁ * t₂
      refine ⟨T, 0, ?_⟩
      simp only [T, familyVal]
      ring

/-- **Future `ℚ(√2)` compatibility agrees across all family probes iff signatures agree, forcing
at least `2ⁿ` memory states.** -/
theorem future_compat_iff_eq {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p)
    (hinert : ∀ i, ∀ z : ZMod (p i), z * z ≠ 2)
    (s s' : Fin n → Bool) {t₁ t₂ : ℚ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    (∀ q : Fin n → Bool,
      (IsNorm 2 ((familyVal p s * (t₁ * t₁)) * (familyVal p q * (1 * 1))) ↔
        IsNorm 2 ((familyVal p s' * (t₂ * t₂)) * (familyVal p q * (1 * 1))))) ↔
      s = s' := by
  have hfam := (family_isNorm_iff p hp hinj hinert).2
  constructor
  · intro hall
    have hq := hall s
    rw [hfam s s ht₁ one_ne_zero, hfam s' s ht₂ one_ne_zero] at hq
    exact (hq.mp rfl).symm
  · rintro rfl
    intro q
    rw [hfam s q ht₁ one_ne_zero, hfam s q ht₂ one_ne_zero]

theorem family_memory_lower {n : ℕ} {M : Type} [Fintype M]
    (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p)
    (hinert : ∀ i, ∀ z : ZMod (p i), z * z ≠ 2)
    (mem : (Fin n → Bool) → M)
    (hsuff : ∀ s s' : Fin n → Bool, mem s = mem s' →
      ∀ q : Fin n → Bool,
        (IsNorm 2 ((familyVal p s * (1 * 1)) * (familyVal p q * (1 * 1))) ↔
          IsNorm 2 ((familyVal p s' * (1 * 1)) * (familyVal p q * (1 * 1))))) :
    2 ^ n ≤ Fintype.card M := by
  apply memory_lower n mem
  intro s s' hm q
  have h := (future_compat_iff_eq p hp hinj hinert s s' one_ne_zero one_ne_zero).mp (hsuff s s' hm)
  subst h
  rfl

/-- **A fixed partner ratio `q` inert at `p_i` and split on `{p_j | j ≠ i}` reads coordinate bit `i`.** -/
theorem partner_reads_coordinate_bit {n : ℕ} (p : Fin n → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) (i : Fin n) (q : ℤ)
    (hq_inert : ∀ z : ZMod (p i), z * z ≠ (q : ZMod (p i)))
    (hq_split : ∀ j : Fin n, j ≠ i → IsNorm (q : ℚ) (p j : ℚ))
    (s : Fin n → Bool) {t : ℚ} (ht : t ≠ 0) :
    IsNorm (q : ℚ) (familyVal p s * (t * t)) ↔ s i = false := by
  constructor
  · intro hnorm
    have hf_ne : familyVal p s * (t * t) ≠ 0 :=
      mul_ne_zero (ne_of_gt (familyVal_pos p hp s)) (mul_ne_zero ht ht)
    have hev := (inert_even_vp (hp i) q hq_inert hf_ne hnorm).2
    have hsig := congrFun (sigVec_familyVal p hp hinj s ht) i
    simpa [sigVec, hev] using hsig.symm
  · intro hsi
    have hprod : ∀ S : Finset (Fin n),
        (∀ j ∈ S, s j = true → IsNorm (q : ℚ) (p j : ℚ)) →
          IsNorm (q : ℚ) (∏ j ∈ S, if s j then (p j : ℚ) else 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _; exact ⟨1, 0, by simp⟩
      | @insert j S hj ih =>
        intro hS
        rw [Finset.prod_insert hj]
        apply isNorm_mul
        · cases hsj : s j
          · exact ⟨1, 0, by simp⟩
          · exact hS j (Finset.mem_insert_self j S) hsj
        · exact ih (fun k hk hsk => hS k (Finset.mem_insert_of_mem hk) hsk)
    apply isNorm_mul
    · apply hprod Finset.univ
      intro j _ hsj
      have hji : j ≠ i := fun e => by subst e; rw [hsi] at hsj; exact Bool.noConfusion hsj
      exact hq_split j hji
    · exact ⟨t, 0, by ring⟩

/-- Native cylinder partner cells at `h = 1/21` (ratio `41`) and `h = 1/37` (ratio `73`) reading the
`3`-adic and `5`-adic coordinate bits. -/
def partner41 {Θ : Type} (θ : Θ) : Obelisk.Pt ℚ Θ := ⟨1, θ, 1 / 21⟩
def partner73 {Θ : Type} (θ : Θ) : Obelisk.Pt ℚ Θ := ⟨1, θ, 1 / 37⟩

theorem native_41_73_partners {Θ : Type} (θ : Θ) :
    Obelisk.IsCell (partner41 θ) ∧ setpointRatio (partner41 θ) = 41 ∧
      (∀ z : ZMod 3, z * z ≠ (41 : ZMod 3)) ∧ IsNorm 41 5 ∧
      Obelisk.IsCell (partner73 θ) ∧ setpointRatio (partner73 θ) = 73 ∧
      (∀ z : ZMod 5, z * z ≠ (73 : ZMod 5)) ∧ IsNorm 73 3 := by
  refine ⟨?_, ?_, by decide, ⟨13, 2, by norm_num⟩, ?_, ?_, by decide, ⟨11 / 4, 1 / 4, by norm_num⟩⟩
  · simp only [Obelisk.IsCell, Obelisk.IsExteriorSite, Obelisk.TwoSetpointAdmissible,
      Obelisk.InCone, Obelisk.verticalSetpoint, Obelisk.radialSetpoint, partner41]
    norm_num
  · simp only [setpointRatio, partner41]; norm_num
  · simp only [Obelisk.IsCell, Obelisk.IsExteriorSite, Obelisk.TwoSetpointAdmissible,
      Obelisk.InCone, Obelisk.verticalSetpoint, Obelisk.radialSetpoint, partner73]
    norm_num
  · simp only [setpointRatio, partner73]; norm_num

/-! ## 3. Density of both parity bits and the 1D semialgebraic no-go -/

private theorem exists_coprime_in_scaled_interval {p : ℕ} (hp : p.Prime)
    {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (parity : Bool) :
    ∃ r : ℚ, a < r ∧ r < b ∧ 0 < r ∧ sigBit p r = parity := by
  have hgap : 0 < b - a := sub_pos.mpr hab
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (b - a))
  let e : ℕ := if parity then 2 * (K + 1) + 1 else 2 * (K + 1)
  have hp2 : 2 ≤ p := hp.two_le
  have hpow_gt : (K : ℚ) < (p : ℚ) ^ e := by
    have h1 : K < 2 ^ e := by
      have : K < e := by simp only [e]; split_ifs <;> omega
      exact lt_trans this Nat.lt_two_pow_self
    have h2 : (2 : ℕ) ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
    exact_mod_cast lt_of_lt_of_le h1 h2
  let P : ℚ := (p : ℚ) ^ e
  have hPpos : 0 < P := pow_pos (Nat.cast_pos.mpr hp.pos) e
  have hPne : P ≠ 0 := ne_of_gt hPpos
  have hwidth : 2 < (b - a) * P := by
    have h1 : 2 / (b - a) < P := lt_trans hK hpow_gt
    have h2 : 2 < P * (b - a) := (div_lt_iff₀ hgap).mp h1
    linarith
  let fl : ℤ := ⌊a * P⌋
  have hfl_nonneg : 0 ≤ fl := Int.floor_nonneg.mpr (mul_nonneg ha (le_of_lt hPpos))
  let m₁ : ℤ := fl + 1
  let m₂ : ℤ := fl + 2
  have hnot_both : ¬ ((p : ℤ) ∣ m₁ ∧ (p : ℤ) ∣ m₂) := by
    rintro ⟨h1, h2⟩
    have hd : (p : ℤ) ∣ m₂ - m₁ := dvd_sub h2 h1
    have hdiff : m₂ - m₁ = 1 := by simp [m₁, m₂]
    rw [hdiff] at hd
    have hp1 : p ∣ 1 := Int.natCast_dvd.mp hd
    have := Nat.le_of_dvd (by norm_num) hp1
    omega
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hm_ndvd⟩ :
      ∃ m : ℤ, a * P < (m : ℚ) ∧ (m : ℚ) < b * P ∧ 0 < m ∧ ¬ (p : ℤ) ∣ m := by
    by_cases hd1 : (p : ℤ) ∣ m₁
    · have hd2 : ¬ (p : ℤ) ∣ m₂ := fun h => hnot_both ⟨hd1, h⟩
      refine ⟨m₂, ?_, ?_, by omega, hd2⟩
      · have := Int.lt_floor_add_one (a * P)
        push_cast [m₂]; linarith
      · have := Int.floor_le (a * P)
        push_cast [m₂]; linarith
    · refine ⟨m₁, ?_, ?_, by omega, hd1⟩
      · have := Int.lt_floor_add_one (a * P)
        push_cast [m₁]; linarith
      · have := Int.floor_le (a * P)
        push_cast [m₁]; linarith
  refine ⟨(m : ℚ) / P, ?_, ?_, div_pos (Int.cast_pos.mpr hm_pos) hPpos, ?_⟩
  · exact (lt_div_iff₀ hPpos).mpr hm_lo
  · exact (div_lt_iff₀ hPpos).mpr hm_hi
  · have hm_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hm_pos)
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    unfold sigBit
    rw [vp_div hp hm_ne hPne, vp_int_of_not_dvd hp hm_ndvd,
      vp_pow hp hp_ne e, vp_prime_self hp]
    simp only [e]
    split_ifs with hpar
    · subst hpar; simp
    · have hf : parity = false := by cases parity <;> simp_all
      subst hf; simp

/-- Inverse map `r ↦ (r − 1)/(r + 1)` from positive ratios `(0, ∞)` to cylinder depths `(−1, 1)`. -/
def depthOfRatio (r : ℚ) : ℚ := (r - 1) / (r + 1)

theorem cylRatio_depthOfRatio {r : ℚ} (hr : 0 < r) :
    cylRatio (depthOfRatio r) = r := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have h1 : 1 - depthOfRatio r ≠ 0 := by
    unfold depthOfRatio
    have : 1 - (r - 1) / (r + 1) = 2 / (r + 1) := by field_simp; ring
    rw [this]
    exact div_ne_zero (by norm_num) hr1
  unfold cylRatio depthOfRatio
  field_simp
  ring

/-- **Both `false` and `true` valuation parity bits are dense in every open subinterval of `[−1, 1]`.** -/
theorem even_odd_dense_depths {p : ℕ} (hp : p.Prime)
    {d₁ d₂ : ℚ} (h1 : -1 ≤ d₁) (h12 : d₁ < d₂) (h2 : d₂ ≤ 1) :
    (∃ x₀ : ℚ, d₁ < x₀ ∧ x₀ < d₂ ∧ sigBit p (cylRatio x₀) = false) ∧
      (∃ x₁ : ℚ, d₁ < x₁ ∧ x₁ < d₂ ∧ sigBit p (cylRatio x₁) = true) := by
  let u₁ : ℚ := (2 * d₁ + d₂) / 3
  let u₂ : ℚ := (d₁ + 2 * d₂) / 3
  have hu1_gt : -1 < u₁ := by simp only [u₁]; linarith
  have hu12 : u₁ < u₂ := by simp only [u₁, u₂]; linarith
  have hu2_lt : u₂ < 1 := by simp only [u₂]; linarith
  have ha_pos : 0 < cylRatio u₁ := div_pos (by linarith) (by linarith)
  have hab : cylRatio u₁ < cylRatio u₂ := by
    unfold cylRatio
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have lift : ∀ b : Bool, ∃ x : ℚ, d₁ < x ∧ x < d₂ ∧ sigBit p (cylRatio x) = b := by
    intro b
    obtain ⟨r, hr_lo, hr_hi, hr_pos, hsig⟩ :=
      exists_coprime_in_scaled_interval hp (le_of_lt ha_pos) hab b
    refine ⟨depthOfRatio r, ?_, ?_, ?_⟩
    · have hlt : u₁ < depthOfRatio r := by
        unfold cylRatio at hr_lo
        unfold depthOfRatio
        rw [div_lt_iff₀ (by linarith)] at hr_lo
        rw [lt_div_iff₀ (by linarith)]
        linarith
      linarith [show d₁ < u₁ by simp only [u₁]; linarith]
    · have hlt : depthOfRatio r < u₂ := by
        unfold cylRatio at hr_hi
        unfold depthOfRatio
        rw [lt_div_iff₀ (by linarith)] at hr_hi
        rw [div_lt_iff₀ (by linarith)]
        linarith
      linarith [show u₂ < d₂ by simp only [u₂]; linarith]
    · rwa [cylRatio_depthOfRatio hr_pos]
  exact ⟨lift false, lift true⟩

/-- Finite boolean combinations of polynomial sign conditions over `ℝ` (containing all `ℚ[X]`). -/
inductive SignFormula where
  | pos : Polynomial ℝ → SignFormula
  | zero : Polynomial ℝ → SignFormula
  | not : SignFormula → SignFormula
  | and : SignFormula → SignFormula → SignFormula
  | or : SignFormula → SignFormula → SignFormula

/-- Truth value of a `SignFormula` at `x : ℝ`. -/
noncomputable def SignFormula.eval : SignFormula → ℝ → Bool
  | .pos P, x => decide (0 < P.eval x)
  | .zero P, x => decide (P.eval x = 0)
  | .not φ, x => !(φ.eval x)
  | .and φ ψ, x => φ.eval x && ψ.eval x
  | .or φ ψ, x => φ.eval x || ψ.eval x

private theorem exists_root_free_subinterval (P : Polynomial ℝ) (hP : P ≠ 0)
    {d₁ d₂ : ℚ} (hd : d₁ < d₂) :
    ∃ c₁ c₂ : ℚ, d₁ ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ d₂ ∧
      ∀ z : ℝ, (c₁ : ℝ) ≤ z → z ≤ (c₂ : ℝ) → P.eval z ≠ 0 := by
  let m : ℕ := P.natDegree + 1
  let δ : ℚ := (d₂ - d₁) / (m : ℚ)
  have hm_pos : 0 < (m : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hd) hm_pos
  let lo : Fin m → ℚ := fun k => d₁ + ((k.val : ℚ) + 1 / 4) * δ
  let hi : Fin m → ℚ := fun k => d₁ + ((k.val : ℚ) + 3 / 4) * δ
  by_contra hnone
  push_neg at hnone
  choose z hz_lo hz_hi hz_root using hnone
  -- Pick the index map into `P.roots.toFinset`
  let f : Fin m → ℝ := fun k =>
    z (lo k) (hi k)
      (by simp only [lo]; nlinarith [hδ, (Nat.cast_nonneg k.val : (0 : ℚ) ≤ k.val)])
      (by simp only [lo, hi]; linarith)
      (by
        have hk : (k.val : ℚ) + 3 / 4 ≤ (m : ℚ) := by
          have : k.val + 1 ≤ m := k.isLt
          have hcast : (k.val : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast this
          linarith
        calc hi k = d₁ + ((k.val : ℚ) + 3 / 4) * δ := rfl
          _ ≤ d₁ + (m : ℚ) * δ := by nlinarith
          _ = d₂ := by simp only [δ]; rw [mul_div_cancel₀ _ (ne_of_gt hm_pos)]; ring)
  have hf_root : ∀ k : Fin m, f k ∈ P.roots.toFinset := by
    intro k
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hz_root _ _ _ _ _
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hi_ub : f i ≤ (hi i : ℝ) := hz_hi _ _ _ _ _
      have hj_lb : (lo j : ℝ) ≤ f j := hz_lo _ _ _ _ _
      have hgap_q : hi i < lo j := by
        have h1 : (i.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hlt
        simp only [hi, lo]; nlinarith
      have hgap_r : (hi i : ℝ) < (lo j : ℝ) := by exact_mod_cast hgap_q
      linarith
    · have hj_ub : f j ≤ (hi j : ℝ) := hz_hi _ _ _ _ _
      have hi_lb : (lo i : ℝ) ≤ f i := hz_lo _ _ _ _ _
      have hgap_q : hi j < lo i := by
        have h1 : (j.val : ℚ) + 1 ≤ (i.val : ℚ) := by exact_mod_cast hlt
        simp only [hi, lo]; nlinarith
      have hgap_r : (hi j : ℝ) < (lo i : ℝ) := by exact_mod_cast hgap_q
      linarith
  have hcard1 : m ≤ P.roots.toFinset.card := by
    have h1 : (Finset.univ.image f).card ≤ P.roots.toFinset.card :=
      Finset.card_le_card (fun x hx => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact hf_root k)
    rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at h1
  have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
  omega

private theorem poly_sign_constant_on_root_free (P : Polynomial ℝ) {c₁ c₂ : ℚ} (hc : c₁ < c₂)
    (hfree : ∀ z : ℝ, (c₁ : ℝ) ≤ z → z ≤ (c₂ : ℝ) → P.eval z ≠ 0) :
    ∃ b : Bool, ∀ x : ℚ, c₁ < x → x < c₂ → decide (0 < P.eval (x : ℝ)) = b := by
  let mid : ℚ := (c₁ + c₂) / 2
  have hmid_lo : (c₁ : ℝ) ≤ (mid : ℝ) := by exact_mod_cast (show c₁ ≤ mid by simp [mid]; linarith)
  have hmid_hi : (mid : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast (show mid ≤ c₂ by simp [mid]; linarith)
  refine ⟨decide (0 < P.eval (mid : ℝ)), fun x hx1 hx2 => ?_⟩
  have hx_lo : (c₁ : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_of_lt hx1
  have hx_hi : (x : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast le_of_lt hx2
  by_cases hpm : 0 < P.eval (mid : ℝ)
  · simp only [decide_eq_true hpm, decide_eq_true_eq]
    by_contra hnot
    have hpx : P.eval (x : ℝ) < 0 :=
      lt_of_le_of_ne (not_lt.mp hnot) (hfree (x : ℝ) hx_lo hx_hi)
    rcases le_total (x : ℝ) (mid : ℝ) with hle | hle
    · have hivt : (0 : ℝ) ∈ P.eval '' Set.Icc (x : ℝ) (mid : ℝ) :=
        intermediate_value_Icc hle P.continuous.continuousOn ⟨le_of_lt hpx, le_of_lt hpm⟩
      obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := hivt
      exact hfree z (le_trans hx_lo hz1) (le_trans hz2 hmid_hi) hz0
    · have hivt : (0 : ℝ) ∈ P.eval '' Set.Icc (mid : ℝ) (x : ℝ) :=
        intermediate_value_Icc' hle P.continuous.continuousOn ⟨le_of_lt hpx, le_of_lt hpm⟩
      obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := hivt
      exact hfree z (le_trans hmid_lo hz1) (le_trans hz2 hx_hi) hz0
  · simp only [decide_eq_false hpm, decide_eq_false_iff_not]
    have hpm_neg : P.eval (mid : ℝ) < 0 :=
      lt_of_le_of_ne (not_lt.mp hpm) (hfree (mid : ℝ) hmid_lo hmid_hi)
    intro hpx
    rcases le_total (mid : ℝ) (x : ℝ) with hle | hle
    · have hivt : (0 : ℝ) ∈ P.eval '' Set.Icc (mid : ℝ) (x : ℝ) :=
        intermediate_value_Icc hle P.continuous.continuousOn ⟨le_of_lt hpm_neg, le_of_lt hpx⟩
      obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := hivt
      exact hfree z (le_trans hmid_lo hz1) (le_trans hz2 hx_hi) hz0
    · have hivt : (0 : ℝ) ∈ P.eval '' Set.Icc (x : ℝ) (mid : ℝ) :=
        intermediate_value_Icc' hle P.continuous.continuousOn ⟨le_of_lt hpm_neg, le_of_lt hpx⟩
      obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := hivt
      exact hfree z (le_trans hx_lo hz1) (le_trans hz2 hmid_hi) hz0

/-- **Every `SignFormula` is constant on some nonempty open rational subinterval of `(d₁, d₂)`.** -/
theorem SignFormula.constant_on_subinterval :
    ∀ (φ : SignFormula) {d₁ d₂ : ℚ}, d₁ < d₂ →
      ∃ c₁ c₂ : ℚ, d₁ ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ d₂ ∧
        ∃ b : Bool, ∀ x : ℚ, c₁ < x → x < c₂ → φ.eval (x : ℝ) = b
  | .pos P, d₁, d₂, hd => by
    by_cases hP : P = 0
    · subst hP; exact ⟨d₁, d₂, le_rfl, hd, le_rfl, false, fun x _ _ => by simp [SignFormula.eval]⟩
    · obtain ⟨c₁, c₂, h1, h12, h2, hfree⟩ := exists_root_free_subinterval P hP hd
      obtain ⟨b, hb⟩ := poly_sign_constant_on_root_free P h12 hfree
      exact ⟨c₁, c₂, h1, h12, h2, b, hb⟩
  | .zero P, d₁, d₂, hd => by
    by_cases hP : P = 0
    · subst hP; exact ⟨d₁, d₂, le_rfl, hd, le_rfl, true, fun x _ _ => by simp [SignFormula.eval]⟩
    · obtain ⟨c₁, c₂, h1, h12, h2, hfree⟩ := exists_root_free_subinterval P hP hd
      refine ⟨c₁, c₂, h1, h12, h2, false, fun x hx1 hx2 => ?_⟩
      simp only [SignFormula.eval, decide_eq_false_iff_not]
      exact hfree (x : ℝ) (by exact_mod_cast le_of_lt hx1) (by exact_mod_cast le_of_lt hx2)
  | .not φ, d₁, d₂, hd => by
    obtain ⟨c₁, c₂, h1, h12, h2, b, hb⟩ := φ.constant_on_subinterval hd
    exact ⟨c₁, c₂, h1, h12, h2, !b, fun x hx1 hx2 => by simp [SignFormula.eval, hb x hx1 hx2]⟩
  | .and φ ψ, d₁, d₂, hd => by
    obtain ⟨m₁, m₂, hm1, hm12, hm2, b₁, hb₁⟩ := φ.constant_on_subinterval hd
    obtain ⟨c₁, c₂, hc1, hc12, hc2, b₂, hb₂⟩ := ψ.constant_on_subinterval hm12
    refine ⟨c₁, c₂, le_trans hm1 hc1, hc12, le_trans hc2 hm2, b₁ && b₂, fun x hx1 hx2 => ?_⟩
    simp [SignFormula.eval, hb₁ x (lt_of_le_of_lt hc1 hx1) (lt_of_lt_of_le hx2 hc2), hb₂ x hx1 hx2]
  | .or φ ψ, d₁, d₂, hd => by
    obtain ⟨m₁, m₂, hm1, hm12, hm2, b₁, hb₁⟩ := φ.constant_on_subinterval hd
    obtain ⟨c₁, c₂, hc1, hc12, hc2, b₂, hb₂⟩ := ψ.constant_on_subinterval hm12
    refine ⟨c₁, c₂, le_trans hm1 hc1, hc12, le_trans hc2 hm2, b₁ || b₂, fun x hx1 hx2 => ?_⟩
    simp [SignFormula.eval, hb₁ x (lt_of_le_of_lt hc1 hx1) (lt_of_lt_of_le hx2 hc2), hb₂ x hx1 hx2]

/-- **Semialgebraic no-go:** no finite boolean combination of real polynomial sign conditions agrees
with `sigBit p (cylRatio x)` on any nonempty interval `(d₁, d₂) ⊆ [−1, 1]`. -/
theorem no_semialgebraic_sigBit {p : ℕ} (hp : p.Prime)
    {d₁ d₂ : ℚ} (h1 : -1 ≤ d₁) (h12 : d₁ < d₂) (h2 : d₂ ≤ 1)
    (φ : SignFormula) :
    ¬ ∀ x : ℚ, d₁ < x → x < d₂ → φ.eval (x : ℝ) = sigBit p (cylRatio x) := by
  intro hall
  obtain ⟨c₁, c₂, hc1, hc12, hc2, b, hb⟩ := φ.constant_on_subinterval h12
  -- Shrink slightly if needed so `d₁ < c₁' < c₂' < d₂`
  let c₁' : ℚ := (2 * c₁ + c₂) / 3
  let c₂' : ℚ := (c₁ + 2 * c₂) / 3
  have hc1' : c₁ < c₁' := by simp [c₁']; linarith
  have hc12' : c₁' < c₂' := by simp [c₁', c₂']; linarith
  have hc2' : c₂' < c₂ := by simp [c₂']; linarith
  obtain ⟨⟨x₀, hx0_lo, hx0_hi, hsig0⟩, ⟨x₁, hx1_lo, hx1_hi, hsig1⟩⟩ :=
    even_odd_dense_depths hp (by linarith) hc12' (by linarith)
  have he0 : b = false := by
    rw [← hb x₀ (lt_trans hc1' hx0_lo) (lt_trans hx0_hi hc2'),
      hall x₀ (lt_of_le_of_lt hc1 (lt_trans hc1' hx0_lo))
        (lt_of_lt_of_le (lt_trans hx0_hi hc2') hc2), hsig0]
  have he1 : b = true := by
    rw [← hb x₁ (lt_trans hc1' hx1_lo) (lt_trans hx1_hi hc2'),
      hall x₁ (lt_of_le_of_lt hc1 (lt_trans hc1' hx1_lo))
        (lt_of_lt_of_le (lt_trans hx1_hi hc2') hc2), hsig1]
  exact Bool.noConfusion (he0.symm.trans he1)

end

end ObeliskV6.Analysis.Substrate.InertValuationSignature
