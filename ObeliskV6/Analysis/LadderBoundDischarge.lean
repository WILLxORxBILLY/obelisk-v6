import ObeliskV6.Analysis.LadderBound

/-!
# Analysis — discharging the citations of `LadderBound`

Mathlib layer. Continues `Analysis.LadderBound`, whose `2ⁿ − 2` theorems take three cited Props:
`QuillenPolynomial`, `BocksteinExponentTwo`, `SqOneImage`. This file proves what can be proved of
them on bar cochains and restates the theorems with fewer hypotheses.

**Proved (no hypothesis):**
* `sum_dR_cons`, `pow_mul_eq_dR`: the averaging identity `Σₛ δh(s, x) = 2ⁿ h(x) − δ(Σₛ h(s, ·))(x)`
  on `(ℤ/2)ⁿ`, over any commutative ring; so `2ⁿ` kills every cocycle of positive degree.
* `rational_exact`: `H^{>0}((ℤ/2)ⁿ; ℚ) = 0`, which is half (1) of the citation behind
  `BocksteinExponentTwo` (Brown III, the iso `H^d(−; ℚ/ℤ) ≅ H^{d+1}(−; ℤ)`).
* `integral_pow_exact`: `2ⁿ` kills `H^{>0}((ℤ/2)ⁿ; ℤ)`.
* `coboundaryQ_mul_of_bock`: if `2e` kills integral cohomology in degree `d + 2` and the Bockstein
  of a `ℚ/ℤ` cocycle `f` is a mod-2 coboundary, `e · f` is a `ℚ/ℤ` coboundary.
* `bocksteinExponentTwoAt_le_one`: `BocksteinExponentTwo` at ranks `0` and `1`.
* `coboundaryQ_pow_of_bock`: at every rank `m`, `BocksteinExponentTwo` with `2ᵐ⁻¹ · f` in place
  of `f`.
* `bocksteinExponentTwo_iff`: `BocksteinExponentTwo ↔ IntegralExponentTwo`. The citation now
  stands only for the integral exponent (`2` kills `H^{≥2}((ℤ/2)ᵐ; ℤ)`, Künneth); the rational
  half is proved.

**With `QuillenPolynomial` alone** (no `BocksteinExponentTwo`), for a class whose Bockstein is not
a mod-2 coboundary and is one on every proper subgroup: `ladder_bound_bock`, `ladder_reading_bock`,
`ladder_unique_bock` (the Bocksteins agree, and `2ⁿ⁻¹ · (f − f')` is a coboundary); and
`ladder_bound_pow`, the bound for a class vanishing on every proper subgroup with `2ⁿ⁻¹ · f` not a
coboundary. **With Quillen and `SqOneImage`**: `ladder_exists_bock`.

**With `IntegralExponentTwo` in place of `BocksteinExponentTwo`**: `ladder_bound_integral`,
`ladder_unique_integral`, `ladder_exists_integral`.

**Still cited:** `QuillenPolynomial` and `SqOneImage` (both construct the cohomology ring, which
needs the Künneth/Eilenberg–Zilber comparison on bar cochains), and `IntegralExponentTwo` for
`m ≥ 2` (the same comparison over `ℤ`, where Tor terms appear).
-/

open Finset

namespace ObeliskV6.Analysis.LadderBoundDischarge

open ObeliskV6.Analysis.LadderBound

/-- The bar coboundary with trivial coefficients in any commutative ring; `dQ` and `dZ` are its
cases `ℚ` and `ℤ`. -/
def dR {A : Type*} [CommRing A] {n d : ℕ} (f : (Fin d → V n) → A) (g : Fin (d + 1) → V n) : A :=
  f (fun i => g i.succ) + ∑ j : Fin (d + 1), (-1 : A) ^ (j.val + 1) * f (Fin.contractNth j (· + ·) g)

theorem dQ_eq_dR {n d : ℕ} (f : QCochain n d) : dQ f = dR f := rfl

theorem dZ_eq_dR {n d : ℕ} (K : (Fin d → V n) → ℤ) : dZ K = dR K := rfl

theorem contract_cons_zero {n k : ℕ} (s : V n) (x : Fin (k + 1) → V n) :
    Fin.contractNth 0 (· + ·) (Fin.cons s x : Fin (k + 2) → V n) =
      Fin.cons (s + x 0) (fun i => x i.succ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]; simp
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]; simp

theorem contract_cons_succ {n k : ℕ} (s : V n) (x : Fin (k + 1) → V n) (j : Fin (k + 1)) :
    Fin.contractNth j.succ (· + ·) (Fin.cons s x : Fin (k + 2) → V n) =
      Fin.cons s (Fin.contractNth j (· + ·) x) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]; simp
  · rw [Fin.cons_succ]
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_lt _ _ _ _ h, ← Fin.succ_castSucc, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_eq _ _ _ _ h, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.cons_succ]

/-- Summing a cochain over its first slot. -/
def avg {A : Type*} [CommRing A] {n k : ℕ} (h : (Fin (k + 1) → V n) → A) : (Fin k → V n) → A :=
  fun x => ∑ s : V n, h (Fin.cons s x)

/-- **The averaging identity**: `Σₛ δh(s, x) = |G| · h(x) − δ(Σₛ h(s, ·))(x)`. -/
theorem sum_dR_cons {A : Type*} [CommRing A] {n k : ℕ} (h : (Fin (k + 1) → V n) → A)
    (x : Fin (k + 1) → V n) :
    ∑ s : V n, dR h (Fin.cons s x) = (Fintype.card (V n) : A) * h x - dR (avg h) x := by
  have e0 : ∀ s : V n, (fun i : Fin (k + 1) => (Fin.cons s x : Fin (k + 2) → V n) i.succ) = x :=
    fun s => funext fun i => Fin.cons_succ _ _ _
  have e1 : ∑ s : V n, h (Fin.cons (s + x 0) (fun i => x i.succ)) =
      ∑ s : V n, h (Fin.cons s (fun i => x i.succ)) :=
    Fintype.sum_equiv (Equiv.addRight (x 0)) _ _ (fun s => rfl)
  simp only [dR, avg, Fin.sum_univ_succ (n := k + 1), contract_cons_zero, contract_cons_succ, e0,
    Finset.sum_add_distrib, Fin.val_zero, Fin.val_succ, Finset.sum_const, card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, e1, Finset.sum_comm]
  simp only [← Finset.mul_sum, pow_succ]
  rw [← sub_eq_zero]
  simp only [Finset.mul_sum, sub_eq_add_neg]
  ring_nf
  simp


theorem card_V (n : ℕ) : Fintype.card (V n) = 2 ^ n := by simp [V]

/-- **`|G| = 2ⁿ` kills every cocycle of positive degree**, over any commutative ring:
`2ⁿ · h = δ(Σₛ h(s, ·))`. -/
theorem pow_mul_eq_dR {A : Type*} [CommRing A] {n k : ℕ} {h : (Fin (k + 1) → V n) → A}
    (hh : ∀ g, dR h g = 0) (x : Fin (k + 1) → V n) : (2 ^ n : A) * h x = dR (avg h) x := by
  have := sum_dR_cons h x
  simp only [hh, Finset.sum_const_zero, card_V, Nat.cast_pow, Nat.cast_ofNat] at this
  linear_combination -this

theorem dR_const_mul {A : Type*} [CommRing A] {n d : ℕ} (a : A) (f : (Fin d → V n) → A)
    (g : Fin (d + 1) → V n) : dR (fun x => a * f x) g = a * dR f g := by
  unfold dR
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dR_add {A : Type*} [CommRing A] {n d : ℕ} (f f' : (Fin d → V n) → A)
    (g : Fin (d + 1) → V n) : dR (fun x => f x + f' x) g = dR f g + dR f' g := by
  simp only [dR, mul_add, Finset.sum_add_distrib]; ring

theorem dR_sub {A : Type*} [CommRing A] {n d : ℕ} (f f' : (Fin d → V n) → A)
    (g : Fin (d + 1) → V n) : dR (fun x => f x - f' x) g = dR f g - dR f' g := by
  simp only [dR, mul_sub, Finset.sum_sub_distrib]; ring

theorem dR_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {n d : ℕ}
    (f : (Fin d → V n) → A) (g : Fin (d + 1) → V n) : dR (fun x => φ (f x)) g = φ (dR f g) := by
  simp [dR, map_add, map_sum, map_mul, map_pow, map_neg, map_one]

/-- `δδ = 0` over `ℤ` (from `dQ_dQ`, through `ℤ ⊂ ℚ`). -/
theorem dZ_dZ {n d : ℕ} (K : (Fin d → V n) → ℤ) (g : Fin (d + 2) → V n) : dZ (dZ K) g = 0 := by
  have h : ((dZ (dZ K) g : ℤ) : ℚ) = 0 := by
    have e : (fun x => ((dZ K x : ℤ) : ℚ)) = dQ (fun x => (K x : ℚ)) := by
      funext x; rw [dQ_cast]
    rw [← dQ_cast, e, dQ_dQ]
  exact_mod_cast h

/-! ## Rational cohomology vanishes: `H^{>0}((ℤ/2)ⁿ; ℚ) = 0` -/

/-- **Every rational cocycle of positive degree is a coboundary** (averaging; proved). This is
half (1) of the citation behind `BocksteinExponentTwo`. -/
theorem rational_exact {n k : ℕ} {h : QCochain n (k + 1)} (hh : ∀ g, dQ h g = 0) :
    ∃ β : QCochain n k, ∀ x, h x = dQ β x := by
  refine ⟨fun y => (2 ^ n : ℚ)⁻¹ * avg h y, fun x => ?_⟩
  rw [dQ_eq_dR, dR_const_mul, ← pow_mul_eq_dR hh x, ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]

/-- An integral cocycle. -/
def CocycleZ {n d : ℕ} (z : (Fin d → V n) → ℤ) : Prop := ∀ g, dZ z g = 0

/-- **`2ⁿ` kills integral cohomology of `(ℤ/2)ⁿ` in positive degree** (averaging; proved). -/
theorem integral_pow_exact {n k : ℕ} {z : (Fin (k + 1) → V n) → ℤ} (hz : CocycleZ z) :
    ∃ c : (Fin k → V n) → ℤ, ∀ x, (2 ^ n : ℤ) * z x = dZ c x :=
  ⟨avg z, fun x => pow_mul_eq_dR hz x⟩

/-! ## The integral input, and `BocksteinExponentTwo` from it -/

/-- **Integral cohomology of `(ℤ/2)ᵐ` in degree `k + 2` is killed by `N`.** -/
def IntegralKilled (m k : ℕ) (N : ℤ) : Prop :=
  ∀ z : (Fin (k + 2) → V m) → ℤ, CocycleZ z → ∃ c : (Fin (k + 1) → V m) → ℤ,
    ∀ x, N * z x = dZ c x

/-- **Cited (Künneth): integral cohomology of `(ℤ/2)ᵐ` in positive degree has exponent 2.**
A. Adem and R. J. Milgram, *Cohomology of Finite Groups*, 2nd ed., Springer 2004 (Künneth formula
for integral cohomology of a product). Stated on integral bar cochains, in degrees `≥ 2` (degree
`1` is `Hom((ℤ/2)ᵐ, ℤ) = 0`). This is half (2) of the citation behind `BocksteinExponentTwo`;
half (1) is `rational_exact`, proved. `bocksteinExponentTwo_iff` shows the two Props are
equivalent, so nothing is lost by citing this one instead. Proved here for `m ≤ 1`
(`integralExponentTwoAt_le_one`). -/
def IntegralExponentTwo : Prop := ∀ m k, IntegralKilled m k 2

theorem integralKilled_pow (m k : ℕ) : IntegralKilled m k (2 ^ m) :=
  fun _ hz => integral_pow_exact hz

theorem integralKilled_of_dvd {m k : ℕ} {N N' : ℤ} (h : IntegralKilled m k N) (hd : N ∣ N') :
    IntegralKilled m k N' := by
  intro z hz
  obtain ⟨c, hc⟩ := h z hz
  obtain ⟨a, rfl⟩ := hd
  refine ⟨fun x => a * c x, fun x => ?_⟩
  rw [dZ_eq_dR, dR_const_mul, ← dZ_eq_dR, ← hc]; ring

/-- The integral coboundary of a `ℚ/ℤ` cocycle is an integral cocycle. -/
theorem cocycleZ_floor {n d : ℕ} {f : QCochain n d} (hf : CocycleQ f) :
    CocycleZ (fun x => ⌊dQ f x⌋) := by
  intro g
  have h0 : (dZ (fun x => ⌊dQ f x⌋) g : ℚ) = 0 := by
    rw [← dQ_cast, floor_dQ hf, dQ_dQ]
  exact_mod_cast h0

/-- **The Bockstein, with the integral exponent as input.** If integral cohomology in degree
`d + 2` is killed by `2e`, and the Bockstein of the `ℚ/ℤ` cocycle `f` is a mod-2 coboundary,
then `e · f` is a `ℚ/ℤ` coboundary. -/
theorem coboundaryQ_mul_of_bock {m d : ℕ} {e : ℤ} (hK : IntegralKilled m d (2 * e))
    {f : QCochain m (d + 1)} (hf : CocycleQ f) (hb : CoboundaryB (bock f)) :
    CoboundaryQ (fun x => (e : ℚ) * f x) := by
  obtain ⟨b, hb⟩ := hb
  set K : (Fin (d + 2) → V m) → ℤ := fun x => ⌊dQ f x⌋ with hKdef
  set bt : (Fin (d + 1) → V m) → ℤ := fun x => ((b x).val : ℤ) with hbt
  have hbtb : (fun x => ((bt x : ℤ) : ZMod 2)) = b := by
    funext x; simp [hbt]
  have hdvd : ∀ g, (2 : ℤ) ∣ K g - dZ bt g := by
    intro g
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    rw [Int.cast_sub, ← dB_cast, hbtb, ← hb g]
    simp [bock, hKdef]
  set K' : (Fin (d + 2) → V m) → ℤ := fun g => (K g - dZ bt g) / 2 with hK'
  have h2K' : ∀ g, 2 * K' g = K g - dZ bt g := fun g => Int.mul_ediv_cancel' (hdvd g)
  have hK'c : CocycleZ K' := by
    intro g
    have : 2 * dZ K' g = 0 := by
      rw [dZ_eq_dR, ← dR_const_mul, ← dZ_eq_dR]
      have e : (fun x => 2 * K' x) = fun x => K x - dZ bt x := funext h2K'
      rw [e, dZ_eq_dR, dR_sub, ← dZ_eq_dR, ← dZ_eq_dR, cocycleZ_floor hf g, dZ_dZ]; simp
    omega
  obtain ⟨c, hc⟩ := hK K' hK'c
  -- `e · K = δ(e · bt + c)`
  have heK : ∀ g, e * K g = dZ (fun x => e * bt x + c x) g := by
    intro g
    rw [dZ_eq_dR, dR_add, dR_const_mul, ← dZ_eq_dR, ← dZ_eq_dR, ← hc g]
    linear_combination (-e) * h2K' g
  set f' : QCochain m (d + 1) := fun x => (e : ℚ) * f x - ((e * bt x + c x : ℤ) : ℚ) with hf'
  have hf'c : ∀ g, dQ f' g = 0 := by
    intro g
    have hfl : dQ f g = (K g : ℚ) := (congrFun (floor_dQ hf) g).symm
    have hm := dR_map (Int.castRingHom ℚ) (fun x => e * bt x + c x) g
    simp only [eq_intCast] at hm
    rw [dQ_eq_dR, dR_sub, dR_const_mul, ← dQ_eq_dR, hfl, hm, ← dZ_eq_dR, ← heK g]
    simp
  obtain ⟨β, hβ⟩ := rational_exact hf'c
  refine ⟨β, fun x => e * bt x + c x, fun x => ?_⟩
  have := hβ x
  simp only [hf'] at this
  linarith

/-- `BocksteinExponentTwo` at one rank `m`. -/
def BocksteinExponentTwoAt (m : ℕ) : Prop :=
  ∀ d (f : QCochain m (d + 1)), CocycleQ f → CoboundaryB (bock f) → CoboundaryQ f

theorem bocksteinExponentTwo_iff_at : BocksteinExponentTwo ↔ ∀ m, BocksteinExponentTwoAt m :=
  Iff.rfl

theorem bocksteinExponentTwoAt_of_killed {m : ℕ} (h : ∀ d, IntegralKilled m d 2) :
    BocksteinExponentTwoAt m := by
  intro d f hf hb
  have := coboundaryQ_mul_of_bock (e := 1) (by simpa using h d) hf hb
  simpa using this

/-- **`BocksteinExponentTwo` from the integral exponent** (the rational half is proved). -/
theorem bocksteinExponentTwo_of_integral (h : IntegralExponentTwo) : BocksteinExponentTwo :=
  fun m => bocksteinExponentTwoAt_of_killed (h m)

/-- **And back**: `BocksteinExponentTwo` gives the integral exponent. -/
theorem integral_of_bocksteinExponentTwo (h : BocksteinExponentTwo) : IntegralExponentTwo := by
  intro m k z hz
  -- `z = δβ` over `ℚ`
  obtain ⟨β, hβ⟩ := rational_exact (h := fun x => (z x : ℚ)) (fun g => by
    rw [dQ_cast, hz g, Int.cast_zero])
  have hβz : ∀ x, dQ β x = z x := fun x => (hβ x).symm
  have h2c : CocycleQ (fun x => 2 * β x) := fun g =>
    ⟨2 * z g, by rw [dQ_eq_dR, dR_const_mul, ← dQ_eq_dR, hβz]; push_cast; ring⟩
  have h2b : CoboundaryB (bock (fun x => 2 * β x)) := by
    refine ⟨0, fun g => ?_⟩
    have : dQ (fun x => 2 * β x) g = ((2 * z g : ℤ) : ℚ) := by
      rw [dQ_eq_dR, dR_const_mul, ← dQ_eq_dR, hβz]; push_cast; ring
    simp only [bock, this, Int.floor_intCast]
    have h0 : dB (0 : BCochain m (k + 1)) g = 0 := by simp [dB]
    rw [h0]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  obtain ⟨γ, c, hγ⟩ := h m k _ h2c h2b
  refine ⟨c, fun x => ?_⟩
  have e : (fun y => 2 * β y) = fun y => dQ γ y + (c y : ℚ) := funext hγ
  have : ((2 * z x : ℤ) : ℚ) = dZ c x := by
    have h1 : dQ (fun y => 2 * β y) x = ((2 * z x : ℤ) : ℚ) := by
      rw [dQ_eq_dR, dR_const_mul, ← dQ_eq_dR, hβz]; push_cast; ring
    rw [← h1, e, dQ_eq_dR, dR_add, ← dQ_eq_dR, ← dQ_eq_dR, dQ_dQ, zero_add, dQ_cast]
  exact_mod_cast this

/-- **The two cited Props are equivalent.** -/
theorem bocksteinExponentTwo_iff : BocksteinExponentTwo ↔ IntegralExponentTwo :=
  ⟨integral_of_bocksteinExponentTwo, bocksteinExponentTwo_of_integral⟩

/-- **`BocksteinExponentTwo` at ranks `0` and `1`, proved outright** (`2ᵐ ∣ 2`). -/
theorem bocksteinExponentTwoAt_le_one {m : ℕ} (hm : m ≤ 1) : BocksteinExponentTwoAt m := by
  refine bocksteinExponentTwoAt_of_killed fun d => integralKilled_of_dvd (integralKilled_pow m d) ?_
  interval_cases m <;> norm_num

/-- **For every rank, `2ᵐ⁻¹` in place of `1`, proved outright**: if the Bockstein of a `ℚ/ℤ`
cocycle on `(ℤ/2)ᵐ` is a mod-2 coboundary, then `2ᵐ⁻¹ · f` is a `ℚ/ℤ` coboundary. -/
theorem coboundaryQ_pow_of_bock {m d : ℕ} {f : QCochain m (d + 1)} (hf : CocycleQ f)
    (hb : CoboundaryB (bock f)) : CoboundaryQ (fun x => (2 : ℚ) ^ (m - 1) * f x) := by
  have hK : IntegralKilled m d (2 * 2 ^ (m - 1)) :=
    integralKilled_of_dvd (integralKilled_pow m d) (by
      rcases m with _ | m
      · norm_num
      · rw [Nat.add_sub_cancel, ← pow_succ'])
  simpa using coboundaryQ_mul_of_bock hK hf hb


theorem not_coboundaryB_of_pow {m d : ℕ} {f : QCochain m (d + 1)} (hf : CocycleQ f)
    (h : ¬ CoboundaryQ (fun x => (2 : ℚ) ^ (m - 1) * f x)) : ¬ CoboundaryB (bock f) :=
  fun hb => h (coboundaryQ_pow_of_bock hf hb)

/-! ## The ladder theorems with `QuillenPolynomial` alone -/

/-- **Seen by no proper subgroup, through the Bockstein**: every restriction to a proper subgroup
has Bockstein a mod-2 coboundary. Implied by `VanishesOnProper`. -/
def BockVanishesOnProper {n d : ℕ} (f : QCochain n (d + 1)) : Prop :=
  ∀ (m : ℕ) (φ : V m →+ V n), ¬ Function.Surjective φ → CoboundaryB (bock (pullQ φ f))

theorem bockVanishesOnProper_of {n d : ℕ} {f : QCochain n (d + 1)} (h : VanishesOnProper f) :
    BockVanishesOnProper f :=
  fun m φ hφ => bock_coboundary (h m φ hφ)

section Quillen

variable {Θ : Reading} (hQ : QuillenPolynomial Θ)
include hQ

/-- The reading of a class whose Bockstein is nonzero and vanishes on every proper subgroup:
nonzero, homogeneous of degree `d + 2`, divisible by every nonzero form. No `BocksteinExponentTwo`. -/
theorem reading_essential_bock {n d : ℕ} {f : QCochain n (d + 1)} (hf : CocycleQ f)
    (hvan : BockVanishesOnProper f) (hnz : ¬ CoboundaryB (bock f)) :
    Θ n (d + 2) (bock f) ≠ 0 ∧ (Θ n (d + 2) (bock f)).IsHomogeneous (d + 2) ∧
      ∀ v : V n, v ≠ 0 → form v ∣ Θ n (d + 2) (bock f) := by
  obtain ⟨hhom, -, hzero, hnat⟩ := hQ
  have hc : CocycleB (bock f) := bock_cocycle hf
  refine ⟨fun h => hnz ((hzero n (d + 1) _ hc).1 h), hhom _ _ _ hc, ?_⟩
  intro v hv
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hp1 : v p = 1 := zmod2_eq_one hp
  have hcb : CoboundaryB (pullB (proj v p) (bock f)) := by
    rw [← bock_pull]; exact hvan n (proj v p) (proj_not_surjective hp1)
  have hcc : CocycleB (pullB (proj v p) (bock f)) := by
    rw [← bock_pull]; exact bock_cocycle (cocycleQ_pull (proj v p) hf)
  have h0 := (hzero n (d + 1) _ hcc).2 hcb
  rw [hnat n n (d + 2) (proj v p) _ hc] at h0
  exact form_dvd_of_pullPoly h0

/-- **The `2ⁿ − 2` bound, with Quillen alone**: a `ℚ/ℤ` cocycle on `(ℤ/2)ⁿ` whose Bockstein is
not a mod-2 coboundary, and is one on every proper subgroup, has degree at least `2ⁿ − 2`. -/
theorem ladder_bound_bock {n d : ℕ} {f : QCochain n (d + 1)} (hf : CocycleQ f)
    (hvan : BockVanishesOnProper f) (hnz : ¬ CoboundaryB (bock f)) : 2 ^ n - 2 ≤ d + 1 := by
  obtain ⟨hP, hhom, hdiv⟩ := reading_essential_bock hQ hf hvan hnz
  have := degree_bound hP hdiv
  rw [hhom.totalDegree hP] at this
  omega

/-- **The `2ⁿ − 2` bound, with Quillen alone, for classes**: a `ℚ/ℤ` class that vanishes on every
proper subgroup and with `2ⁿ⁻¹ · f` not a coboundary has degree at least `2ⁿ − 2`. At `n ≤ 1`
(`2ⁿ⁻¹ = 1`) this is `ladder_bound` with no `BocksteinExponentTwo`. -/
theorem ladder_bound_pow {n d : ℕ} {f : QCochain n (d + 1)} (hf : CocycleQ f)
    (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ (fun x => (2 : ℚ) ^ (n - 1) * f x)) :
    2 ^ n - 2 ≤ d + 1 :=
  ladder_bound_bock hQ hf (bockVanishesOnProper_of hvan) (not_coboundaryB_of_pow hf hnz)

/-- **In degree `2ⁿ − 2` the Bockstein reads as `L`, with Quillen alone.** -/
theorem ladder_reading_bock {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : BockVanishesOnProper f) (hnz : ¬ CoboundaryB (bock f)) :
    Θ n (d + 2) (bock f) = L n := by
  obtain ⟨hP, hhom, hdiv⟩ := reading_essential_bock hQ hf hvan hnz
  have h2 : d + 2 = 2 ^ n - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  exact eq_L hP h2 hhom hdiv

/-- **Uniqueness in degree `2ⁿ − 2`, with Quillen alone**: two such classes have the same
Bockstein up to a mod-2 coboundary, and `2ⁿ⁻¹ · (f − f')` is a `ℚ/ℤ` coboundary. -/
theorem ladder_unique_bock {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f f' : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : BockVanishesOnProper f) (hnz : ¬ CoboundaryB (bock f))
    (hf' : CocycleQ f') (hvan' : BockVanishesOnProper f') (hnz' : ¬ CoboundaryB (bock f')) :
    CoboundaryB (bock (f - f')) ∧ CoboundaryQ (fun x => (2 : ℚ) ^ (n - 1) * (f - f') x) := by
  have hr := ladder_reading_bock hQ hd hf hvan hnz
  have hr' := ladder_reading_bock hQ hd hf' hvan' hnz'
  have hs := cocycleQ_sub hf hf'
  have hb : CoboundaryB (bock (f - f')) := by
    refine (hQ.2.2.1 n (d + 1) _ (bock_cocycle hs)).1 ?_
    rw [bock_sub hf hf', hQ.2.1 n (d + 2) _ _ (bock_cocycle hf) (bock_cocycle hf'), hr, hr',
      CharTwo.add_self_eq_zero]
  exact ⟨hb, coboundaryQ_pow_of_bock hs hb⟩

/-- **Existence for every `n ≥ 2`, with Quillen and `SqOneImage`** (no `BocksteinExponentTwo`):
a `ℚ/ℤ` cocycle in degree `2ⁿ − 2`, not a coboundary, whose Bockstein reads as `L` and is not a
mod-2 coboundary, and which on every proper subgroup has Bockstein a mod-2 coboundary and is
killed, up to a coboundary, by `2ᵐ⁻¹`. -/
theorem ladder_exists_bock (hS : SqOneImage Θ) {n d : ℕ} (hn : 2 ≤ n)
    (hd : d + 1 = 2 ^ n - 2) :
    ∃ f : QCochain n (d + 1), CocycleQ f ∧ BockVanishesOnProper f ∧
      (∀ (m : ℕ) (φ : V m →+ V n), ¬ Function.Surjective φ →
        CoboundaryQ (fun x => (2 : ℚ) ^ (m - 1) * pullQ φ f x)) ∧
      ¬ CoboundaryQ f ∧ ¬ CoboundaryB (bock f) ∧ Θ n (d + 2) (bock f) = L n := by
  obtain ⟨-, -, hzero, hnat⟩ := hQ
  have h2 : d + 2 = 2 ^ n - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have hhom : (L n).IsHomogeneous (d + 2) := by rw [h2]; exact L_isHomogeneous n
  obtain ⟨f, hf, hfL⟩ := hS n d (L n) hhom (Sq1_L hn)
  have hvan : BockVanishesOnProper f := by
    intro m φ hφ
    rw [bock_pull]
    have hc : CocycleB (pullB φ (bock f)) := by
      rw [← bock_pull]; exact bock_cocycle (cocycleQ_pull φ hf)
    refine (hzero m (d + 1) _ hc).1 ?_
    rw [hnat n m (d + 2) φ _ (bock_cocycle hf), hfL, pullPoly_L φ hφ]
  have hnzb : ¬ CoboundaryB (bock f) := by
    intro hcb
    have := (hzero n (d + 1) _ (bock_cocycle hf)).2 hcb
    rw [hfL] at this
    exact L_ne_zero n this
  refine ⟨f, hf, hvan, fun m φ hφ => coboundaryQ_pow_of_bock (cocycleQ_pull φ hf) (hvan m φ hφ),
    fun hcb => hnzb (bock_coboundary hcb), hnzb, hfL⟩

end Quillen

/-! ## The original theorems, with `IntegralExponentTwo` in place of `BocksteinExponentTwo` -/

theorem ladder_bound_integral {Θ : Reading} (hQ : QuillenPolynomial Θ) (hI : IntegralExponentTwo)
    {n d : ℕ} {f : QCochain n (d + 1)} (hf : CocycleQ f) (hvan : VanishesOnProper f)
    (hnz : ¬ CoboundaryQ f) : 2 ^ n - 2 ≤ d + 1 :=
  ladder_bound hQ (bocksteinExponentTwo_of_integral hI) hf hvan hnz

theorem ladder_unique_integral {Θ : Reading} (hQ : QuillenPolynomial Θ) (hI : IntegralExponentTwo)
    {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f f' : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f)
    (hf' : CocycleQ f') (hvan' : VanishesOnProper f') (hnz' : ¬ CoboundaryQ f') :
    CoboundaryQ (f - f') :=
  ladder_unique hQ (bocksteinExponentTwo_of_integral hI) hd hf hvan hnz hf' hvan' hnz'

theorem ladder_exists_integral {Θ : Reading} (hQ : QuillenPolynomial Θ) (hI : IntegralExponentTwo)
    (hS : SqOneImage Θ) {n d : ℕ} (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
    ∃ f : QCochain n (d + 1), CocycleQ f ∧ VanishesOnProper f ∧ ¬ CoboundaryQ f ∧
      Θ n (d + 2) (bock f) = L n :=
  ladder_exists hQ (bocksteinExponentTwo_of_integral hI) hS hn hd

end ObeliskV6.Analysis.LadderBoundDischarge
