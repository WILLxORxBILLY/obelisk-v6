import ObeliskV6.Analysis.Substrate.InertValuationSignature

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.InertValuationSignature`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.InertValuationSignature — `ObeliskV6/Analysis/Substrate/InertValuationSignature.lean` -/

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.vp : ℕ → ℚ → ℤ :=
fun (p : ℕ) (q : ℚ) => (↑(multiplicity p q.num.natAbs) : ℤ) - (↑(multiplicity p q.den) : ℤ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.vp

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit : ℕ → ℚ → Bool :=
fun (p : ℕ) (q : ℚ) => decide (ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p q % 2 ≠ 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_mul

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_mul {p : ℕ} (hp : Nat.Prime p) {x y : ℚ} (hx : x ≠ 0)
  (hy : y ≠ 0) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p (x * y) =
    ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p x +
      ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_mul

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_div

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_div {p : ℕ} (hp : Nat.Prime p) {x y : ℚ} (hx : x ≠ 0)
  (hy : y ≠ 0) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p (x / y) =
    ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p x -
      ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_div

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_pow

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_pow {p : ℕ} (hp : Nat.Prime p) {x : ℚ} (hx : x ≠ 0) (k : ℕ) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p (x ^ k) =
    (↑k : ℤ) * ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_pow

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_prime_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_prime_self

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_prime_self {p : ℕ} (hp : Nat.Prime p) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p (↑p : ℚ) = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_prime_self

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_prime_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_prime_ne

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_prime_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
  (hne : q ≠ p) : ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p (↑q : ℚ) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_prime_ne

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_int_of_not_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_int_of_not_dvd

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_int_of_not_dvd {p : ℕ} (hp : Nat.Prime p) {m : ℤ}
  (hnd : ¬(↑p : ℤ) ∣ m) : ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p (↑m : ℚ) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_int_of_not_dvd

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit_mul_xor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit_mul_xor

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit_mul_xor {p : ℕ} (hp : Nat.Prime p) {x y : ℚ} (hx : x ≠ 0)
  (hy : y ≠ 0) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p (x * y) =
    (ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p x ^^
      ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit_mul_xor

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_compose_xor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_compose_xor

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_compose_xor {p : ℕ} (hp : Nat.Prime p) {x y : ℚ}
  (hx1 : 1 - x ≠ 0) (hx2 : 1 + x ≠ 0) (hy1 : 1 - y ≠ 0) (hy2 : 1 + y ≠ 0) (hxy : 1 + x * y ≠ 0) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p
      (ObeliskV6.Bridges.SetpointRatio.cylRatio ((x + y) / (1 + x * y))) =
    (ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p (ObeliskV6.Bridges.SetpointRatio.cylRatio x) ^^
      ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p (ObeliskV6.Bridges.SetpointRatio.cylRatio y))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_compose_xor

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm : ℚ → ℚ → Prop :=
fun (d e : ℚ) => ∃ (u : ℚ) (v : ℚ), e = u * u - d * (v * v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.isNorm_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.isNorm_mul

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.isNorm_mul (d e₁ e₂ : ℚ)
  (h₁ : ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm d e₁)
  (h₂ : ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm d e₂) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm d (e₁ * e₂)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.isNorm_mul

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_int_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_int_dvd

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_int_dvd {p : ℕ} (hp : Nat.Prime p) (d : ℤ)
  (hinert : ∀ (z : ZMod p), z * z ≠ (↑d : ZMod p)) (a b : ℤ) (hdvd : (↑p : ℤ) ∣ a * a - d * (b * b)) :
  (↑p : ℤ) ∣ a ∧ (↑p : ℤ) ∣ b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_int_dvd

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_even_vp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_even_vp

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_even_vp {p : ℕ} (hp : Nat.Prime p) (d : ℤ)
  (hinert : ∀ (z : ZMod p), z * z ≠ (↑d : ZMod p)) {e : ℚ} (he : e ≠ 0)
  (hnorm : ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm (↑d : ℚ) e) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p e % 2 = 0 ∧
    ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p e = false
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.inert_even_vp

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.two_inert_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.two_inert_primes

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.two_inert_primes :
  (∀ (z : ZMod 3), z * z ≠ 2) ∧
    (∀ (z : ZMod 5), z * z ≠ 2) ∧
      (∀ (z : ZMod 11), z * z ≠ 2) ∧
        (∀ (z : ZMod 13), z * z ≠ 2) ∧ (∀ (z : ZMod 19), z * z ≠ 2) ∧ ∀ (z : ZMod 29), z * z ≠ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.two_inert_primes

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal : {n : ℕ} → (Fin n → ℕ) → (Fin n → Bool) → ℚ :=
fun {n : ℕ} (p : Fin n → ℕ) (s : Fin n → Bool) => ∏ i : Fin n, if s i = true then (↑(p i) : ℚ) else 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.sigVec : {n : ℕ} → (Fin n → ℕ) → ℚ → Fin n → Bool :=
fun {n : ℕ} (p : Fin n → ℕ) (e : ℚ) (i : Fin n) => ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit (p i) e
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.sigVec

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal_pos

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal_pos {n : ℕ} (p : Fin n → ℕ)
  (hp : ∀ (i : Fin n), Nat.Prime (p i)) (s : Fin n → Bool) :
  0 < ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal_pos

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_finset_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_finset_prod

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_finset_prod.{u_1} {ι : Type u_1} [DecidableEq ι] {p : ℕ}
  (hp : Nat.Prime p) (S : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ S, f i ≠ 0) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p (∏ i ∈ S, f i) =
    ∑ i ∈ S, ObeliskV6.Analysis.Substrate.InertValuationSignature.vp p (f i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_finset_prod

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_familyVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_familyVal

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_familyVal {n : ℕ} (p : Fin n → ℕ)
  (hp : ∀ (i : Fin n), Nat.Prime (p i)) (hinj : Function.Injective p) (s : Fin n → Bool) (i : Fin n) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.vp (p i)
      (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s) =
    if s i = true then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.vp_familyVal

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.sigVec_familyVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.sigVec_familyVal

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.sigVec_familyVal {n : ℕ} (p : Fin n → ℕ)
  (hp : ∀ (i : Fin n), Nat.Prime (p i)) (hinj : Function.Injective p) (s : Fin n → Bool) {t : ℚ} (ht : t ≠ 0) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.sigVec p
      (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s * (t * t)) =
    s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.sigVec_familyVal

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.family_isNorm_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.family_isNorm_iff

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.family_isNorm_iff {n : ℕ} (p : Fin n → ℕ)
  (hp : ∀ (i : Fin n), Nat.Prime (p i)) (hinj : Function.Injective p)
  (hinert : ∀ (i : Fin n) (z : ZMod (p i)), z * z ≠ 2) :
  (∀ (s : Fin n → Bool) {t : ℚ},
      t ≠ 0 →
        (ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm 2
            (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s * (t * t)) ↔
          s = fun (x : Fin n) => false)) ∧
    ∀ (s s' : Fin n → Bool) {t₁ t₂ : ℚ},
      t₁ ≠ 0 →
        t₂ ≠ 0 →
          (ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm 2
              (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s * (t₁ * t₁) *
                (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s' * (t₂ * t₂))) ↔
            s = s')
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.family_isNorm_iff

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.future_compat_iff_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.future_compat_iff_eq

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.future_compat_iff_eq {n : ℕ} (p : Fin n → ℕ)
  (hp : ∀ (i : Fin n), Nat.Prime (p i)) (hinj : Function.Injective p)
  (hinert : ∀ (i : Fin n) (z : ZMod (p i)), z * z ≠ 2) (s s' : Fin n → Bool) {t₁ t₂ : ℚ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
  (∀ (q : Fin n → Bool),
      ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm 2
          (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s * (t₁ * t₁) *
            (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p q * (1 * 1))) ↔
        ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm 2
          (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s' * (t₂ * t₂) *
            (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p q * (1 * 1)))) ↔
    s = s'
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.future_compat_iff_eq

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.family_memory_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.family_memory_lower

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.family_memory_lower {n : ℕ} {M : Type} [Fintype M] (p : Fin n → ℕ)
  (hp : ∀ (i : Fin n), Nat.Prime (p i)) (hinj : Function.Injective p)
  (hinert : ∀ (i : Fin n) (z : ZMod (p i)), z * z ≠ 2) (mem : (Fin n → Bool) → M)
  (hsuff :
    ∀ (s s' : Fin n → Bool),
      mem s = mem s' →
        ∀ (q : Fin n → Bool),
          ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm 2
              (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s * (1 * 1) *
                (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p q * (1 * 1))) ↔
            ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm 2
              (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s' * (1 * 1) *
                (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p q * (1 * 1)))) :
  2 ^ n ≤ Fintype.card M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.family_memory_lower

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.partner_reads_coordinate_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.partner_reads_coordinate_bit

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.partner_reads_coordinate_bit {n : ℕ} (p : Fin n → ℕ)
  (hp : ∀ (j : Fin n), Nat.Prime (p j)) (hinj : Function.Injective p) (i : Fin n) (q : ℤ)
  (hq_inert : ∀ (z : ZMod (p i)), z * z ≠ (↑q : ZMod (p i)))
  (hq_split : ∀ (j : Fin n), j ≠ i → ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm (↑q : ℚ) (↑(p j) : ℚ))
  (s : Fin n → Bool) {t : ℚ} (ht : t ≠ 0) :
  ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm (↑q : ℚ)
      (ObeliskV6.Analysis.Substrate.InertValuationSignature.familyVal p s * (t * t)) ↔
    s i = false
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.partner_reads_coordinate_bit

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.partner41 : {Θ : Type} → Θ → Obelisk.Pt ℚ Θ :=
fun {Θ : Type} (θ : Θ) => { r := 1, θ := θ, h := 1 / 21 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.partner41

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.partner73 : {Θ : Type} → Θ → Obelisk.Pt ℚ Θ :=
fun {Θ : Type} (θ : Θ) => { r := 1, θ := θ, h := 1 / 37 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.partner73

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.native_41_73_partners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.native_41_73_partners

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.native_41_73_partners {Θ : Type} (θ : Θ) :
  Obelisk.IsCell (ObeliskV6.Analysis.Substrate.InertValuationSignature.partner41 θ) ∧
    ObeliskV6.Bridges.SetpointRatio.setpointRatio (ObeliskV6.Analysis.Substrate.InertValuationSignature.partner41 θ) =
        41 ∧
      (∀ (z : ZMod 3), z * z ≠ 41) ∧
        ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm 41 5 ∧
          Obelisk.IsCell (ObeliskV6.Analysis.Substrate.InertValuationSignature.partner73 θ) ∧
            ObeliskV6.Bridges.SetpointRatio.setpointRatio
                  (ObeliskV6.Analysis.Substrate.InertValuationSignature.partner73 θ) =
                73 ∧
              (∀ (z : ZMod 5), z * z ≠ 73) ∧ ObeliskV6.Analysis.Substrate.InertValuationSignature.IsNorm 73 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.native_41_73_partners

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.depthOfRatio : ℚ → ℚ :=
fun (r : ℚ) => (r - 1) / (r + 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.depthOfRatio

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_depthOfRatio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_depthOfRatio

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_depthOfRatio {r : ℚ} (hr : 0 < r) :
  ObeliskV6.Bridges.SetpointRatio.cylRatio (ObeliskV6.Analysis.Substrate.InertValuationSignature.depthOfRatio r) = r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.cylRatio_depthOfRatio

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.even_odd_dense_depths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.even_odd_dense_depths

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.even_odd_dense_depths {p : ℕ} (hp : Nat.Prime p) {d₁ d₂ : ℚ}
  (h1 : -1 ≤ d₁) (h12 : d₁ < d₂) (h2 : d₂ ≤ 1) :
  (∃ (x₀ : ℚ),
      d₁ < x₀ ∧
        x₀ < d₂ ∧
          ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p (ObeliskV6.Bridges.SetpointRatio.cylRatio x₀) =
            false) ∧
    ∃ (x₁ : ℚ),
      d₁ < x₁ ∧
        x₁ < d₂ ∧
          ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p (ObeliskV6.Bridges.SetpointRatio.cylRatio x₁) =
            true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.even_odd_dense_depths

/--
info: inductive ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula : Type
number of parameters: 0
constructors:
ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.pos : Polynomial ℝ →
  ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula
ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.zero : Polynomial ℝ →
  ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula
ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.not : ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula →
  ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula
ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.and : ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula →
  ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula →
    ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula
ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.or : ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula →
  ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula →
    ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula

/--
info: def ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.eval : ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula →
  ℝ → Bool :=
fun (x : ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula) (x_1 : ℝ) =>
  ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.brecOn (motive :=
    fun (x : ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula) => ℝ → Bool) x
    ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.eval._f x_1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.eval

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.constant_on_subinterval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.constant_on_subinterval

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.constant_on_subinterval
  (φ : ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula) {d₁ d₂ : ℚ} :
  d₁ < d₂ →
    ∃ (c₁ : ℚ) (c₂ : ℚ), d₁ ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ d₂ ∧ ∃ (b : Bool), ∀ (x : ℚ), c₁ < x → x < c₂ → φ.eval (↑x : ℝ) = b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula.constant_on_subinterval

/--
info: 'ObeliskV6.Analysis.Substrate.InertValuationSignature.no_semialgebraic_sigBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.InertValuationSignature.no_semialgebraic_sigBit

/--
info: ObeliskV6.Analysis.Substrate.InertValuationSignature.no_semialgebraic_sigBit {p : ℕ} (hp : Nat.Prime p) {d₁ d₂ : ℚ}
  (h1 : -1 ≤ d₁) (h12 : d₁ < d₂) (h2 : d₂ ≤ 1) (φ : ObeliskV6.Analysis.Substrate.InertValuationSignature.SignFormula) :
  ¬∀ (x : ℚ),
      d₁ < x →
        x < d₂ →
          φ.eval (↑x : ℝ) =
            ObeliskV6.Analysis.Substrate.InertValuationSignature.sigBit p (ObeliskV6.Bridges.SetpointRatio.cylRatio x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.InertValuationSignature.no_semialgebraic_sigBit
