import Obelisk.Readings.Observability

/-!
# Reading: Core Lemma `(M-ring)` — All-`b` Ring-Chain Observability for `Cone3D(b + 1)`

Lean core only. Adds nothing beyond the discrete `Cone3D(n)` finite-volume generator `L0` and
meridian sensor `finePooled` declared in `Obelisk.Readings.Observability`. This module formalizes a complete, unconditional, all-`b ≥ 1` proof of Core
Lemma `(M-ring)` (`CORE.md` §3, `V5`–`V6`): for every `b ≥ 1`, the sealed (`g = 0`) core ring of
`Cone3D(b + 1)` (the `2b` sites `{("E", b - 1, q) | q < b} ∪ {("I", q, b - 1) | q < b}`) observed
by the single meridian bin `b - 1` (`s = (1/2, …, 1/2, 1)`) has **full Krylov rank `2b`** over `ℚ`.

### Proved for all `b ≥ 1` (zero Mathlib, standard axioms only)
1. **Exact identification with `Cone3D(b + 1)` (`ringTE_eq_colL0`, `ringTI_eq_colL0`,
   `ringSensor_eq_finePooled`)**: the tridiagonal chains `ringTE b` and `ringTI b` and sensor
   `ringSensor b` agree identically with `colL0 true (b + 1)` and `finePooled (b + 1)` restricted
   to the core ring.
2. **Tridiagonal Cayley–Hamilton (`tridiag_cayley_hamilton`)**: for any `b × b` tridiagonal matrix
   with nonzero subdiagonal, its 3-term recurrence polynomial `p_b(y)` annihilates every vector.
3. **Single-chain cyclicity (`ring_TE_cyclic`, `ring_TI_cyclic`)**: `s` is cyclic for BOTH `T_E`
   and `T_I` for every `b ≥ 1`, via the exact 2-site shifted sensors `s (T_E + 2I)` and
   `s (T_I + 2I)` (supported only on `{b - 2, b - 1}`), strict negative-definiteness
   `V_E (T_E + 2I) < 0` (sum of squares plus positive boundary term `w_{b-1}² / (2b - 1)`), and
   the unique strictly positive stationary kernel of `T_I + 2I`.
4. **2-adic spectral coprimality (`ring_charpoly_coprime`)**: `charpoly(T_E + 4I)` and
   `charpoly(T_I + 4I)` are coprime in `ℚ[y]` (explicit Bézout witnesses `U * p_E + V * p_I = 1`)
   for every `b ≥ 1`, proved via `8 ∣ f_E(0) ≠ 0`, `f_E'(0)` odd, `f_I(2z) = 2^b Q_b(z)` with
   `¬ (4 ∣ Q_b(0))`, and Gauss's lemma at the prime `2`.
5. **Core Lemma `(M-ring)` (`ring_pair_observable`)**: combining (2)–(4), any `(w_E, w_I) ∈ ℚ^b × ℚ^b`
   annihilated by `(s T_E^j | s T_I^j)` for all `j < 2b` vanishes identically (`w_E = w_I = 0`).

### Reading-structure note
Inherits the discrete `Cone3D(n)` finite-volume generator `L0` and meridian sensor `finePooled`
declared in `Obelisk.Readings.Observability`.
-/

namespace Obelisk.Readings.RingChains

open Obelisk
open Obelisk.Readings.ProductChannel
open Obelisk.Readings.Observability

/-! ## 1. Exact Ring Chains `ringTE`, `ringTI`, and Sensor `ringSensor` -/

/-- The `b × b` exterior ring chain `T_E` of `Cone3D(b + 1)` (`g = 0`) on sites `(E, b - 1, q)`. -/
def ringTE (b r c : Nat) : Rat :=
  if b ≤ 1 then
    if r = 0 ∧ c = 0 then -4 else 0
  else if r = c then
    if r = 0 then -3
    else if r + 1 = b then -((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1))
    else -4
  else if r = c + 1 then 1
  else if c = r + 1 then
    if c + 1 = b then 2 else 1
  else 0

/-- The `b × b` interior ring chain `T_I` of `Cone3D(b + 1)` (`g = 0`) on sites `(I, q, b - 1)`. -/
def ringTI (b r c : Nat) : Rat :=
  if b ≤ 1 then
    if r = 0 ∧ c = 0 then -2 else 0
  else if r = c then
    if r + 1 = b then -((2 * (4 * (b : Rat) - 3)) / (2 * (b : Rat) - 1))
    else -4
  else if r = c + 1 then
    (2 * ((c : Rat) + 1)) / (2 * (c : Rat) + 1)
  else if c = r + 1 then
    if c + 1 = b then (4 * ((r : Rat) + 1)) / (2 * (r : Rat) + 3)
    else (2 * ((r : Rat) + 1)) / (2 * (r : Rat) + 3)
  else 0

/-- Single-bin meridian sensor restriction `s = (1/2, …, 1/2, 1)` on the `b`-site core ring. -/
def ringSensor (b q : Nat) : Rat :=
  if q + 1 = b then 1 else 1 / 2

/-- Inner product on `ℚ^b`. -/
def dot (b : Nat) (u v : Nat → Rat) : Rat :=
  sumTo b (fun q => u q * v q)

/-- Matrix-vector product `(M v)_r = ∑_{c < b} M r c * v c`. -/
def matVec (b : Nat) (M : Nat → Nat → Rat) (v : Nat → Rat) (r : Nat) : Rat :=
  sumTo b (fun c => M r c * v c)

/-- Matrix iteration `M^k v`. -/
def iterMat (b : Nat) (M : Nat → Nat → Rat) : Nat → (Nat → Rat) → (Nat → Rat)
  | 0, v => v
  | k + 1, v => matVec b M (iterMat b M k v)

/-- Shifted matrix `M + α I`. -/
def shiftMat (M : Nat → Nat → Rat) (α : Rat) (r c : Nat) : Rat :=
  M r c + if r = c then α else 0

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have := Rat.mul_eq_zero.mp h
  rcases this with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem rat_div_eq_of_mul_eq (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  have h1 : (a / b) * (b * d) = a * d := by
    rw [show (a / b) * (b * d) = ((a / b) * b) * d by grind, Rat.div_mul_cancel hb]
  have h2 : (c / d) * (b * d) = c * b := by
    rw [show (c / d) * (b * d) = ((c / d) * d) * b by grind, Rat.div_mul_cancel hd]
  have hbd : b * d ≠ 0 := rat_mul_ne_zero hb hd
  have h3 : (a / b - c / d) * (b * d) = 0 := by grind
  have := Rat.mul_eq_zero.mp h3
  rcases this with hz | hbd0
  · grind
  · exact absurd hbd0 hbd

private theorem rat_add_div_eq (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := rat_mul_ne_zero hb hd
  have h1 : (a / b + c / d) * (b * d) = a * d + c * b := by
    rw [Rat.add_mul,
        show (a / b) * (b * d) = ((a / b) * b) * d by grind,
        show (c / d) * (b * d) = ((c / d) * d) * b by grind,
        Rat.div_mul_cancel hb, Rat.div_mul_cancel hd]
  have h2 : ((a * d + c * b) / (b * d)) * (b * d) = a * d + c * b := Rat.div_mul_cancel hbd
  have h3 : (a / b + c / d - (a * d + c * b) / (b * d)) * (b * d) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h3 with hz | h0
  · grind
  · exact absurd h0 hbd

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hbne : b ≠ 0 := by grind
  have hmul : (a / b) * b = a := Rat.div_mul_cancel hbne
  by_cases hgt : 0 < a / b
  · exact hgt
  · exfalso
    have hle : a / b ≤ 0 := by grind
    have hneg : (-(a / b)) * b ≥ 0 := by
      by_cases hz : a / b = 0
      · rw [hz]; grind
      · exact Rat.le_of_lt (Rat.mul_pos (by grind) hb)
    grind

private theorem sumTo_congr' (n : Nat) (f g : Nat → Rat) (h : ∀ k, k < n → f k = g k) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumTo]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem sumTo_zero' (n : Nat) (f : Nat → Rat) (h : ∀ k, k < n → f k = 0) :
    sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumTo]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]; grind

private theorem sumTo_add' (n : Nat) (f g : Nat → Rat) :
    sumTo n (fun k => f k + g k) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih]; grind

private theorem sumTo_sub' (n : Nat) (f g : Nat → Rat) :
    sumTo n (fun k => f k - g k) = sumTo n f - sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih]; grind

private theorem sumTo_mul_left' (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumTo n (fun k => c * f k) = c * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih]; grind

private theorem sumTo_mul_right' (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumTo n (fun k => f k * c) = sumTo n f * c := by
  induction n with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih]; grind

private theorem sumTo_single' (n k : Nat) (f : Nat → Rat) (hk : k < n)
    (hz : ∀ j, j < n → j ≠ k → f j = 0) : sumTo n f = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumTo]
    by_cases hkm : k = m
    · subst hkm
      rw [sumTo_zero' k f (fun j hj => hz j (by omega) (by omega))]; grind
    · rw [ih (by omega) (fun j hj hne => hz j (by omega) hne),
          hz m (by omega) (fun h => hkm h.symm)]; grind

private theorem sumTo_swap' (n m : Nat) (f : Nat → Nat → Rat) :
    sumTo n (fun i => sumTo m (fun j => f i j)) =
    sumTo m (fun j => sumTo n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumTo]
    symm; exact sumTo_zero' m _ (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumTo, ih]
    rw [← sumTo_add']

private theorem sumTo_nonneg (n : Nat) (f : Nat → Rat) (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ m ih =>
    simp only [sumTo]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    grind

private theorem sumTo_shift (m : Nat) (f : Nat → Rat) :
    sumTo (m + 1) f = f 0 + sumTo m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [sumTo]
  | succ m ihm =>
    rw [show sumTo (m + 1 + 1) f = sumTo (m + 1) f + f (m + 1) from rfl, ihm]
    rw [show sumTo (m + 1) (fun i => f (i + 1)) = sumTo m (fun i => f (i + 1)) + f (m + 1) from rfl]
    grind

private theorem sumTo_split_last (k : Nat) (f : Nat → Rat) (hk : 1 ≤ k) :
    sumTo k f = sumTo (k - 1) f + f (k - 1) := by
  cases k with
  | zero => omega
  | succ m => rfl

private theorem rat_add_div_same (a b d : Rat) (hd : d ≠ 0) :
    a / d + b / d = (a + b) / d := by
  have h1 := Rat.div_mul_cancel hd (a := a)
  have h2 := Rat.div_mul_cancel hd (a := b)
  have h3 := Rat.div_mul_cancel hd (a := a + b)
  have hdiff : (a / d + b / d - (a + b) / d) * d = 0 := by grind
  rcases Rat.mul_eq_zero.mp hdiff with hz | h0
  · grind
  · exact absurd h0 hd

/-- `ringTE b` agrees identically with `colL0 true (b + 1)` on the exterior core ring
`{(E, b - 1, q) | q < b}`. -/
theorem ringTE_eq_colL0 (b r c : Nat) (hb : 1 ≤ b) (hr : r < b) (hc : c < b) :
    ringTE b r c = colL0 true (b + 1) Side.E (b - 1) c Side.E (b - 1) r := by
  unfold ringTE colL0 radUp radDn dipole addVec scaleVec unitVec zeroVec
  have h3 : (b - 1) + 1 < b + 1 := by omega
  by_cases hb1 : b ≤ 1
  · have hb_eq : b = 1 := by omega
    subst hb_eq
    have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hr0; subst hc0
    simp; grind
  · have hb2 : 2 ≤ b := by omega
    have hpos : 0 < b - 1 := by omega
    simp only [hb1, h3, hpos, ↓reduceIte]
    by_cases hrc : r = c
    · subst hrc
      have hne1 : ¬ (b - 1 = b - 1 + 1 ∧ r = r) := by omega
      have hne2 : ¬ (b - 1 = b - 1 - 1 ∧ r = r) := by omega
      have hne3 : ¬ (b - 1 = b - 1 ∧ r = r + 1) := by omega
      simp only [hne1, hne2, hne3, ↓reduceIte, true_and]
      by_cases hr0 : r = 0
      · subst hr0
        have hnot_top : ¬ (0 + 1 = b) := by omega
        have hlt_top : 0 < b - 1 := by omega
        have hle_top : 0 + 1 ≤ b - 1 := by omega
        have hne_diag : ¬ (b - 1 = 0) := by omega
        have hne_sub : ¬ (b - 1 = b - 1 - 1) := by omega
        simp only [hnot_top, hne_diag, hlt_top, hle_top, hne_sub, Nat.lt_irrefl, ↓reduceIte, true_and]
        have hden : (2 * ((b - 1 : Nat) : Rat) + 1) ≠ 0 := by
          exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
        have hup : ((2 * ((b - 1 + 1 : Nat) : Rat)) / (2 * ((b - 1 : Nat) : Rat) + 1)) +
                   ((2 * ((b - 1 : Nat) : Rat)) / (2 * ((b - 1 : Nat) : Rat) + 1)) = 2 := by
          rw [rat_add_div_same _ _ _ hden]
          have hnum : (2 * ((b - 1 + 1 : Nat) : Rat)) + (2 * ((b - 1 : Nat) : Rat)) =
              2 * (2 * ((b - 1 : Nat) : Rat) + 1) := by push_cast; grind
          rw [hnum, Rat.mul_div_cancel hden]
        grind
      · have hrpos : 0 < r := by omega
        have hne4 : ¬ (r = r - 1) := by omega
        have hne_sub : ¬ (b - 1 = b - 1 - 1) := by omega
        simp only [hr0, hrpos, hne4, hne_sub, ↓reduceIte]
        by_cases htop : r + 1 = b
        · have heq_diag : b - 1 = r := by omega
          have hnot_lt : ¬ (r < b - 1) := by omega
          have hnot_le : ¬ (r + 1 ≤ b - 1) := by omega
          simp only [htop, heq_diag, hnot_lt, hnot_le,
                     show ¬ (r = r + 1) by omega, show ¬ (r = r - 1) by omega, ↓reduceIte, true_and]
          have hcast : ((r : Nat) : Rat) = (b : Rat) - 1 := by
            have : ((r + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast htop
            push_cast at this; grind
          have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
            have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
            have hc' : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
              have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
              push_cast at this; grind
            push_cast at hq; rw [hc'] at hq; grind
          push_cast
          rw [hcast, show 2 * ((b : Rat) - 1) + 1 = 2 * (b : Rat) - 1 by grind]
          have hd1 := Rat.div_mul_cancel h2b1 (a := 2 * ((b : Rat) - 1 + 1))
          have hd2 := Rat.div_mul_cancel h2b1 (a := 2 * (4 * (b : Rat) - 1))
          have hdiff : (-((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) -
                        (0 + -(2 * ((2 * ((b : Rat) - 1 + 1)) / (2 * (b : Rat) - 1))) + 0 + (0 + (0 + -2)))) *
                       (2 * (b : Rat) - 1) = 0 := by grind
          rcases Rat.mul_eq_zero.mp hdiff with hz | h0
          · simp only [show ¬ (r = b) by omega, show ¬ (b ≤ r) by omega,
                       show ¬ (r < r) by omega, show ¬ (r + 1 ≤ r) by omega, ↓reduceIte]; grind
          · exact absurd h0 h2b1
        · have hne_diag : ¬ (b - 1 = r) := by omega
          have hrlt : r < b - 1 := by omega
          have hrle : r + 1 ≤ b - 1 := by omega
          simp only [htop, hne_diag, hrlt, hrle, ↓reduceIte, true_and]
          have hden : (2 * ((b - 1 : Nat) : Rat) + 1) ≠ 0 := by
            exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
          have hup : ((2 * ((b - 1 + 1 : Nat) : Rat)) / (2 * ((b - 1 : Nat) : Rat) + 1)) +
                     ((2 * ((b - 1 : Nat) : Rat)) / (2 * ((b - 1 : Nat) : Rat) + 1)) = 2 := by
            rw [rat_add_div_same _ _ _ hden]
            have hnum : (2 * ((b - 1 + 1 : Nat) : Rat)) + (2 * ((b - 1 : Nat) : Rat)) =
                2 * (2 * ((b - 1 : Nat) : Rat) + 1) := by push_cast; grind
            rw [hnum, Rat.mul_div_cancel hden]
          grind
    · by_cases hrc1 : r = c + 1
      · subst hrc1
        have hne_eq : ¬ (c + 1 = c) := by omega
        have hlt_b : c < b - 1 := by omega
        have hle_b : c + 1 ≤ b - 1 := by omega
        have hne_diag : ¬ (b - 1 = c) := by omega
        have hne1 : ¬ (b - 1 = b - 1 + 1 ∧ c + 1 = c) := by omega
        have hne2 : ¬ (b - 1 = b - 1 - 1 ∧ c + 1 = c) := by omega
        have hne4 : ¬ (c + 1 = c - 1) := by omega
        simp only [hne_eq, hlt_b, hle_b, hne_diag, hne1, hne2, hne4, ↓reduceIte, true_and]
        by_cases c1 : 0 < c <;> simp [c1, hne4]
      · by_cases hcr1 : c = r + 1
        · subst hcr1
          have hne_eq : ¬ (r = r + 1) := by omega
          have hne_up : ¬ (r = r + 1 + 1) := by omega
          have hne1 : ¬ (b - 1 = b - 1 + 1 ∧ r = r + 1) := by omega
          have hne2 : ¬ (b - 1 = b - 1 - 1 ∧ r = r + 1) := by omega
          have hsub : (r + 1) - 1 = r := by omega
          have hpos_r1 : 0 < r + 1 := by omega
          simp only [hne_eq, hne_up, hne1, hne2, hsub, hpos_r1, ↓reduceIte, true_and]
          by_cases htop : r + 1 + 1 = b
          · have hdiag : b - 1 = r + 1 := by omega
            have hnot_lt : ¬ (r + 1 < b - 1) := by omega
            have hnot_le : ¬ (r + 1 + 1 ≤ b - 1) := by omega
            simp only [htop, hdiag, hnot_lt, hnot_le,
                       show ¬ (b ≤ r + 1) by omega,
                       show ¬ (r + 1 < r + 1) by omega, show ¬ (r + 1 + 1 ≤ r + 1) by omega, ↓reduceIte]; grind
          · have hndiag : ¬ (b - 1 = r + 1) := by omega
            have hlt : r + 1 < b - 1 := by omega
            have hle : r + 1 + 1 ≤ b - 1 := by omega
            simp only [htop, hndiag, hlt, hle, ↓reduceIte]; grind
        · have hne1 : ¬ (b - 1 = b - 1 + 1 ∧ r = c) := by omega
          have hne2 : ¬ (b - 1 = b - 1 - 1 ∧ r = c) := by omega
          have hne3 : ¬ (r = c + 1) := by omega
          simp only [hrc, hrc1, hcr1, hne1, hne2, hne3, ↓reduceIte, true_and]
          by_cases hc0 : 0 < c
          · have hne4 : ¬ (r = c - 1) := by omega
            by_cases hc_diag : b - 1 = c <;> by_cases hclt : c < b - 1 <;> by_cases hcle : c + 1 ≤ b - 1 <;>
              simp [hc0, hc_diag, hclt, hcle, hrc, hne3, hne4] <;> grind
          · by_cases hc_diag : b - 1 = c <;> by_cases hclt : c < b - 1 <;> by_cases hcle : c + 1 ≤ b - 1 <;>
              simp [hc0, hc_diag, hclt, hcle, hrc, hne3] <;> grind

/-- `ringTI b` agrees identically with `colL0 true (b + 1)` on the interior core ring
`{(I, q, b - 1) | q < b}`. -/
theorem ringTI_eq_colL0 (b r c : Nat) (hb : 1 ≤ b) (hr : r < b) (hc : c < b) :
    ringTI b r c = colL0 true (b + 1) Side.I c (b - 1) Side.I r (b - 1) := by
  unfold ringTI colL0 radUp radDn dipole addVec scaleVec unitVec zeroVec
  have h3 : (b - 1) + 1 < b + 1 := by omega
  by_cases hb1 : b ≤ 1
  · have hb_eq : b = 1 := by omega
    subst hb_eq
    have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hr0; subst hc0
    simp
  · have hb2 : 2 ≤ b := by omega
    simp only [hb1, h3, ↓reduceIte]
    by_cases hrc : r = c
    · subst hrc
      have hne1 : ¬ (r = r + 1 ∧ b - 1 = b - 1) := by omega
      have hne3 : ¬ (r = r ∧ b - 1 = b - 1 + 1) := by omega
      have hne4 : ¬ (b - 1 = b - 1 - 1) := by omega
      simp only [hne1, hne3, hne4, ↓reduceIte, and_true, true_and]
      by_cases htop : r + 1 = b
      · have heq_diag : r = b - 1 := by omega
        have hrpos : 0 < r := by omega
        have hne2 : ¬ (r = r - 1) := by omega
        have hnot_lt : ¬ (r < b - 1) := by omega
        have hnot_le : ¬ (r + 1 ≤ b - 1) := by omega
        simp only [htop, heq_diag, hrpos, hne2, hnot_lt, hnot_le,
                   show b - 1 + 1 = b by omega, show ¬ (b - 1 + 1 ≤ b - 1) by omega,
                   show 0 < b - 1 by omega, show ¬ (b - 1 = b - 1 - 1) by omega, ↓reduceIte, true_and]
        have hcast : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
          have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
          push_cast at this; grind
        have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
          have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
          push_cast at hq; rw [hcast] at hq; grind
        push_cast
        rw [hcast, show 2 * ((b : Rat) - 1) + 1 = 2 * (b : Rat) - 1 by grind]
        have hd1 := Rat.div_mul_cancel h2b1 (a := 2 * ((b : Rat) - 1))
        have hd2 := Rat.div_mul_cancel h2b1 (a := 2 * (4 * (b : Rat) - 3))
        have hdiff : (-((2 * (4 * (b : Rat) - 3)) / (2 * (b : Rat) - 1)) -
                      (0 + (0 + -(2 * (2 * ((b : Rat) - 1) / (2 * (b : Rat) - 1)))) + (0 + -2 + 0))) *
                     (2 * (b : Rat) - 1) = 0 := by grind
        rcases Rat.mul_eq_zero.mp hdiff with hz | h0
        · simp only [Nat.lt_irrefl, show ¬ (b ≤ b - 1) by omega, show ¬ (b - 1 = b) by omega, ↓reduceIte]; grind
        · exact absurd h0 h2b1
      · have hne_diag : ¬ (r = b - 1) := by omega
        have hrlt : r < b - 1 := by omega
        have hrle : r + 1 ≤ b - 1 := by omega
        simp only [htop, hne_diag, hrlt, hrle, ↓reduceIte]
        have hden : (2 * (r : Rat) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * r + 1 ≠ 0)
        by_cases hr0 : 0 < r
        · have hne2 : ¬ (r = r - 1) := by omega
          simp only [hr0, hne2, ↓reduceIte]
          have hup : ((2 * ((r + 1 : Nat) : Rat)) / (2 * (r : Rat) + 1)) +
                     ((2 * (r : Rat)) / (2 * (r : Rat) + 1)) = 2 := by
            rw [rat_add_div_same _ _ _ hden]
            have hnum : (2 * ((r + 1 : Nat) : Rat)) + (2 * (r : Rat)) =
                2 * (2 * (r : Rat) + 1) := by push_cast; grind
            rw [hnum, Rat.mul_div_cancel hden]
          grind
        · have hr_eq : r = 0 := by omega
          subst hr_eq
          simp; grind
    · by_cases hrc1 : r = c + 1
      · subst hrc1
        have hne_eq : ¬ (c + 1 = c) := by omega
        have hlt_b : c < b - 1 := by omega
        have hle_b : c + 1 ≤ b - 1 := by omega
        have hne_diag : ¬ (c = b - 1) := by omega
        have hne2 : ¬ (c + 1 = c - 1) := by omega
        have hne3 : ¬ (b - 1 = b - 1 + 1) := by omega
        have hne4 : ¬ (b - 1 = b - 1 - 1) := by omega
        simp only [hne_eq, hlt_b, hle_b, hne_diag, hne2, hne3, hne4, ↓reduceIte, and_true, true_and]
        push_cast
        by_cases hc0 : 0 < c <;> simp [hc0] <;> grind
      · by_cases hcr1 : c = r + 1
        · subst hcr1
          have hne_eq : ¬ (r = r + 1) := by omega
          have hne_up : ¬ (r = r + 1 + 1) := by omega
          have hne3 : ¬ (b - 1 = b - 1 + 1) := by omega
          have hne4 : ¬ (b - 1 = b - 1 - 1) := by omega
          have hsub : (r + 1) - 1 = r := by omega
          have hpos_r1 : 0 < r + 1 := by omega
          simp only [hne_eq, hne_up, hne3, hne4, hsub, hpos_r1, ↓reduceIte, and_true, true_and]
          push_cast
          by_cases htop : r + 1 + 1 = b
          · have hdiag : r + 1 = b - 1 := by omega
            have hnot_lt : ¬ (r + 1 < b - 1) := by omega
            have hnot_le : ¬ (r + 1 + 1 ≤ b - 1) := by omega
            simp only [htop, hdiag, hnot_lt, hnot_le, ↓reduceIte]
            have hden : 2 * (r : Rat) + 3 ≠ 0 := by exact_mod_cast (by omega : 2 * r + 3 ≠ 0)
            rw [show 2 * ((r : Rat) + 1) + 1 = 2 * (r : Rat) + 3 by grind]
            have hd1 := Rat.div_mul_cancel hden (a := 2 * ((r : Rat) + 1))
            have hd2 := Rat.div_mul_cancel hden (a := 4 * ((r : Rat) + 1))
            have hdiff : ((4 * ((r : Rat) + 1)) / (2 * (r : Rat) + 3) -
                          (0 + 2 * ((2 * ((r : Rat) + 1)) / (2 * (r : Rat) + 3)) + (0 + 0))) *
                         (2 * (r : Rat) + 3) = 0 := by grind
            rcases Rat.mul_eq_zero.mp hdiff with hz | h0
            · grind
            · exact absurd h0 hden
          · have hndiag : ¬ (r + 1 = b - 1) := by omega
            have hlt : r + 1 < b - 1 := by omega
            have hle : r + 1 + 1 ≤ b - 1 := by omega
            simp only [htop, hndiag, hlt, hle, ↓reduceIte]
            rw [show 2 * ((r : Rat) + 1) + 1 = 2 * (r : Rat) + 3 by grind]; grind
        · have hne3 : ¬ (b - 1 = b - 1 + 1) := by omega
          have hne4 : ¬ (b - 1 = b - 1 - 1) := by omega
          simp only [hrc, hrc1, hcr1, hne3, hne4, ↓reduceIte, and_true, true_and]
          by_cases hc0 : 0 < c
          · have hne2 : ¬ (r = c - 1) := by omega
            by_cases hc_diag : c = b - 1 <;> by_cases hclt : c < b - 1 <;> by_cases hcle : c + 1 ≤ b - 1 <;>
              simp [hc0, hc_diag, hclt, hcle, hrc, hrc1, hne2] <;> grind
          · by_cases hc_diag : c = b - 1 <;> by_cases hclt : c < b - 1 <;> by_cases hcle : c + 1 ≤ b - 1 <;>
              simp [hc0, hc_diag, hclt, hcle, hrc, hrc1] <;> grind

/-- Any ring-supported vector `v` (supported on `(E, b - 1, q)` with values `wE q` and `(I, q, b - 1)`
with values `wI q`, `q < b`) has meridian bin `b - 1` equal to `dot b (ringSensor b) wE + dot b (ringSensor b) wI`. -/
theorem ringSensor_eq_finePooled (b : Nat) (hb : 1 ≤ b) (wE wI : Nat → Rat) :
    let v : Vec := fun s i j =>
      match s with
      | Side.E => if i = b - 1 ∧ j < b then wE j else 0
      | Side.I => if j = b - 1 ∧ i < b then wI i else 0
    finePooled (b + 1) v (b - 1) = dot b (ringSensor b) wE + dot b (ringSensor b) wI := by
  intro v
  unfold finePooled margI margJ dot ringSensor
  have hbm : b - 1 < b := by omega
  have h1 : sumTo (b + 1) (fun j =>
      (if j ≤ b - 1 then v Side.E (b - 1) j else 0) +
      (if b - 1 ≤ j then v Side.I (b - 1) j else 0)) =
      sumTo b (fun j => wE j) + wI (b - 1) := by
    have hsplit : sumTo (b + 1) (fun j =>
        (if j ≤ b - 1 then v Side.E (b - 1) j else 0) +
        (if b - 1 ≤ j then v Side.I (b - 1) j else 0)) =
        sumTo b (fun j =>
          (if j ≤ b - 1 then v Side.E (b - 1) j else 0) +
          (if b - 1 ≤ j then v Side.I (b - 1) j else 0)) + 0 := by
      simp only [sumTo, v]
      have hn1 : ¬ (b ≤ b - 1) := by omega
      have hn2 : ¬ (b = b - 1) := by omega
      simp [hn1, hn2]
    rw [hsplit]
    have hcongr : sumTo b (fun j =>
        (if j ≤ b - 1 then v Side.E (b - 1) j else 0) +
        (if b - 1 ≤ j then v Side.I (b - 1) j else 0)) =
        sumTo b (fun j => wE j + if j = b - 1 then wI (b - 1) else 0) := by
      apply sumTo_congr'; intro j hj
      simp only [v, show j ≤ b - 1 by omega, hj, ↓reduceIte, true_and]
      by_cases hjeq : j = b - 1
      · subst hjeq; simp [hj]
      · have hnle : ¬ (b - 1 ≤ j) := by omega
        simp [hjeq, hnle]
    have hs := sumTo_single' b (b - 1) (fun j => if j = b - 1 then wI (b - 1) else 0)
      (by omega) (fun j _ hne => by simp [hne])
    rw [hcongr, sumTo_add', hs]
    simp
  have h2 : sumTo (b + 1) (fun i =>
      (if b - 1 ≤ i then v Side.E i (b - 1) else 0) +
      (if i ≤ b - 1 then v Side.I i (b - 1) else 0)) =
      wE (b - 1) + sumTo b (fun i => wI i) := by
    have hsplit : sumTo (b + 1) (fun i =>
        (if b - 1 ≤ i then v Side.E i (b - 1) else 0) +
        (if i ≤ b - 1 then v Side.I i (b - 1) else 0)) =
        sumTo b (fun i =>
          (if b - 1 ≤ i then v Side.E i (b - 1) else 0) +
          (if i ≤ b - 1 then v Side.I i (b - 1) else 0)) + 0 := by
      simp only [sumTo, v]
      have hn1 : ¬ (b = b - 1) := by omega
      have hn2 : ¬ (b ≤ b - 1) := by omega
      simp [hn1, hn2]
    rw [hsplit]
    have hcongr : sumTo b (fun i =>
        (if b - 1 ≤ i then v Side.E i (b - 1) else 0) +
        (if i ≤ b - 1 then v Side.I i (b - 1) else 0)) =
        sumTo b (fun i => (if i = b - 1 then wE (b - 1) else 0) + wI i) := by
      apply sumTo_congr'; intro i hi
      simp only [v, show i ≤ b - 1 by omega, hi, ↓reduceIte, true_and]
      by_cases hieq : i = b - 1
      · subst hieq; simp [hi]
      · have hnle : ¬ (b - 1 ≤ i) := by omega
        simp [hieq, hnle]
    have hs := sumTo_single' b (b - 1) (fun i => if i = b - 1 then wE (b - 1) else 0)
      (by omega) (fun i _ hne => by simp [hne])
    rw [hcongr, sumTo_add', hs]
    simp
  rw [h1, h2]
  have he : sumTo b (fun q => (if q + 1 = b then (1 : Rat) else 1 / 2) * wE q) =
      (1 / 2) * sumTo b wE + (1 / 2) * wE (b - 1) := by
    have hcongr : sumTo b (fun q => (if q + 1 = b then (1 : Rat) else 1 / 2) * wE q) =
        sumTo b (fun q => (1 / 2) * wE q + if q = b - 1 then (1 / 2) * wE (b - 1) else 0) := by
      apply sumTo_congr'; intro q hq
      by_cases hqtop : q = b - 1
      · subst hqtop
        have hplus : b - 1 + 1 = b := by omega
        simp only [hplus, ↓reduceIte]; grind
      · have hnot : ¬ (q + 1 = b) := by omega
        simp only [hnot, hqtop, ↓reduceIte]; grind
    have hs := sumTo_single' b (b - 1) (fun q => if q = b - 1 then (1 / 2) * wE (b - 1) else 0)
      (by omega) (fun q _ hne => by simp [hne])
    rw [hcongr, sumTo_add', sumTo_mul_left', hs]
    simp
  have hi : sumTo b (fun q => (if q + 1 = b then (1 : Rat) else 1 / 2) * wI q) =
      (1 / 2) * sumTo b wI + (1 / 2) * wI (b - 1) := by
    have hcongr : sumTo b (fun q => (if q + 1 = b then (1 : Rat) else 1 / 2) * wI q) =
        sumTo b (fun q => (1 / 2) * wI q + if q = b - 1 then (1 / 2) * wI (b - 1) else 0) := by
      apply sumTo_congr'; intro q hq
      by_cases hqtop : q = b - 1
      · subst hqtop
        have hplus : b - 1 + 1 = b := by omega
        simp only [hplus, ↓reduceIte]; grind
      · have hnot : ¬ (q + 1 = b) := by omega
        simp only [hnot, hqtop, ↓reduceIte]; grind
    have hs := sumTo_single' b (b - 1) (fun q => if q = b - 1 then (1 / 2) * wI (b - 1) else 0)
      (by omega) (fun q _ hne => by simp [hne])
    rw [hcongr, sumTo_add', sumTo_mul_left', hs]
    simp
  rw [he, hi]; grind

/-! ## 2. Univariate Polynomials over `ℚ` and Tridiagonal Cayley–Hamilton -/

/-- Univariate polynomial over `ℚ`, stored in ascending coefficient order `[c_0, c_1, …]`. -/
abbrev QPoly := List Rat

/-- Coefficient of `x^k` in `p`. -/
def qCoeff : QPoly → Nat → Rat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, k + 1 => qCoeff p k

/-- Strip trailing zeros to put a `QPoly` in canonical form. -/
def qTrim : QPoly → QPoly
  | [] => []
  | a :: p =>
    let p' := qTrim p
    if p'.isEmpty && a == 0 then [] else a :: p'

def qAdd : QPoly → QPoly → QPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: qAdd p q

def qNeg (p : QPoly) : QPoly := p.map (fun a => -a)

def qSub (p q : QPoly) : QPoly := qAdd p (qNeg q)

def qScale (c : Rat) (p : QPoly) : QPoly := p.map (fun a => c * a)

def qMulX (p : QPoly) : QPoly := 0 :: p

def qMul : QPoly → QPoly → QPoly
  | [], _ => []
  | a :: p, q => qAdd (qScale a q) (qMulX (qMul p q))

def qConst (c : Rat) : QPoly := [c]
def qX : QPoly := [0, 1]

/-- Evaluate `p` at a rational number `x`. -/
def qEval (p : QPoly) (x : Rat) : Rat :=
  match p with
  | [] => 0
  | a :: rest => a + x * qEval rest x

/-- Apply `p(M)` to a vector `v : Nat → Rat` on `ℚ^b`. -/
def evalMat (b : Nat) (M : Nat → Nat → Rat) : QPoly → (Nat → Rat) → (Nat → Rat)
  | [], _ => fun _ => 0
  | a :: p, v => fun r => a * v r + matVec b M (evalMat b M p v) r

/-- Pointwise polynomial equivalence (all coefficients agree). -/
def qEq (p q : QPoly) : Prop := ∀ k, qCoeff p k = qCoeff q k

private theorem qCoeff_add (p q : QPoly) (k : Nat) :
    qCoeff (qAdd p q) k = qCoeff p k + qCoeff q k := by
  induction p generalizing q k with
  | nil => cases k <;> simp [qAdd, qCoeff]
  | cons a p ih =>
    cases q with
    | nil => cases k <;> simp [qAdd, qCoeff]
    | cons b q =>
      cases k with
      | zero => simp [qAdd, qCoeff]
      | succ k => simp [qAdd, qCoeff, ih]

private theorem qCoeff_neg (p : QPoly) (k : Nat) :
    qCoeff (qNeg p) k = - qCoeff p k := by
  induction p generalizing k with
  | nil => cases k <;> simp [qNeg, qCoeff]
  | cons a p ih =>
    cases k with
    | zero => simp [qNeg, qCoeff]
    | succ k => simpa [qNeg, qCoeff] using ih k

private theorem qCoeff_sub (p q : QPoly) (k : Nat) :
    qCoeff (qSub p q) k = qCoeff p k - qCoeff q k := by
  unfold qSub; rw [qCoeff_add, qCoeff_neg]; grind

private theorem qCoeff_scale (c : Rat) (p : QPoly) (k : Nat) :
    qCoeff (qScale c p) k = c * qCoeff p k := by
  induction p generalizing k with
  | nil => cases k <;> simp [qScale, qCoeff]
  | cons a p ih =>
    cases k with
    | zero => simp [qScale, qCoeff]
    | succ k => simpa [qScale, qCoeff] using ih k

private theorem qCoeff_mulX (p : QPoly) (k : Nat) :
    qCoeff (qMulX p) k = if k = 0 then 0 else qCoeff p (k - 1) := by
  cases k <;> simp [qMulX, qCoeff]

private theorem qCoeff_trim (p : QPoly) (k : Nat) :
    qCoeff (qTrim p) k = qCoeff p k := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    simp only [qTrim]
    by_cases h : (qTrim p).isEmpty && (a == 0)
    · simp only [h, ↓reduceIte]
      have h1 : (qTrim p).isEmpty = true := (Bool.and_eq_true _ _).mp h |>.1
      have h2 : a = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h |>.2)
      cases k with
      | zero => simp [qCoeff, h2]
      | succ k =>
        simp only [qCoeff]
        rw [← ih k]
        cases htp : qTrim p with
        | nil => rfl
        | cons _ _ => rw [htp] at h1; simp at h1
    · simp only [h, ↓reduceIte]
      cases k with
      | zero => rfl
      | succ k => exact ih k

private theorem qTrim_eq_nil_iff (p : QPoly) : qTrim p = [] ↔ ∀ k, qCoeff p k = 0 := by
  constructor
  · intro h k; rw [← qCoeff_trim, h]; rfl
  · intro h
    induction p with
    | nil => rfl
    | cons a p ih =>
      have ha : a = 0 := h 0
      have hp : qTrim p = [] := ih (fun k => h (k + 1))
      simp [qTrim, hp, ha]

private theorem qTrim_last_ne_zero (p : QPoly) (hne : qTrim p ≠ []) :
    qCoeff (qTrim p) ((qTrim p).length - 1) ≠ 0 := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a p ih =>
    simp only [qTrim] at hne ⊢
    by_cases h : (qTrim p).isEmpty && (a == 0)
    · simp only [h, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [h, ↓reduceIte]
      cases htp : qTrim p with
      | nil =>
        have ha : a ≠ 0 := by
          intro ha0
          rw [htp] at h
          simp [ha0] at h
        simpa [qCoeff] using ha
      | cons b q =>
        have hne' : qTrim p ≠ [] := by rw [htp]; simp
        have hih := ih hne'
        rw [htp] at hih
        simpa [qCoeff] using hih

private theorem qCoeff_beyond_len (p : QPoly) (k : Nat) (hk : p.length ≤ k) :
    qCoeff p k = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih k (by simp at hk; omega)

private theorem qCoeff_mul (p q : QPoly) (k : Nat) :
    qCoeff (qMul p q) k = sumTo (k + 1) (fun i => qCoeff p i * qCoeff q (k - i)) := by
  induction p generalizing k with
  | nil =>
    simp only [qMul, qCoeff]
    symm; exact sumTo_zero' (k + 1) _ (fun i _ => by grind)
  | cons a p ih =>
    simp only [qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
    cases k with
    | zero => simp [sumTo, qCoeff]
    | succ k =>
      simp only [Nat.add_sub_cancel, show k + 1 ≠ 0 by omega, ↓reduceIte]
      rw [ih k, sumTo_shift (k + 1) (fun i => qCoeff (a :: p) i * qCoeff q (k + 1 - i))]
      simp only [qCoeff, Nat.sub_zero]
      congr 1
      apply sumTo_congr'; intro i hi
      simp only [qCoeff, show k + 1 - (i + 1) = k - i by omega]

private theorem qMul_comm_eq (p q : QPoly) : qEq (qMul p q) (qMul q p) := by
  intro k
  rw [qCoeff_mul, qCoeff_mul]
  have hrev : ∀ (m : Nat) (f : Nat → Rat),
      sumTo (m + 1) f = sumTo (m + 1) (fun i => f (m - i)) := by
    intro m f
    induction m with
    | zero => simp [sumTo]
    | succ m ihm =>
      rw [show sumTo (m + 1 + 1) f = sumTo (m + 1) f + f (m + 1) from rfl,
          ihm,
          sumTo_shift (m + 1) (fun i => f (m + 1 - i))]
      simp only [Nat.sub_zero]
      have hcongr : sumTo (m + 1) (fun i => f (m - i)) =
          sumTo (m + 1) (fun i => f (m + 1 - (i + 1))) := by
        apply sumTo_congr'; intro i _; congr 1; omega
      rw [hcongr]; grind
  rw [hrev k (fun i => qCoeff p i * qCoeff q (k - i))]
  apply sumTo_congr'; intro i hi
  have hsub : k - (k - i) = i := by omega
  rw [hsub]; grind

private theorem qMul_assoc_eq (p q r : QPoly) : qEq (qMul (qMul p q) r) (qMul p (qMul q r)) := by
  intro k
  rw [qCoeff_mul, qCoeff_mul]
  have hL : sumTo (k + 1) (fun i => qCoeff (qMul p q) i * qCoeff r (k - i)) =
      sumTo (k + 1) (fun i => sumTo (i + 1) (fun j => qCoeff p j * qCoeff q (i - j) * qCoeff r (k - i))) := by
    apply sumTo_congr'; intro i _
    rw [qCoeff_mul, ← sumTo_mul_right']
  have hR : sumTo (k + 1) (fun j => qCoeff p j * qCoeff (qMul q r) (k - j)) =
      sumTo (k + 1) (fun j => sumTo (k - j + 1) (fun t => qCoeff p j * qCoeff q t * qCoeff r (k - j - t))) := by
    apply sumTo_congr'; intro j _
    rw [qCoeff_mul, ← sumTo_mul_left']
    apply sumTo_congr'; intro t _; grind
  rw [hL, hR]
  have hpadL : sumTo (k + 1) (fun i => sumTo (i + 1) (fun j => qCoeff p j * qCoeff q (i - j) * qCoeff r (k - i))) =
      sumTo (k + 1) (fun i => sumTo (k + 1) (fun j => if j ≤ i then qCoeff p j * qCoeff q (i - j) * qCoeff r (k - i) else 0)) := by
    apply sumTo_congr'; intro i hi
    have hsplit : ∀ (b a : Nat) (g : Nat → Rat), a ≤ b →
        sumTo b (fun j => if j < a then g j else 0) = sumTo a g := by
      intro b
      induction b with
      | zero =>
        intro a g hab
        have ha : a = 0 := by omega
        rw [ha]; rfl
      | succ b ihb =>
        intro a g hab
        simp only [sumTo]
        by_cases hlt : b < a
        · have ha : a = b + 1 := by omega
          rw [ha]
          simp only [show b < b + 1 by omega, ↓reduceIte, sumTo]
          congr 1
          apply sumTo_congr'; intro j hj; simp [show j < b + 1 by omega]
        · simp only [hlt, ↓reduceIte]
          rw [ihb a g (by omega)]; grind
    rw [← hsplit (k + 1) (i + 1) _ (by omega)]
    apply sumTo_congr'; intro j _
    by_cases hji : j ≤ i <;> simp [hji, show (j < i + 1) ↔ (j ≤ i) by omega]
  rw [hpadL, sumTo_swap']
  apply sumTo_congr'; intro j hj
  have hshift : ∀ (m : Nat) (g : Nat → Rat),
      sumTo (j + m + 1) (fun i => if j ≤ i then g i else 0) =
      sumTo (m + 1) (fun t => g (j + t)) := by
    intro m g
    induction m with
    | zero =>
      rw [sumTo_single' (j + 1) j _ (by omega) (fun i hi hne => by simp [show ¬(j ≤ i) by omega])]
      simp [sumTo]
    | succ m ihm =>
      rw [show j + (m + 1) + 1 = (j + m + 1) + 1 by omega,
          show sumTo ((j + m + 1) + 1) (fun i => if j ≤ i then g i else 0) =
               sumTo (j + m + 1) (fun i => if j ≤ i then g i else 0) +
               (if j ≤ j + m + 1 then g (j + m + 1) else 0) from rfl,
          ihm,
          show sumTo (m + 1 + 1) (fun t => g (j + t)) =
               sumTo (m + 1) (fun t => g (j + t)) + g (j + (m + 1)) from rfl]
      simp [show j ≤ j + m + 1 by omega, show j + (m + 1) = j + m + 1 by omega]
  have hjm : j + (k - j) + 1 = k + 1 := by omega
  rw [← hjm, hshift (k - j)]
  apply sumTo_congr'; intro t _
  have h1 : j + t - j = t := by omega
  have h2 : k - (j + t) = k - j - t := by omega
  rw [h1, h2]

private theorem matVec_congr (b : Nat) (M : Nat → Nat → Rat) (u v : Nat → Rat)
    (h : ∀ q, q < b → u q = v q) (r : Nat) :
    matVec b M u r = matVec b M v r := by
  unfold matVec
  apply sumTo_congr'; intro c hc; rw [h c hc]

private theorem matVec_zero (b : Nat) (M : Nat → Nat → Rat) (r : Nat) :
    matVec b M (fun _ => 0) r = 0 := by
  unfold matVec; apply sumTo_zero'; intro c _; grind

private theorem matVec_add (b : Nat) (M : Nat → Nat → Rat) (u v : Nat → Rat) (r : Nat) :
    matVec b M (fun q => u q + v q) r = matVec b M u r + matVec b M v r := by
  unfold matVec
  rw [← sumTo_add']
  apply sumTo_congr'; intro c _; grind

private theorem matVec_sub (b : Nat) (M : Nat → Nat → Rat) (u v : Nat → Rat) (r : Nat) :
    matVec b M (fun q => u q - v q) r = matVec b M u r - matVec b M v r := by
  unfold matVec
  rw [← sumTo_sub']
  apply sumTo_congr'; intro c _; grind

private theorem matVec_scale (b : Nat) (M : Nat → Nat → Rat) (α : Rat) (u : Nat → Rat) (r : Nat) :
    matVec b M (fun q => α * u q) r = α * matVec b M u r := by
  unfold matVec
  rw [← sumTo_mul_left']
  apply sumTo_congr'; intro c _; grind

private theorem iterMat_congr_lt (b : Nat) (M : Nat → Nat → Rat) (k : Nat) (u v : Nat → Rat)
    (h : ∀ q, q < b → u q = v q) : ∀ r, r < b → iterMat b M k u r = iterMat b M k v r := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro r _
    exact matVec_congr b M _ _ ih r

private theorem iterMat_add (b : Nat) (M : Nat → Nat → Rat) (k : Nat) (u v : Nat → Rat) (r : Nat) :
    iterMat b M k (fun q => u q + v q) r = iterMat b M k u r + iterMat b M k v r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [iterMat]
    rw [matVec_congr b M _ (fun q => iterMat b M k u q + iterMat b M k v q) (fun q _ => ih q),
        matVec_add]

private theorem iterMat_sub (b : Nat) (M : Nat → Nat → Rat) (k : Nat) (u v : Nat → Rat) (r : Nat) :
    iterMat b M k (fun q => u q - v q) r = iterMat b M k u r - iterMat b M k v r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [iterMat]
    rw [matVec_congr b M _ (fun q => iterMat b M k u q - iterMat b M k v q) (fun q _ => ih q),
        matVec_sub]

private theorem iterMat_scale (b : Nat) (M : Nat → Nat → Rat) (k : Nat) (α : Rat) (u : Nat → Rat) (r : Nat) :
    iterMat b M k (fun q => α * u q) r = α * iterMat b M k u r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [iterMat]
    rw [matVec_congr b M _ (fun q => α * iterMat b M k u q) (fun q _ => ih q),
        matVec_scale]

private theorem evalMat_congr_vec (b : Nat) (M : Nat → Nat → Rat) (p : QPoly) (u v : Nat → Rat)
    (h : ∀ q, q < b → u q = v q) : ∀ r, r < b → evalMat b M p u r = evalMat b M p v r := by
  induction p with
  | nil => intro _ _; rfl
  | cons a p ih =>
    intro r hr
    simp only [evalMat]
    rw [h r hr, matVec_congr b M _ _ ih r]

private theorem evalMat_add (b : Nat) (M : Nat → Nat → Rat) (p q : QPoly) (v : Nat → Rat) (r : Nat) :
    evalMat b M (qAdd p q) v r = evalMat b M p v r + evalMat b M q v r := by
  induction p generalizing q r with
  | nil => simp [qAdd, evalMat]
  | cons a p ih =>
    cases q with
    | nil => simp [qAdd, evalMat]
    | cons c q =>
      simp only [qAdd, evalMat]
      rw [matVec_congr b M _ (fun s => evalMat b M p v s + evalMat b M q v s) (fun s _ => ih q s),
          matVec_add]
      grind

private theorem evalMat_scale (b : Nat) (M : Nat → Nat → Rat) (c : Rat) (p : QPoly) (v : Nat → Rat) (r : Nat) :
    evalMat b M (qScale c p) v r = c * evalMat b M p v r := by
  induction p generalizing r with
  | nil => simp [qScale, evalMat]
  | cons a p ih =>
    change (c * a) * v r + matVec b M (evalMat b M (qScale c p) v) r =
           c * (a * v r + matVec b M (evalMat b M p v) r)
    rw [matVec_congr b M _ (fun s => c * evalMat b M p v s) (fun s _ => ih s), matVec_scale]
    grind

private theorem evalMat_mulX (b : Nat) (M : Nat → Nat → Rat) (p : QPoly) (v : Nat → Rat) (r : Nat) :
    evalMat b M (qMulX p) v r = matVec b M (evalMat b M p v) r := by
  simp [qMulX, evalMat]

private theorem evalMat_vec_add (b : Nat) (M : Nat → Nat → Rat) (p : QPoly) (u v : Nat → Rat) (r : Nat) :
    evalMat b M p (fun q => u q + v q) r = evalMat b M p u r + evalMat b M p v r := by
  induction p generalizing r with
  | nil => simp [evalMat]
  | cons a p ih =>
    simp only [evalMat]
    rw [matVec_congr b M _ (fun s => evalMat b M p u s + evalMat b M p v s) (fun s _ => ih s),
        matVec_add]
    grind

private theorem evalMat_vec_scale (b : Nat) (M : Nat → Nat → Rat) (p : QPoly) (c : Rat) (u : Nat → Rat) (r : Nat) :
    evalMat b M p (fun q => c * u q) r = c * evalMat b M p u r := by
  induction p generalizing r with
  | nil => simp [evalMat]
  | cons a p ih =>
    simp only [evalMat]
    rw [matVec_congr b M _ (fun s => c * evalMat b M p u s) (fun s _ => ih s), matVec_scale]
    grind

private theorem evalMat_matVec_comm (b : Nat) (M : Nat → Nat → Rat) (p : QPoly) (v : Nat → Rat) (r : Nat) :
    evalMat b M p (matVec b M v) r = matVec b M (evalMat b M p v) r := by
  induction p generalizing r with
  | nil => simp [evalMat, matVec_zero]
  | cons a p ih =>
    simp only [evalMat]
    rw [matVec_congr b M _ (fun s => matVec b M (evalMat b M p v) s) (fun s _ => ih s),
        matVec_add, matVec_scale]

private theorem evalMat_mul (b : Nat) (M : Nat → Nat → Rat) (p q : QPoly) (v : Nat → Rat) (r : Nat) :
    evalMat b M (qMul p q) v r = evalMat b M p (evalMat b M q v) r := by
  induction p generalizing r with
  | nil => simp [qMul, evalMat]
  | cons a p ih =>
    simp only [qMul, evalMat_add, evalMat_scale, evalMat_mulX, evalMat]
    rw [matVec_congr b M _ (fun s => evalMat b M p (evalMat b M q v) s) (fun s _ => ih s)]

private theorem evalMat_zero_vec (b : Nat) (M : Nat → Nat → Rat) (p : QPoly) (r : Nat) :
    evalMat b M p (fun _ => 0) r = 0 := by
  induction p generalizing r with
  | nil => rfl
  | cons a p ih =>
    simp only [evalMat]
    rw [matVec_congr b M _ (fun _ => 0) (fun q _ => ih q) r, matVec_zero]; grind

private theorem iterMat_matVec_comm (b : Nat) (M : Nat → Nat → Rat) (j : Nat) (v : Nat → Rat) (r : Nat) :
    iterMat b M j (matVec b M v) r = matVec b M (iterMat b M j v) r := by
  induction j generalizing r with
  | zero => rfl
  | succ j ihj =>
    simp only [iterMat]
    exact matVec_congr b M _ _ (fun q _ => ihj q) r

private theorem evalMat_eq_sum (b : Nat) (M : Nat → Nat → Rat) (p : QPoly) (v : Nat → Rat) (r : Nat) :
    evalMat b M p v r = sumTo p.length (fun j => qCoeff p j * iterMat b M j v r) := by
  induction p generalizing v r with
  | nil => simp [evalMat, sumTo]
  | cons a p ih =>
    simp only [evalMat, List.length]
    rw [sumTo_shift p.length]
    simp only [qCoeff, iterMat]
    congr 1
    rw [← evalMat_matVec_comm, ih (matVec b M v) r]
    apply sumTo_congr'; intro j _
    rw [iterMat_matVec_comm]

private theorem evalMat_congr_poly (b : Nat) (M : Nat → Nat → Rat) (p q : QPoly)
    (h : qEq p q) (v : Nat → Rat) (r : Nat) :
    evalMat b M p v r = evalMat b M q v r := by
  rw [evalMat_eq_sum, evalMat_eq_sum]
  have hpad : ∀ (n : Nat) (f : QPoly), f.length ≤ n →
      sumTo f.length (fun j => qCoeff f j * iterMat b M j v r) =
      sumTo n (fun j => qCoeff f j * iterMat b M j v r) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      have h0 : f.length = 0 := by omega
      rw [h0]
    | succ k ihk =>
      intro f hf
      by_cases hfk : f.length ≤ k
      · rw [show sumTo (k + 1) (fun j => qCoeff f j * iterMat b M j v r) =
                 sumTo k (fun j => qCoeff f j * iterMat b M j v r) +
                 qCoeff f k * iterMat b M k v r from rfl,
            ← ihk f hfk, qCoeff_beyond_len f k hfk]; grind
      · have hlen : f.length = k + 1 := by omega
        rw [hlen]
  rw [hpad (max p.length q.length) p (Nat.le_max_left _ _),
      hpad (max p.length q.length) q (Nat.le_max_right _ _)]
  apply sumTo_congr'; intro j _; rw [h j]

/-- Standard basis vector `e_k` on `Nat → Rat`. -/
def stdBasis (k q : Nat) : Rat := if q = k then 1 else 0

/-- 3-term recurrence polynomial `p_k(y) = det(y I - T[:k, :k])` for a tridiagonal matrix with
diagonal `d`, subdiagonal `l q = T (q + 1) q`, and superdiagonal `u q = T q (q + 1)`. -/
def tridiagPoly (d l u : Nat → Rat) : Nat → QPoly
  | 0 => [1]
  | 1 => [-d 0, 1]
  | k + 2 => qSub (qMul [-d (k + 1), 1] (tridiagPoly d l u (k + 1)))
                  (qScale (l k * u k) (tridiagPoly d l u k))

private theorem tridiagPoly_deg (d l u : Nat → Rat) (k : Nat) :
    (∀ j, k < j → qCoeff (tridiagPoly d l u k) j = 0) ∧
    qCoeff (tridiagPoly d l u k) k = 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨fun j hj => by cases j with | zero => omega | succ j => rfl, rfl⟩
    | 1 =>
      refine ⟨fun j hj => by
        cases j with | zero => omega | succ j =>
        cases j with | zero => omega | succ j => rfl, rfl⟩
    | k + 2 =>
      obtain ⟨h1z, h1l⟩ := ih (k + 1) (by omega)
      obtain ⟨h0z, _⟩ := ih k (by omega)
      have hcoeff : ∀ j, qCoeff (tridiagPoly d l u (k + 2)) j =
          (if j = 0 then -d (k + 1) * qCoeff (tridiagPoly d l u (k + 1)) 0
           else -d (k + 1) * qCoeff (tridiagPoly d l u (k + 1)) j +
                qCoeff (tridiagPoly d l u (k + 1)) (j - 1)) -
          (l k * u k) * qCoeff (tridiagPoly d l u k) j := by
        intro j
        simp only [tridiagPoly, qCoeff_sub, qCoeff_scale, qMul, qCoeff_add, qCoeff_mulX]
        cases j with
        | zero => simp [qCoeff]
        | succ j =>
          simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel,
                     qCoeff_add, qCoeff_scale, qCoeff_mulX, qCoeff]
          cases j <;> simp [qCoeff]
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [hcoeff j]
        simp only [show j ≠ 0 by omega, ↓reduceIte]
        rw [h1z j (by omega), h1z (j - 1) (by omega), h0z j (by omega)]
        grind
      · rw [hcoeff (k + 2)]
        simp only [show k + 2 ≠ 0 by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega]
        rw [h1z (k + 2) (by omega), h1l, h0z (k + 2) (by omega)]
        grind

/-- Product of the first `k` subdiagonal entries `∏_{j < k} l j`. -/
def subProd (l : Nat → Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => subProd l k * l k

private theorem subProd_ne_zero (l : Nat → Rat) (k : Nat) (hl : ∀ j, j < k → l j ≠ 0) :
    subProd l k ≠ 0 := by
  induction k with
  | zero => simp [subProd]
  | succ k ih =>
    simp only [subProd]
    exact rat_mul_ne_zero (ih (fun j hj => hl j (by omega))) (hl k (by omega))

/-- **Tridiagonal Cayley–Hamilton Theorem (Lean 4 core, all `b ≥ 1`):**
if `M` is `b × b` tridiagonal with diagonal `d`, nonzero subdiagonal `l q = M (q + 1) q`, and
superdiagonal `u q = M q (q + 1)`, then `tridiagPoly d l u b` annihilates `M` on all of `ℚ^b`. -/
theorem tridiag_cayley_hamilton (b : Nat) (hb : 1 ≤ b) (M : Nat → Nat → Rat)
    (d l u : Nat → Rat)
    (htridiag : ∀ r c, r < b → c < b →
      M r c = if r = c then d r
              else if r = c + 1 then l c
              else if c = r + 1 then u r
              else 0)
    (hl : ∀ q, q + 1 < b → l q ≠ 0) :
    ∀ w : Nat → Rat, ∀ r, r < b → evalMat b M (tridiagPoly d l u b) w r = 0 := by
  -- Action of M on standard basis vector e_k (k < b)
  have hMe : ∀ k, k < b → ∀ r, r < b →
      matVec b M (stdBasis k) r =
        (if r = k then d k else 0) +
        (if r = k + 1 then l k else 0) +
        (if k = r + 1 then u r else 0) := by
    intro k hk r hr
    unfold matVec
    rw [sumTo_single' b k _ hk (fun c _ hne => by simp [stdBasis, hne])]
    simp only [stdBasis, ↓reduceIte, Rat.mul_one]
    rw [htridiag r k hr hk]
    by_cases e1 : r = k
    · subst e1
      have n2 : ¬ (r = r + 1) := by omega
      simp [n2]
    · by_cases e2 : r = k + 1
      · subst e2
        have n3 : ¬ (k = k + 1 + 1) := by omega
        simp [e1, n3]
      · by_cases e3 : k = r + 1
        · simp only [e1, e2, e3, ↓reduceIte]; grind
        · simp only [e1, e2, e3, ↓reduceIte]; grind
  -- Key induction: for all k < b, p_k(M) e_0 = (subProd l k) • e_k
  have hp_basis : ∀ k, k < b → ∀ r, r < b →
      evalMat b M (tridiagPoly d l u k) (stdBasis 0) r = subProd l k * stdBasis k r := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk r hr
      match k with
      | 0 => simp [tridiagPoly, evalMat, subProd, matVec_zero]
      | 1 =>
        simp only [tridiagPoly, evalMat, matVec_zero, subProd]
        rw [matVec_congr b M _ (stdBasis 0) (fun q _ => by simp [evalMat, matVec_zero]) r,
            hMe 0 (by omega) r hr]
        by_cases hr0 : r = 0
        · subst hr0; simp [stdBasis]; grind
        · by_cases hr1 : r = 1
          · subst hr1; simp [stdBasis]
          · simp [stdBasis, hr0, hr1, show ¬ (0 = r + 1) by omega]
      | k + 2 =>
        have hk1 : k + 1 < b := by omega
        have hk0 : k < b := by omega
        have hstep : evalMat b M (tridiagPoly d l u (k + 2)) (stdBasis 0) r =
            -d (k + 1) * evalMat b M (tridiagPoly d l u (k + 1)) (stdBasis 0) r +
            matVec b M (evalMat b M (tridiagPoly d l u (k + 1)) (stdBasis 0)) r -
            (l k * u k) * evalMat b M (tridiagPoly d l u k) (stdBasis 0) r := by
          simp only [tridiagPoly, qSub, evalMat_add, evalMat_mul]
          have hneg : ∀ p, evalMat b M (qNeg p) (stdBasis 0) r = -evalMat b M p (stdBasis 0) r := by
            intro p
            rw [show qNeg p = qScale (-1) p by
                  clear hk hk1 hk0 ih; induction p with
                  | nil => rfl
                  | cons a p ihp =>
                    change -a :: qNeg p = (-1 * a) :: qScale (-1) p
                    rw [ihp]; congr 1; grind]
            rw [evalMat_scale]; grind
          rw [hneg, evalMat_scale]
          simp only [evalMat, matVec_zero]
          rw [matVec_congr b M _ (evalMat b M (tridiagPoly d l u (k + 1)) (stdBasis 0))
                (fun q _ => by simp [evalMat, matVec_zero]) r]
          grind
        rw [hstep,
            ih (k + 1) (by omega) hk1 r hr,
            matVec_congr b M _ (fun q => subProd l (k + 1) * stdBasis (k + 1) q)
              (fun q hq => ih (k + 1) (by omega) hk1 q hq) r,
            matVec_scale, hMe (k + 1) hk1 r hr,
            ih k (by omega) hk0 r hr]
        simp only [subProd]
        by_cases h1 : r = k + 1
        · subst h1; simp [stdBasis, show ¬ (k + 1 = k + 1 + 1) by omega, show ¬ (k + 1 = k) by omega]; grind
        · by_cases h2 : r = k + 2
          · subst h2; simp [stdBasis, h1, show ¬ (k + 2 = k) by omega, show ¬ (k + 1 = k + 2 + 1) by omega]
          · by_cases h3 : r = k
            · subst h3; simp [stdBasis, h1, h2]; grind
            · simp only [stdBasis, h1, h2, h3, show ¬ (r = k + 1 + 1) by omega,
                         show ¬ (k + 1 = r + 1) by omega, ↓reduceIte]; grind
  -- Now p_b(M) e_0 = 0!
  have hpb_e0 : ∀ r, r < b → evalMat b M (tridiagPoly d l u b) (stdBasis 0) r = 0 := by
    intro r hr
    match b with
    | 0 => omega
    | 1 =>
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [tridiagPoly, evalMat, matVec_zero]
      rw [matVec_congr 1 M _ (stdBasis 0) (fun q _ => by simp [evalMat, matVec_zero]) 0,
          hMe 0 (by omega) 0 (by omega)]
      simp [stdBasis]; grind
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := by omega
      have hk0 : k < k + 2 := by omega
      have hstep : evalMat (k + 2) M (tridiagPoly d l u (k + 2)) (stdBasis 0) r =
          -d (k + 1) * evalMat (k + 2) M (tridiagPoly d l u (k + 1)) (stdBasis 0) r +
          matVec (k + 2) M (evalMat (k + 2) M (tridiagPoly d l u (k + 1)) (stdBasis 0)) r -
          (l k * u k) * evalMat (k + 2) M (tridiagPoly d l u k) (stdBasis 0) r := by
        simp only [tridiagPoly, qSub, evalMat_add, evalMat_mul]
        have hneg : ∀ p, evalMat (k + 2) M (qNeg p) (stdBasis 0) r =
            -evalMat (k + 2) M p (stdBasis 0) r := by
          intro p
          rw [show qNeg p = qScale (-1) p by
                induction p with
                | nil => rfl
                | cons a p ihp =>
                  change -a :: qNeg p = (-1 * a) :: qScale (-1) p
                  rw [ihp]; congr 1; grind]
          rw [evalMat_scale]; grind
        rw [hneg, evalMat_scale]
        simp only [evalMat, matVec_zero]
        rw [matVec_congr (k + 2) M _ (evalMat (k + 2) M (tridiagPoly d l u (k + 1)) (stdBasis 0))
              (fun q _ => by simp [evalMat, matVec_zero]) r]
        grind
      rw [hstep,
          hp_basis (k + 1) hk1 r hr,
          matVec_congr (k + 2) M _ (fun q => subProd l (k + 1) * stdBasis (k + 1) q)
            (fun q hq => hp_basis (k + 1) hk1 q hq) r,
          matVec_scale, hMe (k + 1) hk1 r hr,
          hp_basis k hk0 r hr]
      simp only [subProd]
      have hnr2 : ¬ (r = k + 2) := by omega
      by_cases h1 : r = k + 1
      · subst h1; simp [stdBasis, hnr2, show ¬ (k + 1 = k) by omega]; grind
      · by_cases h3 : r = k
        · subst h3; simp [stdBasis, h1, hnr2]; grind
        · simp only [stdBasis, h1, hnr2, h3, show ¬ (r = k + 1 + 1) by omega,
                     show ¬ (k + 1 = r + 1) by omega, ↓reduceIte]; grind
  -- Hence p_b(M) e_k = 0 for every k < b!
  have hpb_ek : ∀ k, k < b → ∀ r, r < b →
      evalMat b M (tridiagPoly d l u b) (stdBasis k) r = 0 := by
    intro k hk r hr
    have hprod_ne : subProd l k ≠ 0 := subProd_ne_zero l k (fun j hj => hl j (by omega))
    have hcomm : evalMat b M (tridiagPoly d l u b) (fun q => subProd l k * stdBasis k q) r = 0 := by
      rw [← evalMat_congr_vec b M (tridiagPoly d l u b) _ _ (fun q hq => hp_basis k hk q hq) r hr,
          ← evalMat_mul, evalMat_congr_poly b M _ _ (qMul_comm_eq _ _),
          evalMat_mul,
          evalMat_congr_vec b M (tridiagPoly d l u k) _ (fun _ => 0) hpb_e0 r hr,
          evalMat_zero_vec]
    rw [evalMat_vec_scale] at hcomm
    rcases Rat.mul_eq_zero.mp hcomm with h0 | hz
    · exact absurd h0 hprod_ne
    · exact hz
  -- Expand arbitrary w = ∑_{k < b} w k • e_k!
  intro w r hr
  have hw_expand : ∀ m, m ≤ b → ∀ q, q < b →
      (if q < m then w q else 0) = sumTo m (fun k => w k * stdBasis k q) := by
    intro m
    induction m with
    | zero => intro _ q _; simp [sumTo]
    | succ m ihm =>
      intro hm q hq
      simp only [sumTo]
      rw [← ihm (by omega) q hq]
      by_cases hqm : q = m
      · subst hqm; simp [stdBasis]
      · by_cases hlt : q < m
        · simp [stdBasis, hqm, hlt, show q < m + 1 by omega]
        · simp [stdBasis, hqm, hlt, show ¬ (q < m + 1) by omega]
  have heval_sum : ∀ m, m ≤ b → ∀ r, r < b →
      evalMat b M (tridiagPoly d l u b) (fun q => sumTo m (fun k => w k * stdBasis k q)) r =
      sumTo m (fun k => w k * evalMat b M (tridiagPoly d l u b) (stdBasis k) r) := by
    intro m
    induction m with
    | zero =>
      intro _ r _
      simp only [sumTo]
      exact evalMat_zero_vec b M (tridiagPoly d l u b) r
    | succ m ihm =>
      intro hm r hr'
      simp only [sumTo]
      rw [evalMat_vec_add, ihm (by omega) r hr', evalMat_vec_scale]
  rw [evalMat_congr_vec b M _ w (fun q => sumTo b (fun k => w k * stdBasis k q))
        (fun q hq => by have := hw_expand b (Nat.le_refl b) q hq; simpa [hq] using this) r hr,
      heval_sum b (Nat.le_refl b) r hr]
  apply sumTo_zero'; intro k hk
  rw [hpb_ek k hk r hr]; grind

/-- If a monic degree-`d` polynomial `p` annihilates `M`, then vanishing of `u · M^j w` for all
`j < d` extends to ALL `j : Nat`. -/
theorem blind_extend_all (b d : Nat) (M : Nat → Nat → Rat) (p : QPoly)
    (hdeg : (∀ j, d < j → qCoeff p j = 0) ∧ qCoeff p d = 1)
    (hann : ∀ w : Nat → Rat, ∀ r, r < b → evalMat b M p w r = 0)
    (u w : Nat → Rat)
    (hinit : ∀ j, j < d → dot b u (iterMat b M j w) = 0) :
    ∀ j, dot b u (iterMat b M j w) = 0 := by
  -- Express M^d v = - ∑_{i < d} c_i M^i v
  have hstep : ∀ v : Nat → Rat, ∀ r, r < b →
      iterMat b M d v r = - sumTo d (fun i => qCoeff p i * iterMat b M i v r) := by
    intro v r hr
    have h0 := hann v r hr
    rw [evalMat_eq_sum] at h0
    have hlen : d < p.length := by
      by_cases hlt : d < p.length
      · exact hlt
      · exfalso
        have := qCoeff_beyond_len p d (by omega)
        rw [hdeg.2] at this; exact absurd this (by decide)
    -- Split sumTo p.length at d + 1
    have htail : ∀ m, d + 1 ≤ m →
        sumTo m (fun j => qCoeff p j * iterMat b M j v r) =
        sumTo (d + 1) (fun j => qCoeff p j * iterMat b M j v r) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases heq : d + 1 = m + 1
        · rw [heq]
        · rw [show sumTo (m + 1) (fun j => qCoeff p j * iterMat b M j v r) =
                   sumTo m (fun j => qCoeff p j * iterMat b M j v r) +
                   qCoeff p m * iterMat b M m v r from rfl,
              ihm (by omega), hdeg.1 m (by omega)]; grind
    rw [htail p.length (by omega)] at h0
    simp only [sumTo, hdeg.2, Rat.one_mul] at h0
    grind
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hlt : j < d
    · exact hinit j hlt
    · let k := j - d
      have hjk : j = d + k := by omega
      have hiter_add : ∀ a c r, r < b →
          iterMat b M (a + c) w r = iterMat b M a (iterMat b M c w) r := by
        intro a c
        induction a with
        | zero => intro r _; simp [iterMat]
        | succ a iha =>
          intro r _
          rw [show a + 1 + c = (a + c) + 1 by omega]
          simp only [iterMat]
          exact matVec_congr b M _ _ iha r
      unfold dot
      have hcongr : sumTo b (fun r => u r * iterMat b M j w r) =
          sumTo b (fun r => u r * (- sumTo d (fun i => qCoeff p i * iterMat b M i (iterMat b M k w) r))) := by
        apply sumTo_congr'; intro r hr
        rw [hjk, hiter_add d k r hr, hstep (iterMat b M k w) r hr]
      rw [hcongr]
      have hneg_out : sumTo b (fun r => u r * (- sumTo d (fun i => qCoeff p i * iterMat b M i (iterMat b M k w) r))) =
          - sumTo d (fun i => qCoeff p i * sumTo b (fun r => u r * iterMat b M (i + k) w r)) := by
        have h1 : sumTo b (fun r => u r * (- sumTo d (fun i => qCoeff p i * iterMat b M i (iterMat b M k w) r))) =
            (-1 : Rat) * sumTo b (fun r => sumTo d (fun i => u r * (qCoeff p i * iterMat b M (i + k) w r))) := by
          rw [← sumTo_mul_left']
          apply sumTo_congr'; intro r hr
          have h2 : sumTo d (fun i => u r * (qCoeff p i * iterMat b M (i + k) w r)) =
              u r * sumTo d (fun i => qCoeff p i * iterMat b M i (iterMat b M k w) r) := by
            rw [← sumTo_mul_left']
            apply sumTo_congr'; intro i _
            rw [hiter_add i k r hr]
          rw [h2]; grind
        rw [h1, sumTo_swap']
        have h3 : sumTo d (fun i => sumTo b (fun r => u r * (qCoeff p i * iterMat b M (i + k) w r))) =
            sumTo d (fun i => qCoeff p i * sumTo b (fun r => u r * iterMat b M (i + k) w r)) := by
          apply sumTo_congr'; intro i _
          rw [← sumTo_mul_left']
          apply sumTo_congr'; intro r _; grind
        rw [h3]; grind
      rw [hneg_out]
      have hz : sumTo d (fun i => qCoeff p i * sumTo b (fun r => u r * iterMat b M (i + k) w r)) = 0 := by
        apply sumTo_zero'; intro i hi
        have hih := ih (i + k) (by omega)
        unfold dot at hih
        rw [hih]; grind
      rw [hz]; grind

/-! ## 3. Single-Chain Cyclicity for `ringTE` and `ringTI` (All `b ≥ 1`) -/

/-- Exact 2-site defect identity for `T_E + 2I` (`b ≥ 2`):
`s · (T_E + 2I) w = (1/2) w_{b-2} − ((2b + 1)/(2b − 1)) w_{b-1}`. -/
theorem sensor_TE_plus2 (b : Nat) (hb : 2 ≤ b) (w : Nat → Rat) :
    dot b (ringSensor b) (matVec b (shiftMat (ringTE b) 2) w) =
    (1 / 2) * w (b - 2) - ((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1)) * w (b - 1) := by
  unfold dot matVec
  have hswap : sumTo b (fun r => ringSensor b r * sumTo b (fun c => shiftMat (ringTE b) 2 r c * w c)) =
      sumTo b (fun c => (sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r c)) * w c) := by
    have h1 : sumTo b (fun r => ringSensor b r * sumTo b (fun c => shiftMat (ringTE b) 2 r c * w c)) =
        sumTo b (fun r => sumTo b (fun c => ringSensor b r * shiftMat (ringTE b) 2 r c * w c)) := by
      apply sumTo_congr'; intro r _
      rw [← sumTo_mul_left']
      apply sumTo_congr'; intro c _; grind
    rw [h1, sumTo_swap']
    apply sumTo_congr'; intro c _
    rw [← sumTo_mul_right']
  rw [hswap]
  have hnot1 : ¬ (b ≤ 1) := by omega
  have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
    have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
    have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
      have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
      push_cast at this; grind
    push_cast at hq; rw [hc] at hq; grind
  have hcol : ∀ c, c < b →
      sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r c) =
      if c = b - 2 then (1 / 2 : Rat)
      else if c = b - 1 then -((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1))
      else 0 := by
    intro c hc
    -- Sum over at most 3 neighbors r ∈ {c - 1, c, c + 1}
    have hsupp : ∀ r, r < b → r ≠ c → r ≠ c + 1 → c ≠ r + 1 →
        ringSensor b r * shiftMat (ringTE b) 2 r c = 0 := by
      intro r _ h1 h2 h3
      unfold shiftMat ringTE
      simp [hnot1, h1, h2, h3]
    by_cases hlast : c = b - 1
    · subst hlast
      have hsum : sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r (b - 1)) =
          ringSensor b (b - 2) * shiftMat (ringTE b) 2 (b - 2) (b - 1) +
          ringSensor b (b - 1) * shiftMat (ringTE b) 2 (b - 1) (b - 1) := by
        have hcongr : sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r (b - 1)) =
            sumTo b (fun r =>
              (if r = b - 2 then ringSensor b (b - 2) * shiftMat (ringTE b) 2 (b - 2) (b - 1) else 0) +
              (if r = b - 1 then ringSensor b (b - 1) * shiftMat (ringTE b) 2 (b - 1) (b - 1) else 0)) := by
          apply sumTo_congr'; intro r hr
          by_cases e1 : r = b - 2
          · subst e1; simp [show b - 2 ≠ b - 1 by omega]
          · by_cases e2 : r = b - 1
            · subst e2; simp [e1]
            · simp only [e1, e2, ↓reduceIte]; rw [hsupp r hr e2 (by omega) (by omega)]; grind
        rw [hcongr, sumTo_add',
            sumTo_single' b (b - 2) _ (by omega) (fun r _ hne => by simp [hne]),
            sumTo_single' b (b - 1) _ (by omega) (fun r _ hne => by simp [hne])]
        simp
      rw [hsum]
      simp only [show b - 1 ≠ b - 2 by omega, ↓reduceIte]
      unfold ringSensor shiftMat ringTE
      have hbm : b - 2 + 1 = b - 1 := by omega
      simp only [hnot1, hbm, show ¬ (b - 1 = b) by omega, show ¬ (b - 2 = b) by omega,
                 show b - 1 + 1 = b by omega, show ¬ (b - 2 = b - 1) by omega,
                 show ¬ (b - 1 = 0) by omega, ↓reduceIte]
      -- (1/2) * 2 + 1 * (-2(4b-1)/(2b-1) + 2) = -(2b+1)/(2b-1)
      have halg : (1 / 2 : Rat) * (2 + 0) + 1 * (-((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) + 2) =
          -((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1)) := by
        have hd1 := Rat.div_mul_cancel h2b1 (a := 2 * (4 * (b : Rat) - 1))
        have hd2 := Rat.div_mul_cancel h2b1 (a := 2 * (b : Rat) + 1)
        have hdiff : (((1 / 2 : Rat) * (2 + 0) + 1 * (-((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) + 2)) -
            (-((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1)))) * (2 * (b : Rat) - 1) = 0 := by grind
        rcases Rat.mul_eq_zero.mp hdiff with hz | h0
        · grind
        · exact absurd h0 h2b1
      exact halg
    · by_cases h0 : c = 0
      · subst h0
        have hsum : sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r 0) =
            ringSensor b 0 * shiftMat (ringTE b) 2 0 0 +
            ringSensor b 1 * shiftMat (ringTE b) 2 1 0 := by
          have hcongr : sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r 0) =
              sumTo b (fun r =>
                (if r = 0 then ringSensor b 0 * shiftMat (ringTE b) 2 0 0 else 0) +
                (if r = 1 then ringSensor b 1 * shiftMat (ringTE b) 2 1 0 else 0)) := by
            apply sumTo_congr'; intro r hr
            by_cases e1 : r = 0
            · subst e1; simp
            · by_cases e2 : r = 1
              · subst e2; simp
              · simp only [e1, e2, ↓reduceIte]; rw [hsupp r hr e1 e2 (by omega)]; grind
          rw [hcongr, sumTo_add',
              sumTo_single' b 0 _ (by omega) (fun r _ hne => by simp [hne]),
              sumTo_single' b 1 _ (by omega) (fun r _ hne => by simp [hne])]
          simp
        rw [hsum]
        unfold ringSensor shiftMat ringTE
        by_cases hb2 : b = 2
        · subst hb2; simp; grind
        · simp only [hnot1, show ¬ (0 = b - 2) by omega, show ¬ (0 = b - 1) by omega,
                     show ¬ (0 + 1 = b) by omega, show ¬ (1 + 1 = b) by omega,
                     show ¬ (1 = 0) by omega, ↓reduceIte]
          grind
      · -- 1 ≤ c ≤ b - 2
        have hsum : sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r c) =
            ringSensor b (c - 1) * shiftMat (ringTE b) 2 (c - 1) c +
            ringSensor b c * shiftMat (ringTE b) 2 c c +
            ringSensor b (c + 1) * shiftMat (ringTE b) 2 (c + 1) c := by
          have hcongr : sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r c) =
              sumTo b (fun r =>
                (if r = c - 1 then ringSensor b (c - 1) * shiftMat (ringTE b) 2 (c - 1) c else 0) +
                (if r = c then ringSensor b c * shiftMat (ringTE b) 2 c c else 0) +
                (if r = c + 1 then ringSensor b (c + 1) * shiftMat (ringTE b) 2 (c + 1) c else 0)) := by
            apply sumTo_congr'; intro r hr
            by_cases e1 : r = c - 1
            · rw [e1]; simp [show c - 1 ≠ c by omega, show c - 1 ≠ c + 1 by omega]
            · by_cases e2 : r = c
              · rw [e2]; simp [show c ≠ c - 1 by omega, show c ≠ c + 1 by omega]
              · by_cases e3 : r = c + 1
                · rw [e3]; simp [show c + 1 ≠ c - 1 by omega, show c + 1 ≠ c by omega]
                · simp only [e1, e2, e3, ↓reduceIte]; rw [hsupp r hr e2 e3 (by omega)]; grind
          rw [hcongr, sumTo_add', sumTo_add',
              sumTo_single' b (c - 1) _ (by omega) (fun r _ hne => by simp [hne]),
              sumTo_single' b c _ (by omega) (fun r _ hne => by simp [hne]),
              sumTo_single' b (c + 1) _ (by omega) (fun r _ hne => by simp [hne])]
          simp
        rw [hsum]
        unfold ringSensor shiftMat ringTE
        have hcm1 : (c - 1) + 1 = c := by omega
        simp only [hnot1, h0, hlast, hcm1, show ¬ (c + 1 = b) by omega,
                   show ¬ (c - 1 = c) by omega, show ¬ (c - 1 = c + 1) by omega,
                   show ¬ (c + 1 = c) by omega, ↓reduceIte]
        by_cases hpen : c = b - 2
        · subst hpen
          simp only [show b - 2 + 1 + 1 = b by omega, ↓reduceIte]
          grind
        · simp only [hpen, show ¬ (c + 1 + 1 = b) by omega, show ¬ (c = b) by omega, ↓reduceIte]
          grind
  have hfinal : sumTo b (fun c => (sumTo b (fun r => ringSensor b r * shiftMat (ringTE b) 2 r c)) * w c) =
      sumTo b (fun c =>
        (if c = b - 2 then (1 / 2 : Rat) * w (b - 2) else 0) +
        (if c = b - 1 then -((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1)) * w (b - 1) else 0)) := by
    apply sumTo_congr'; intro c hc
    rw [hcol c hc]
    by_cases e1 : c = b - 2
    · subst e1; simp [show b - 2 ≠ b - 1 by omega]
    · by_cases e2 : c = b - 1
      · subst e2; simp [e1]
      · simp [e1, e2]
  rw [hfinal, sumTo_add',
      sumTo_single' b (b - 2) _ (by omega) (fun c _ hne => by simp [hne]),
      sumTo_single' b (b - 1) _ (by omega) (fun c _ hne => by simp [hne])]
  simp; grind

/-- Exact 2-site defect identity for `T_I + 2I` (`b ≥ 2`):
`s · (T_I + 2I) w = ((b - 1)/(2b - 3)) w_{b-2} − ((2b - 2)/(2b - 1)) w_{b-1}`. -/
theorem sensor_TI_plus2 (b : Nat) (hb : 2 ≤ b) (w : Nat → Rat) :
    dot b (ringSensor b) (matVec b (shiftMat (ringTI b) 2) w) =
    (((b : Rat) - 1) / (2 * (b : Rat) - 3)) * w (b - 2) -
    ((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1)) * w (b - 1) := by
  unfold dot matVec
  have hswap : sumTo b (fun r => ringSensor b r * sumTo b (fun c => shiftMat (ringTI b) 2 r c * w c)) =
      sumTo b (fun c => (sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r c)) * w c) := by
    have h1 : sumTo b (fun r => ringSensor b r * sumTo b (fun c => shiftMat (ringTI b) 2 r c * w c)) =
        sumTo b (fun r => sumTo b (fun c => ringSensor b r * shiftMat (ringTI b) 2 r c * w c)) := by
      apply sumTo_congr'; intro r _
      rw [← sumTo_mul_left']
      apply sumTo_congr'; intro c _; grind
    rw [h1, sumTo_swap']
    apply sumTo_congr'; intro c _
    rw [← sumTo_mul_right']
  rw [hswap]
  have hnot1 : ¬ (b ≤ 1) := by omega
  have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
    have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
    have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
      have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
      push_cast at this; grind
    push_cast at hq; rw [hc] at hq; grind
  have h2b3 : 2 * (b : Rat) - 3 ≠ 0 := by
    have hq : ((2 * (b - 2) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 2) + 1 ≠ 0)
    have hc : ((b - 2 : Nat) : Rat) = (b : Rat) - 2 := by
      have : ((b - 2 + 2 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 2 + 2 = b)
      push_cast at this; grind
    push_cast at hq; rw [hc] at hq; grind
  have hcol : ∀ c, c < b →
      sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r c) =
      if c = b - 2 then ((b : Rat) - 1) / (2 * (b : Rat) - 3)
      else if c = b - 1 then -((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1))
      else 0 := by
    intro c hc
    have hsupp : ∀ r, r < b → r ≠ c → r ≠ c + 1 → c ≠ r + 1 →
        ringSensor b r * shiftMat (ringTI b) 2 r c = 0 := by
      intro r _ h1 h2 h3
      unfold shiftMat ringTI
      simp [hnot1, h1, h2, h3]
    by_cases hlast : c = b - 1
    · subst hlast
      have hsum : sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r (b - 1)) =
          ringSensor b (b - 2) * shiftMat (ringTI b) 2 (b - 2) (b - 1) +
          ringSensor b (b - 1) * shiftMat (ringTI b) 2 (b - 1) (b - 1) := by
        have hcongr : sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r (b - 1)) =
            sumTo b (fun r =>
              (if r = b - 2 then ringSensor b (b - 2) * shiftMat (ringTI b) 2 (b - 2) (b - 1) else 0) +
              (if r = b - 1 then ringSensor b (b - 1) * shiftMat (ringTI b) 2 (b - 1) (b - 1) else 0)) := by
          apply sumTo_congr'; intro r hr
          by_cases e1 : r = b - 2
          · subst e1; simp [show b - 2 ≠ b - 1 by omega]
          · by_cases e2 : r = b - 1
            · subst e2; simp [e1]
            · simp only [e1, e2, ↓reduceIte]; rw [hsupp r hr e2 (by omega) (by omega)]; grind
        rw [hcongr, sumTo_add',
            sumTo_single' b (b - 2) _ (by omega) (fun r _ hne => by simp [hne]),
            sumTo_single' b (b - 1) _ (by omega) (fun r _ hne => by simp [hne])]
        simp
      rw [hsum]
      simp only [show b - 1 ≠ b - 2 by omega, ↓reduceIte]
      unfold ringSensor shiftMat ringTI
      simp only [hnot1, show ¬ (b - 2 + 1 = b) by omega, show b - 1 + 1 = b by omega,
                 show ¬ (b - 2 = b - 1) by omega, show ¬ (b - 2 = b - 1 + 1) by omega,
                 show b - 1 = b - 2 + 1 by omega, ↓reduceIte]
      have hcast2 : ((b - 2 : Nat) : Rat) = (b : Rat) - 2 := by
        have : ((b - 2 + 2 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 2 + 2 = b)
        push_cast at this; grind
      rw [hcast2]
      have hden_eq : 2 * ((b : Rat) - 2) + 3 = 2 * (b : Rat) - 1 := by grind
      rw [hden_eq]
      have hmul : ((1 / 2 : Rat) * (4 * ((b : Rat) - 2 + 1) / (2 * (b : Rat) - 1) + 0) +
                   1 * (-((2 * (4 * (b : Rat) - 3)) / (2 * (b : Rat) - 1)) + 2)) * (2 * (b : Rat) - 1) =
          -(2 * (b : Rat) - 2) := by
        have ha : (4 * ((b : Rat) - 2 + 1) / (2 * (b : Rat) - 1)) * (2 * (b : Rat) - 1) =
            4 * ((b : Rat) - 2 + 1) := Rat.div_mul_cancel h2b1
        have hb' : ((2 * (4 * (b : Rat) - 3)) / (2 * (b : Rat) - 1)) * (2 * (b : Rat) - 1) =
            2 * (4 * (b : Rat) - 3) := Rat.div_mul_cancel h2b1
        grind
      have hmul2 : (-((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1))) * (2 * (b : Rat) - 1) =
          -(2 * (b : Rat) - 2) := by
        have := Rat.div_mul_cancel h2b1 (a := 2 * (b : Rat) - 2)
        grind
      have hdiff : (((1 / 2 : Rat) * (4 * ((b : Rat) - 2 + 1) / (2 * (b : Rat) - 1) + 0) +
                     1 * (-((2 * (4 * (b : Rat) - 3)) / (2 * (b : Rat) - 1)) + 2)) -
                    (-((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1)))) * (2 * (b : Rat) - 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hdiff with hz | h0
      · grind
      · exact absurd h0 h2b1
    · by_cases h0 : c = 0
      · subst h0
        have hsum : sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r 0) =
            ringSensor b 0 * shiftMat (ringTI b) 2 0 0 +
            ringSensor b 1 * shiftMat (ringTI b) 2 1 0 := by
          have hcongr : sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r 0) =
              sumTo b (fun r =>
                (if r = 0 then ringSensor b 0 * shiftMat (ringTI b) 2 0 0 else 0) +
                (if r = 1 then ringSensor b 1 * shiftMat (ringTI b) 2 1 0 else 0)) := by
            apply sumTo_congr'; intro r hr
            by_cases e1 : r = 0
            · subst e1; simp
            · by_cases e2 : r = 1
              · subst e2; simp
              · simp only [e1, e2, ↓reduceIte]; rw [hsupp r hr e1 e2 (by omega)]; grind
          rw [hcongr, sumTo_add',
              sumTo_single' b 0 _ (by omega) (fun r _ hne => by simp [hne]),
              sumTo_single' b 1 _ (by omega) (fun r _ hne => by simp [hne])]
          simp
        rw [hsum]
        unfold ringSensor shiftMat ringTI
        by_cases hb2 : b = 2
        · subst hb2; simp; grind
        · simp only [hnot1, show ¬ (0 = b - 2) by omega, show ¬ (0 = b - 1) by omega,
                     show ¬ (0 + 1 = b) by omega, show ¬ (1 + 1 = b) by omega,
                     show ¬ (1 = 0) by omega, ↓reduceIte]
          grind
      · -- 1 ≤ c ≤ b - 2
        have hsum : sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r c) =
            ringSensor b (c - 1) * shiftMat (ringTI b) 2 (c - 1) c +
            ringSensor b c * shiftMat (ringTI b) 2 c c +
            ringSensor b (c + 1) * shiftMat (ringTI b) 2 (c + 1) c := by
          have hcongr : sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r c) =
              sumTo b (fun r =>
                (if r = c - 1 then ringSensor b (c - 1) * shiftMat (ringTI b) 2 (c - 1) c else 0) +
                (if r = c then ringSensor b c * shiftMat (ringTI b) 2 c c else 0) +
                (if r = c + 1 then ringSensor b (c + 1) * shiftMat (ringTI b) 2 (c + 1) c else 0)) := by
            apply sumTo_congr'; intro r hr
            by_cases e1 : r = c - 1
            · rw [e1]; simp [show c - 1 ≠ c by omega, show c - 1 ≠ c + 1 by omega]
            · by_cases e2 : r = c
              · rw [e2]; simp [show c ≠ c - 1 by omega, show c ≠ c + 1 by omega]
              · by_cases e3 : r = c + 1
                · rw [e3]; simp [show c + 1 ≠ c - 1 by omega, show c + 1 ≠ c by omega]
                · simp only [e1, e2, e3, ↓reduceIte]; rw [hsupp r hr e2 e3 (by omega)]; grind
          rw [hcongr, sumTo_add', sumTo_add',
              sumTo_single' b (c - 1) _ (by omega) (fun r _ hne => by simp [hne]),
              sumTo_single' b c _ (by omega) (fun r _ hne => by simp [hne]),
              sumTo_single' b (c + 1) _ (by omega) (fun r _ hne => by simp [hne])]
          simp
        rw [hsum]
        unfold ringSensor shiftMat ringTI
        have hcm1 : (c - 1) + 1 = c := by omega
        simp only [hnot1, hlast, hcm1, show ¬ (c + 1 = b) by omega,
                   show ¬ (c - 1 = c) by omega, show ¬ (c - 1 = c + 1) by omega,
                   show ¬ (c + 1 = c) by omega, ↓reduceIte]
        have hcast_c1 : ((c - 1 : Nat) : Rat) = (c : Rat) - 1 := by
          have : ((c - 1 + 1 : Nat) : Rat) = (c : Rat) := by exact_mod_cast (by omega : c - 1 + 1 = c)
          push_cast at this; grind
        have h2c1 : 2 * (c : Rat) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * c + 1 ≠ 0)
        rw [hcast_c1]
        have hden_eq : 2 * ((c : Rat) - 1) + 3 = 2 * (c : Rat) + 1 := by grind
        rw [hden_eq]
        by_cases hpen : c = b - 2
        · subst hpen
          have hcast2 : ((b - 2 : Nat) : Rat) = (b : Rat) - 2 := by
            have : ((b - 2 + 2 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 2 + 2 = b)
            push_cast at this; grind
          simp only [show b - 2 + 1 + 1 = b by omega, ↓reduceIte]
          rw [hcast2] at h2c1 ⊢
          have hden2 : 2 * ((b : Rat) - 2) + 1 = 2 * (b : Rat) - 3 := by grind
          rw [hden2]
          have ha := Rat.div_mul_cancel h2b3 (a := 2 * ((b : Rat) - 2 - 1 + 1))
          have hb' := Rat.div_mul_cancel h2b3 (a := 2 * ((b : Rat) - 2 + 1))
          have hc' := Rat.div_mul_cancel h2b3 (a := (b : Rat) - 1)
          have hdiff : (((1 / 2 : Rat) * (2 * ((b : Rat) - 2 - 1 + 1) / (2 * (b : Rat) - 3) + 0) +
                         (1 / 2 : Rat) * (-4 + 2) +
                         1 * (2 * ((b : Rat) - 2 + 1) / (2 * (b : Rat) - 3) + 0)) -
                        ((b : Rat) - 1) / (2 * (b : Rat) - 3)) * (2 * (b : Rat) - 3) = 0 := by grind
          rcases Rat.mul_eq_zero.mp hdiff with hz | h0
          · grind
          · exact absurd h0 h2b3
        · simp only [hpen, show ¬ (c + 1 + 1 = b) by omega, show ¬ (c = b) by omega, ↓reduceIte]
          have ha := Rat.div_mul_cancel h2c1 (a := 2 * ((c : Rat) - 1 + 1))
          have hb' := Rat.div_mul_cancel h2c1 (a := 2 * ((c : Rat) + 1))
          have hmul : ((1 / 2 : Rat) * (2 * ((c : Rat) - 1 + 1) / (2 * (c : Rat) + 1) + 0) +
                       (1 / 2 : Rat) * (-4 + 2) +
                       (1 / 2 : Rat) * (2 * ((c : Rat) + 1) / (2 * (c : Rat) + 1) + 0)) *
                       (2 * (c : Rat) + 1) = 0 := by grind
          rcases Rat.mul_eq_zero.mp hmul with hz | h0
          · exact hz
          · exact absurd h0 h2c1
  have hfinal : sumTo b (fun c => (sumTo b (fun r => ringSensor b r * shiftMat (ringTI b) 2 r c)) * w c) =
      sumTo b (fun c =>
        (if c = b - 2 then (((b : Rat) - 1) / (2 * (b : Rat) - 3)) * w (b - 2) else 0) +
        (if c = b - 1 then -((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1)) * w (b - 1) else 0)) := by
    apply sumTo_congr'; intro c hc
    rw [hcol c hc]
    by_cases e1 : c = b - 2
    · subst e1; simp [show b - 2 ≠ b - 1 by omega]
    · by_cases e2 : c = b - 1
      · subst e2; simp [e1]
      · simp [e1, e2]
  rw [hfinal, sumTo_add',
      sumTo_single' b (b - 2) _ (by omega) (fun c _ hne => by simp [hne]),
      sumTo_single' b (b - 1) _ (by omega) (fun c _ hne => by simp [hne])]
  simp; grind

/-- **Tridiagonal 2-site-sensor uniqueness lemma (`b ≥ 2`):**
if `M` is `b × b` tridiagonal with nonzero subdiagonal `l q = M (q + 1) q`, and `u` is supported
on `{b - 2, b - 1}` with `u (b - 2) ≠ 0`, then any `v` satisfying `v (b - 1) = 0` and
`∀ j < b - 1, u · M^j v = 0` vanishes identically on `0..b-1`. -/
private theorem tridiag_twosite_zero (b : Nat) (hb : 2 ≤ b) (M : Nat → Nat → Rat)
    (d l u_sup : Nat → Rat)
    (htridiag : ∀ r c, r < b → c < b →
      M r c = if r = c then d r
              else if r = c + 1 then l c
              else if c = r + 1 then u_sup r
              else 0)
    (hl : ∀ q, q + 1 < b → l q ≠ 0)
    (u0 u1 : Rat) (hu0 : u0 ≠ 0)
    (v : Nat → Rat) (hv_last : v (b - 1) = 0)
    (hblind : ∀ j, j < b - 1 →
      u0 * iterMat b M j v (b - 2) + u1 * iterMat b M j v (b - 1) = 0) :
    ∀ q, q < b → v q = 0 := by
  -- Prove by induction on m (0 ≤ m ≤ b - 1) that ∀ q, b - 1 - m ≤ q → q < b → v q = 0
  have htail : ∀ m, m < b → ∀ q, b - 1 - m ≤ q → q < b → v q = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ q hq1 hq2
      have : q = b - 1 := by omega
      rw [this]; exact hv_last
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      -- Let p = b - 2 - m. Show v p = 0!
      let p := b - 2 - m
      have hp_lt : p < b - 1 := by omega
      -- Propagation lemma: for j ≤ m, (M^j v) r = 0 for all r > p + j, and
      -- (M^j v) (p + j) = (∏_{t=0}^{j-1} l (p + t)) * v p
      have hprop : ∀ j, j ≤ m →
          (∀ r, p + j < r → r < b → iterMat b M j v r = 0) ∧
          ∃ c : Rat, c ≠ 0 ∧ iterMat b M j v (p + j) = c * v p := by
        intro j
        induction j with
        | zero =>
          intro _
          refine ⟨fun r hr1 hr2 => hprev r (by omega) hr2, 1, by decide, by simp [iterMat]⟩
        | succ j ihj =>
          intro hjm
          obtain ⟨hz, c, hc, hfront⟩ := ihj (by omega)
          refine ⟨?_, l (p + j) * c, rat_mul_ne_zero (hl (p + j) (by omega)) hc, ?_⟩
          · intro r hr1 hr2
            simp only [iterMat, matVec]
            apply sumTo_zero'; intro col hcol
            by_cases hgt : p + j < col
            · rw [hz col hgt hcol]; grind
            · rw [htridiag r col hr2 hcol]
              have n1 : ¬ (r = col) := by omega
              have n2 : ¬ (r = col + 1) := by omega
              have n3 : ¬ (col = r + 1) := by omega
              simp [n1, n2, n3]
          · simp only [iterMat, matVec]
            rw [sumTo_single' b (p + j) _ (by omega) (fun col hcol hne => by
              by_cases hgt : p + j < col
              · rw [hz col hgt hcol]; grind
              · rw [htridiag (p + (j + 1)) col (by omega) hcol]
                have n1 : ¬ (p + (j + 1) = col) := by omega
                have n2 : ¬ (p + (j + 1) = col + 1) := by omega
                have n3 : ¬ (col = p + (j + 1) + 1) := by omega
                simp [n1, n2, n3])]
            rw [htridiag (p + (j + 1)) (p + j) (by omega) (by omega), hfront]
            have n1 : ¬ (p + (j + 1) = p + j) := by omega
            have e2 : p + (j + 1) = p + j + 1 := by omega
            simp only [n1, e2, ↓reduceIte]; grind
      obtain ⟨hz_m, c, hc, hfront_m⟩ := hprop m (Nat.le_refl m)
      have hpm : p + m = b - 2 := by omega
      have hbm1 : iterMat b M m v (b - 1) = 0 := hz_m (b - 1) (by omega) (by omega)
      have hbm2 : iterMat b M m v (b - 2) = c * v p := by rw [← hpm]; exact hfront_m
      have hb_m := hblind m (by omega)
      rw [hbm1, hbm2] at hb_m
      have hvp : v p = 0 := by
        have hmul : (u0 * c) * v p = 0 := by grind
        rcases Rat.mul_eq_zero.mp hmul with h0 | hv0
        · exact absurd h0 (rat_mul_ne_zero hu0 hc)
        · exact hv0
      intro q hq1 hq2
      by_cases hqp : q = p
      · rw [hqp]; exact hvp
      · exact hprev q (by omega) hq2
  intro q hq
  exact htail (b - 1) (by omega) q (by omega) hq

/-- **Cyclicity of `ringSensor b` for `ringTE b` (all `b ≥ 1`):**
if `s · T_E^j w = 0` for all `j < b`, then `w = 0` on `0..b-1`. -/
theorem ring_TE_cyclic (b : Nat) (hb : 1 ≤ b) (w : Nat → Rat)
    (hblind : ∀ j, j < b → dot b (ringSensor b) (iterMat b (ringTE b) j w) = 0) :
    ∀ q, q < b → w q = 0 := by
  by_cases hb1 : b = 1
  · subst hb1
    intro q hq
    have hq0 : q = 0 := by omega
    subst hq0
    have h0 := hblind 0 (by omega)
    simp [dot, sumTo, ringSensor, iterMat] at h0
    exact h0
  · have hb2 : 2 ≤ b := by omega
    have hnot1 : ¬ (b ≤ 1) := by omega
    -- First identify the tridiagonal structure of ringTE b
    let dE : Nat → Rat := fun r =>
      if r = 0 then -3
      else if r + 1 = b then -((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1))
      else -4
    let lE : Nat → Rat := fun _ => 1
    let uE : Nat → Rat := fun r => if r + 2 = b then 2 else 1
    have htri : ∀ r c, r < b → c < b →
        ringTE b r c = if r = c then dE r
                       else if r = c + 1 then lE c
                       else if c = r + 1 then uE r
                       else 0 := by
      intro r c _ _
      unfold ringTE
      simp only [hnot1, ↓reduceIte]
      by_cases h1 : r = c
      · simp [h1, dE]
      · by_cases h2 : r = c + 1
        · simp [h1, h2, lE]
        · by_cases h3 : c = r + 1
          · subst h3; simp [h1, h2, uE, show (r + 1 + 1 = b) ↔ (r + 2 = b) by omega]
          · simp [h1, h2, h3]
    have hl : ∀ q, q + 1 < b → lE q ≠ 0 := fun _ _ => by decide
    have hann := tridiag_cayley_hamilton b hb (ringTE b) dE lE uE htri hl
    have hall := blind_extend_all b b (ringTE b) (tridiagPoly dE lE uE b)
      (tridiagPoly_deg dE lE uE b) hann (ringSensor b) w hblind
    -- Hence u_E · T_E^j w = 0 for ALL j!
    have hu_all : ∀ j,
        (1 / 2 : Rat) * iterMat b (ringTE b) j w (b - 2) +
        (-((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1))) * iterMat b (ringTE b) j w (b - 1) = 0 := by
      intro j
      have h1 := hall j
      have h2 := hall (j + 1)
      have hs := sensor_TE_plus2 b hb2 (iterMat b (ringTE b) j w)
      have hshift : dot b (ringSensor b) (matVec b (shiftMat (ringTE b) 2) (iterMat b (ringTE b) j w)) =
          dot b (ringSensor b) (iterMat b (ringTE b) (j + 1) w) +
          2 * dot b (ringSensor b) (iterMat b (ringTE b) j w) := by
        unfold dot
        have hm : ∀ r, r < b →
            matVec b (shiftMat (ringTE b) 2) (iterMat b (ringTE b) j w) r =
            iterMat b (ringTE b) (j + 1) w r + 2 * iterMat b (ringTE b) j w r := by
          intro r hr
          simp only [iterMat, matVec, shiftMat]
          have hcongr : sumTo b (fun c => (ringTE b r c + if r = c then (2 : Rat) else 0) * iterMat b (ringTE b) j w c) =
              sumTo b (fun c => ringTE b r c * iterMat b (ringTE b) j w c +
                                if c = r then 2 * iterMat b (ringTE b) j w r else 0) := by
            apply sumTo_congr'; intro c _
            by_cases hrc : r = c
            · subst hrc; simp; grind
            · simp [hrc, show c ≠ r by omega]
          have hs_r := sumTo_single' b r (fun c => if c = r then 2 * iterMat b (ringTE b) j w r else 0)
            hr (fun c _ hne => by simp [hne])
          rw [hcongr, sumTo_add', hs_r]
          simp only [↓reduceIte]
        rw [sumTo_congr' b _ (fun r => ringSensor b r * iterMat b (ringTE b) (j + 1) w r +
                                       2 * (ringSensor b r * iterMat b (ringTE b) j w r))
              (fun r hr => by rw [hm r hr]; grind),
            sumTo_add', sumTo_mul_left']
      rw [hshift, h1, h2] at hs
      grind
    -- If w (b - 1) = 0, immediately w = 0 by tridiag_twosite_zero!
    by_cases hlast : w (b - 1) = 0
    · exact tridiag_twosite_zero b hb2 (ringTE b) dE lE uE htri hl
        (1 / 2) (-((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1))) (by grind)
        w hlast (fun j _ => hu_all j)
    · -- Otherwise w is a rational eigenvector T_E w = λ w!
      exfalso
      let lam : Rat := matVec b (ringTE b) w (b - 1) / w (b - 1)
      let v : Nat → Rat := fun q => matVec b (ringTE b) w q - lam * w q
      have hv_last : v (b - 1) = 0 := by
        simp only [v, lam]
        rw [Rat.div_mul_cancel hlast]; grind
      have hv_blind : ∀ j, j < b - 1 →
          (1 / 2 : Rat) * iterMat b (ringTE b) j v (b - 2) +
          (-((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1))) * iterMat b (ringTE b) j v (b - 1) = 0 := by
        intro j _
        have hv_iter : ∀ q, q < b →
            iterMat b (ringTE b) j v q =
            iterMat b (ringTE b) (j + 1) w q - lam * iterMat b (ringTE b) j w q := by
          intro q hq
          have hiter_shift : ∀ m r, r < b →
              iterMat b (ringTE b) m (matVec b (ringTE b) w) r =
              iterMat b (ringTE b) (m + 1) w r := by
            intro m; induction m with
            | zero => intro r _; rfl
            | succ m ihm =>
              intro r _
              simp only [iterMat]
              exact matVec_congr b (ringTE b) _ _ ihm r
          simp only [v]
          rw [iterMat_sub, iterMat_scale, hiter_shift j q hq]
        rw [hv_iter (b - 2) (by omega), hv_iter (b - 1) (by omega)]
        have h1 := hu_all (j + 1)
        have h2 := hu_all j
        grind
      have hv_zero := tridiag_twosite_zero b hb2 (ringTE b) dE lE uE htri hl
        (1 / 2) (-((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1))) (by grind)
        v hv_last hv_blind
      have heig : ∀ r, r < b → matVec b (ringTE b) w r = lam * w r := by
        intro r hr; have := hv_zero r hr; simp only [v] at this; grind
      -- Compute lam from row b - 1 and hu_all 0!
      have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
        have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
        have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
          have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
          push_cast at this; grind
        push_cast at hq; rw [hc] at hq; grind
      have h2b1_pos : (0 : Rat) < 2 * (b : Rat) - 1 := by
        have hnat : 0 < 2 * (b - 1) + 1 := by omega
        have hq : (0 : Rat) < ((2 * (b - 1) + 1 : Nat) : Rat) := by exact_mod_cast hnat
        have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
          have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
          push_cast at this; grind
        push_cast at hq; rw [hc] at hq; grind
      have hu0 := hu_all 0
      simp only [iterMat] at hu0
      have hw_pen : w (b - 2) = 2 * ((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1)) * w (b - 1) := by grind
      have hrow_last : matVec b (ringTE b) w (b - 1) =
          w (b - 2) - ((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) * w (b - 1) := by
        unfold matVec
        have hcongr : sumTo b (fun c => ringTE b (b - 1) c * w c) =
            sumTo b (fun c =>
              (if c = b - 2 then w (b - 2) else 0) +
              (if c = b - 1 then -((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) * w (b - 1) else 0)) := by
          apply sumTo_congr'; intro c hc
          rw [htri (b - 1) c (by omega) hc]
          by_cases e1 : c = b - 2
          · subst e1; simp [show b - 1 ≠ b - 2 by omega, show b - 1 = b - 2 + 1 by omega, lE]
          · by_cases e2 : c = b - 1
            · subst e2; simp [e1, dE, show b - 1 ≠ 0 by omega, show b - 1 + 1 = b by omega]
            · simp [e1, e2, show b - 1 ≠ c by omega, show ¬ (b - 1 = c + 1) by omega,
                    show ¬ (c = b - 1 + 1) by omega]
        rw [hcongr, sumTo_add',
            sumTo_single' b (b - 2) _ (by omega) (fun c _ hne => by simp [hne]),
            sumTo_single' b (b - 1) _ (by omega) (fun c _ hne => by simp [hne])]
        simp; grind
      have hlam_gt : -2 < lam := by
        have h1 := heig (b - 1) (by omega)
        rw [hrow_last, hw_pen] at h1
        have hlam_val : lam = -((4 * (b : Rat) - 4) / (2 * (b : Rat) - 1)) := by
          have hmul : (lam + (4 * (b : Rat) - 4) / (2 * (b : Rat) - 1)) * w (b - 1) = 0 := by
            have hd := Rat.div_mul_cancel h2b1 (a := 2 * (b : Rat) + 1)
            have hd2 := Rat.div_mul_cancel h2b1 (a := 2 * (4 * (b : Rat) - 1))
            have hd3 := Rat.div_mul_cancel h2b1 (a := 4 * (b : Rat) - 4)
            have hcoeff : 2 * ((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1)) -
                (2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1) =
                -((4 * (b : Rat) - 4) / (2 * (b : Rat) - 1)) := by
              have hdiff : ((2 * ((2 * (b : Rat) + 1) / (2 * (b : Rat) - 1)) -
                  (2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) +
                  (4 * (b : Rat) - 4) / (2 * (b : Rat) - 1)) * (2 * (b : Rat) - 1) = 0 := by grind
              rcases Rat.mul_eq_zero.mp hdiff with hz | h0
              · grind
              · exact absurd h0 h2b1
            grind
          rcases Rat.mul_eq_zero.mp hmul with hz | h0
          · grind
          · exact absurd h0 hlast
        rw [hlam_val]
        -- - (4b - 4)/(2b - 1) + 2 = 2/(2b - 1) > 0
        have hpos : (0 : Rat) < 2 / (2 * (b : Rat) - 1) := rat_div_pos (by decide) h2b1_pos
        have heq : 2 - (4 * (b : Rat) - 4) / (2 * (b : Rat) - 1) = 2 / (2 * (b : Rat) - 1) := by
          have hdiff : ((2 - (4 * (b : Rat) - 4) / (2 * (b : Rat) - 1)) -
              2 / (2 * (b : Rat) - 1)) * (2 * (b : Rat) - 1) = 0 := by
            have := Rat.div_mul_cancel h2b1 (a := 4 * (b : Rat) - 4)
            have := Rat.div_mul_cancel h2b1 (a := 2)
            grind
          rcases Rat.mul_eq_zero.mp hdiff with hz | h0
          · grind
          · exact absurd h0 h2b1
        grind
      -- Now evaluate the reversible quadratic form Q = ∑ wt(q) w(q) ((T_E + 2I) w)(q)
      -- where wt(q) = 1 / V_E(q) = 1 for q < b - 1 and 2 for q = b - 1!
      let wt : Nat → Rat := fun q => if q + 1 = b then 2 else 1
      -- On the one hand, Q = (lam + 2) * ∑ wt(q) w(q)^2 > 0
      have hQ_pos : 0 < sumTo b (fun q => wt q * w q * (matVec b (ringTE b) w q + 2 * w q)) := by
        have hcongr : sumTo b (fun q => wt q * w q * (matVec b (ringTE b) w q + 2 * w q)) =
            (lam + 2) * sumTo b (fun q => wt q * (w q * w q)) := by
          rw [← sumTo_mul_left']
          apply sumTo_congr'; intro q hq
          rw [heig q hq]; grind
        rw [hcongr]
        have hnorm_pos : 0 < sumTo b (fun q => wt q * (w q * w q)) := by
          have hnonneg : ∀ q, q < b → 0 ≤ wt q * (w q * w q) := by
            intro q _
            have hwt : (0 : Rat) < wt q := by
              unfold wt; by_cases h : q + 1 = b <;> simp [h] <;> decide
            have hsq : 0 ≤ w q * w q := by
              by_cases h0 : w q = 0
              · rw [h0]; grind
              · by_cases hp : 0 < w q
                · exact Rat.le_of_lt (Rat.mul_pos hp hp)
                · exact Rat.le_of_lt (by
                    have hneg : 0 < -w q := by grind
                    have := Rat.mul_pos hneg hneg; grind)
            by_cases hsq0 : w q * w q = 0
            · rw [hsq0]; grind
            · exact Rat.le_of_lt (Rat.mul_pos hwt (by grind))
          have hlast_pos : 0 < wt (b - 1) * (w (b - 1) * w (b - 1)) := by
            have hwt : wt (b - 1) = 2 := by simp [wt, show b - 1 + 1 = b by omega]
            rw [hwt]
            have hsq : 0 < w (b - 1) * w (b - 1) := by
              by_cases hp : 0 < w (b - 1)
              · exact Rat.mul_pos hp hp
              · have hneg : 0 < -w (b - 1) := by grind
                have := Rat.mul_pos hneg hneg; grind
            exact Rat.mul_pos (by decide) hsq
          have hsplit := sumTo_split_last b (fun q => wt q * (w q * w q)) (by omega)
          rw [hsplit]
          have h1 := sumTo_nonneg (b - 1) (fun q => wt q * (w q * w q)) (fun q hq => hnonneg q (by omega))
          grind
        exact Rat.mul_pos (by grind) hnorm_pos
      -- On the other hand, Q = - ∑_{q < b - 2} (w q - w(q+1))^2 - (w(b-2) - 2 w(b-1))^2 - (4/(2b-1)) w(b-1)^2 ≤ 0!
      have hQ_neg : sumTo b (fun q => wt q * w q * (matVec b (ringTE b) w q + 2 * w q)) ≤ 0 := by
        have hmv : ∀ q, q < b →
            matVec b (ringTE b) w q =
            (if 0 < q then lE (q - 1) * w (q - 1) else 0) +
            dE q * w q +
            (if q + 1 < b then uE q * w (q + 1) else 0) := by
          intro q hq
          unfold matVec
          have hcongr : sumTo b (fun c => ringTE b q c * w c) =
              sumTo b (fun c =>
                (if 0 < q ∧ c = q - 1 then lE (q - 1) * w (q - 1) else 0) +
                (if c = q then dE q * w q else 0) +
                (if q + 1 < b ∧ c = q + 1 then uE q * w (q + 1) else 0)) := by
            apply sumTo_congr'; intro c hc
            rw [htri q c hq hc]
            by_cases e1 : c = q
            · subst e1; simp [show ¬ (0 < c ∧ c = c - 1) by omega, show ¬ (c + 1 < b ∧ c = c + 1) by omega]
            · by_cases e2 : q = c + 1
              · subst e2; simp [show c + 1 ≠ c by omega, show 0 < c + 1 by omega, show ¬ (c + 1 + 1 < b ∧ c = c + 1 + 1) by omega]
              · by_cases e3 : c = q + 1
                · subst e3; simp [show q ≠ q + 1 by omega, show ¬ (q = q + 1 + 1) by omega,
                                  show q + 1 < b by omega, show ¬ (0 < q ∧ q + 1 = q - 1) by omega]
                · simp [e1, e2, e3, show q ≠ c by omega, show ¬ (0 < q ∧ c = q - 1) by omega, show ¬ (q + 1 < b ∧ c = q + 1) by omega]
          rw [hcongr, sumTo_add', sumTo_add']
          have s1 : sumTo b (fun c => if 0 < q ∧ c = q - 1 then lE (q - 1) * w (q - 1) else 0) =
              if 0 < q then lE (q - 1) * w (q - 1) else 0 := by
            by_cases hq0 : 0 < q
            · simp only [hq0, true_and, ↓reduceIte]
              rw [sumTo_single' b (q - 1) _ (by omega) (fun c _ hne => by simp [hne])]; simp
            · simp only [hq0, false_and, ↓reduceIte]
              exact sumTo_zero' b _ (fun _ _ => rfl)
          have s2 : sumTo b (fun c => if c = q then dE q * w q else 0) = dE q * w q := by
            rw [sumTo_single' b q _ hq (fun c _ hne => by simp [hne])]; simp
          have s3 : sumTo b (fun c => if q + 1 < b ∧ c = q + 1 then uE q * w (q + 1) else 0) =
              if q + 1 < b then uE q * w (q + 1) else 0 := by
            by_cases hql : q + 1 < b
            · simp only [hql, true_and, ↓reduceIte]
              rw [sumTo_single' b (q + 1) _ hql (fun c _ hne => by simp [hne])]; simp
            · simp only [hql, false_and, ↓reduceIte]
              exact sumTo_zero' b _ (fun _ _ => rfl)
          rw [s1, s2, s3]
        -- Prefix telescope: for 0 ≤ m ≤ b - 2,
        -- sumTo m (fun q => wt q * w q * (T_E w q + 2 w q)) =
        --   - sumTo m (fun q => (w q - w(q+1))^2) + (if m = 0 then 0 else w m * (w m - w(m-1)))
        have hpref : ∀ m, m ≤ b - 2 →
            sumTo m (fun q => wt q * w q * (matVec b (ringTE b) w q + 2 * w q)) =
            - sumTo m (fun q => (w q - w (q + 1)) * (w q - w (q + 1))) +
            (if m = 0 then 0 else w m * (w m - w (m - 1))) := by
          intro m
          induction m with
          | zero => intro _; simp [sumTo]
          | succ m ihm =>
            intro hm
            simp only [sumTo]
            rw [ihm (by omega), hmv m (by omega)]
            simp only [wt, dE, lE, uE, show ¬ (m + 1 = b) by omega, show m + 1 < b by omega,
                       show ¬ (m + 2 = b) by omega, ↓reduceIte]
            cases m with
            | zero => simp; grind
            | succ k =>
              simp only [show k + 1 ≠ 0 by omega, show 0 < k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
              grind
        -- Split sumTo b into sumTo (b - 2) + term (b - 2) + term (b - 1)!
        have hsplit2 : sumTo b (fun q => wt q * w q * (matVec b (ringTE b) w q + 2 * w q)) =
            sumTo (b - 2) (fun q => wt q * w q * (matVec b (ringTE b) w q + 2 * w q)) +
            wt (b - 2) * w (b - 2) * (matVec b (ringTE b) w (b - 2) + 2 * w (b - 2)) +
            wt (b - 1) * w (b - 1) * (matVec b (ringTE b) w (b - 1) + 2 * w (b - 1)) := by
          rw [sumTo_split_last b _ (by omega), sumTo_split_last (b - 1) _ (by omega)]
          simp only [show b - 1 - 1 = b - 2 by omega]
        rw [hsplit2, hpref (b - 2) (Nat.le_refl _), hmv (b - 2) (by omega), hmv (b - 1) (by omega)]
        -- Simplify the last two terms!
        have hlast_coeff : 2 * (-((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) + 2) =
            -4 - 4 / (2 * (b : Rat) - 1) := by
          have hd1 := Rat.div_mul_cancel h2b1 (a := 2 * (4 * (b : Rat) - 1))
          have hd2 := Rat.div_mul_cancel h2b1 (a := 4)
          have hdiff : (2 * (-((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) + 2) -
                        (-4 - 4 / (2 * (b : Rat) - 1))) * (2 * (b : Rat) - 1) = 0 := by grind
          rcases Rat.mul_eq_zero.mp hdiff with hz | h0
          · grind
          · exact absurd h0 h2b1
        have htele :
            -sumTo (b - 2) (fun q => (w q - w (q + 1)) * (w q - w (q + 1))) +
              (if b - 2 = 0 then 0 else w (b - 2) * (w (b - 2) - w (b - 2 - 1))) +
              wt (b - 2) * w (b - 2) *
                ((if 0 < b - 2 then lE (b - 2 - 1) * w (b - 2 - 1) else 0) +
                  dE (b - 2) * w (b - 2) +
                  (if b - 2 + 1 < b then uE (b - 2) * w (b - 2 + 1) else 0) +
                  2 * w (b - 2)) +
              wt (b - 1) * w (b - 1) *
                ((if 0 < b - 1 then lE (b - 1 - 1) * w (b - 1 - 1) else 0) +
                  dE (b - 1) * w (b - 1) +
                  (if b - 1 + 1 < b then uE (b - 1) * w (b - 1 + 1) else 0) +
                  2 * w (b - 1)) =
            - sumTo (b - 2) (fun q => (w q - w (q + 1)) * (w q - w (q + 1))) -
              (w (b - 2) - 2 * w (b - 1)) * (w (b - 2) - 2 * w (b - 1)) -
              (4 / (2 * (b : Rat) - 1)) * (w (b - 1) * w (b - 1)) := by
          simp only [wt, dE, lE, uE,
                     show ¬ (b - 2 + 1 = b) by omega, show b - 2 + 1 < b by omega,
                     show b - 2 + 2 = b by omega, show b - 2 + 1 = b - 1 by omega,
                     show b - 1 + 1 = b by omega, show 0 < b - 1 by omega,
                     show b - 1 - 1 = b - 2 by omega, show ¬ (b - 1 = 0) by omega,
                     show ¬ (b - 1 = b) by omega, show b - 1 < b by omega,
                     show ¬ (b < b) by omega, ↓reduceIte]
          by_cases hb2' : b - 2 = 0
          · simp only [hb2', ↓reduceIte]
            rw [show 2 * w (b - 1) * (1 * w 0 + -((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) * w (b - 1) + 0 + 2 * w (b - 1)) =
                     2 * w (b - 1) * w 0 + (2 * (-((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) + 2)) * (w (b - 1) * w (b - 1)) by grind,
                hlast_coeff]
            grind
          · simp only [hb2', show 0 < b - 2 by omega, ↓reduceIte]
            rw [show 2 * w (b - 1) * (1 * w (b - 2) + -((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) * w (b - 1) + 0 + 2 * w (b - 1)) =
                     2 * w (b - 1) * w (b - 2) + (2 * (-((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) + 2)) * (w (b - 1) * w (b - 1)) by grind,
                hlast_coeff]
            grind
        rw [htele]
        have hsq : ∀ x : Rat, 0 ≤ x * x := by
          intro x
          by_cases h0 : x = 0
          · rw [h0]; grind
          · by_cases hp : 0 < x
            · exact Rat.le_of_lt (Rat.mul_pos hp hp)
            · have hn : 0 < -x := by grind
              have := Rat.mul_pos hn hn; grind
        have s1 : 0 ≤ sumTo (b - 2) (fun q => (w q - w (q + 1)) * (w q - w (q + 1))) :=
          sumTo_nonneg (b - 2) _ (fun q _ => hsq _)
        have s2 : 0 ≤ (w (b - 2) - 2 * w (b - 1)) * (w (b - 2) - 2 * w (b - 1)) := hsq _
        have s3 : 0 ≤ (4 / (2 * (b : Rat) - 1)) * (w (b - 1) * w (b - 1)) := by
          have hc : (0 : Rat) < 4 / (2 * (b : Rat) - 1) := rat_div_pos (by decide) h2b1_pos
          have hs := hsq (w (b - 1))
          by_cases hz : w (b - 1) * w (b - 1) = 0
          · rw [hz]; grind
          · exact Rat.le_of_lt (Rat.mul_pos hc (by grind))
        grind
      grind

/-- **Cyclicity of `ringSensor b` for `ringTI b` (all `b ≥ 1`):**
if `s · T_I^j w = 0` for all `j < b`, then `w = 0` on `0..b-1`. -/
theorem ring_TI_cyclic (b : Nat) (hb : 1 ≤ b) (w : Nat → Rat)
    (hblind : ∀ j, j < b → dot b (ringSensor b) (iterMat b (ringTI b) j w) = 0) :
    ∀ q, q < b → w q = 0 := by
  by_cases hb1 : b = 1
  · subst hb1
    intro q hq
    have hq0 : q = 0 := by omega
    subst hq0
    have h0 := hblind 0 (by omega)
    simp [dot, sumTo, ringSensor, iterMat] at h0
    exact h0
  · have hb2 : 2 ≤ b := by omega
    have hnot1 : ¬ (b ≤ 1) := by omega
    have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
      have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
      have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
        have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
        push_cast at this; grind
      push_cast at hq; rw [hc] at hq; grind
    have h2b3 : 2 * (b : Rat) - 3 ≠ 0 := by
      have hq : ((2 * (b - 2) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 2) + 1 ≠ 0)
      have hc : ((b - 2 : Nat) : Rat) = (b : Rat) - 2 := by
        have : ((b - 2 + 2 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 2 + 2 = b)
        push_cast at this; grind
      push_cast at hq; rw [hc] at hq; grind
    let dI : Nat → Rat := fun r =>
      if r + 1 = b then -((2 * (4 * (b : Rat) - 3)) / (2 * (b : Rat) - 1)) else -4
    let lI : Nat → Rat := fun c => (2 * ((c : Rat) + 1)) / (2 * (c : Rat) + 1)
    let uI : Nat → Rat := fun r =>
      if r + 2 = b then (4 * ((r : Rat) + 1)) / (2 * (r : Rat) + 3)
      else (2 * ((r : Rat) + 1)) / (2 * (r : Rat) + 3)
    have htri : ∀ r c, r < b → c < b →
        ringTI b r c = if r = c then dI r
                       else if r = c + 1 then lI c
                       else if c = r + 1 then uI r
                       else 0 := by
      intro r c _ _
      unfold ringTI
      simp only [hnot1, ↓reduceIte]
      by_cases h1 : r = c
      · simp [h1, dI]
      · by_cases h2 : r = c + 1
        · simp [h1, h2, lI]
        · by_cases h3 : c = r + 1
          · subst h3; simp [h1, h2, uI, show (r + 1 + 1 = b) ↔ (r + 2 = b) by omega]
          · simp [h1, h2, h3]
    have hl : ∀ q, q + 1 < b → lI q ≠ 0 := by
      intro q _
      have hnum : (0 : Rat) < 2 * ((q : Rat) + 1) := by
        have : (0 : Rat) < ((2 * (q + 1) : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * (q + 1))
        push_cast at this; exact this
      have hden : (0 : Rat) < 2 * (q : Rat) + 1 := by
        have : (0 : Rat) < ((2 * q + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * q + 1)
        push_cast at this; exact this
      have := rat_div_pos hnum hden
      grind
    have hann := tridiag_cayley_hamilton b hb (ringTI b) dI lI uI htri hl
    have hall := blind_extend_all b b (ringTI b) (tridiagPoly dI lI uI b)
      (tridiagPoly_deg dI lI uI b) hann (ringSensor b) w hblind
    have hu0_ne : ((b : Rat) - 1) / (2 * (b : Rat) - 3) ≠ 0 := by
      have hnum : (0 : Rat) < (b : Rat) - 1 := by
        have : (0 : Rat) < ((b - 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < b - 1)
        have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
          have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
          push_cast at this; grind
        rw [hc] at this; exact this
      have hden : (0 : Rat) < 2 * (b : Rat) - 3 := by
        have : (0 : Rat) < ((2 * (b - 2) + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * (b - 2) + 1)
        have hc : ((b - 2 : Nat) : Rat) = (b : Rat) - 2 := by
          have : ((b - 2 + 2 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 2 + 2 = b)
          push_cast at this; grind
        push_cast at this; rw [hc] at this; grind
      have := rat_div_pos hnum hden; grind
    have hu_all : ∀ j,
        (((b : Rat) - 1) / (2 * (b : Rat) - 3)) * iterMat b (ringTI b) j w (b - 2) +
        (-((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1))) * iterMat b (ringTI b) j w (b - 1) = 0 := by
      intro j
      have h1 := hall j
      have h2 := hall (j + 1)
      have hs := sensor_TI_plus2 b hb2 (iterMat b (ringTI b) j w)
      have hshift : dot b (ringSensor b) (matVec b (shiftMat (ringTI b) 2) (iterMat b (ringTI b) j w)) =
          dot b (ringSensor b) (iterMat b (ringTI b) (j + 1) w) +
          2 * dot b (ringSensor b) (iterMat b (ringTI b) j w) := by
        unfold dot
        have hm : ∀ r, r < b →
            matVec b (shiftMat (ringTI b) 2) (iterMat b (ringTI b) j w) r =
            iterMat b (ringTI b) (j + 1) w r + 2 * iterMat b (ringTI b) j w r := by
          intro r hr
          simp only [iterMat, matVec, shiftMat]
          have hcongr : sumTo b (fun c => (ringTI b r c + if r = c then (2 : Rat) else 0) * iterMat b (ringTI b) j w c) =
              sumTo b (fun c => ringTI b r c * iterMat b (ringTI b) j w c +
                                if c = r then 2 * iterMat b (ringTI b) j w r else 0) := by
            apply sumTo_congr'; intro c _
            by_cases hrc : r = c
            · subst hrc; simp; grind
            · simp [hrc, show c ≠ r by omega]
          have hs_r := sumTo_single' b r (fun c => if c = r then 2 * iterMat b (ringTI b) j w r else 0)
            hr (fun c _ hne => by simp [hne])
          rw [hcongr, sumTo_add', hs_r]
          simp only [↓reduceIte]
        rw [sumTo_congr' b _ (fun r => ringSensor b r * iterMat b (ringTI b) (j + 1) w r +
                                       2 * (ringSensor b r * iterMat b (ringTI b) j w r))
              (fun r hr => by rw [hm r hr]; grind),
            sumTo_add', sumTo_mul_left']
      rw [hshift, h1, h2] at hs
      grind
    by_cases hlast : w (b - 1) = 0
    · exact tridiag_twosite_zero b hb2 (ringTI b) dI lI uI htri hl
        (((b : Rat) - 1) / (2 * (b : Rat) - 3)) (-((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1))) hu0_ne
        w hlast (fun j _ => hu_all j)
    · exfalso
      let lam : Rat := matVec b (ringTI b) w (b - 1) / w (b - 1)
      let v : Nat → Rat := fun q => matVec b (ringTI b) w q - lam * w q
      have hv_last : v (b - 1) = 0 := by
        simp only [v, lam]; rw [Rat.div_mul_cancel hlast]; grind
      have hv_blind : ∀ j, j < b - 1 →
          (((b : Rat) - 1) / (2 * (b : Rat) - 3)) * iterMat b (ringTI b) j v (b - 2) +
          (-((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1))) * iterMat b (ringTI b) j v (b - 1) = 0 := by
        intro j _
        have hv_iter : ∀ q, q < b →
            iterMat b (ringTI b) j v q =
            iterMat b (ringTI b) (j + 1) w q - lam * iterMat b (ringTI b) j w q := by
          intro q hq
          have hiter_shift : ∀ m r, r < b →
              iterMat b (ringTI b) m (matVec b (ringTI b) w) r =
              iterMat b (ringTI b) (m + 1) w r := by
            intro m; induction m with
            | zero => intro r _; rfl
            | succ m ihm =>
              intro r _; simp only [iterMat]
              exact matVec_congr b (ringTI b) _ _ ihm r
          simp only [v]; rw [iterMat_sub, iterMat_scale, hiter_shift j q hq]
        rw [hv_iter (b - 2) (by omega), hv_iter (b - 1) (by omega)]
        have h1 := hu_all (j + 1); have h2 := hu_all j; grind
      have hv_zero := tridiag_twosite_zero b hb2 (ringTI b) dI lI uI htri hl
        (((b : Rat) - 1) / (2 * (b : Rat) - 3)) (-((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1))) hu0_ne
        v hv_last hv_blind
      have heig : ∀ r, r < b → matVec b (ringTI b) w r = lam * w r := by
        intro r hr; have := hv_zero r hr; simp only [v] at this; grind
      -- Compute lam = -2 from hu_all 0 and row b - 1!
      have hcast2 : ((b - 2 : Nat) : Rat) = (b : Rat) - 2 := by
        have : ((b - 2 + 2 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 2 + 2 = b)
        push_cast at this; grind
      have hbm1_ne : (b : Rat) - 1 ≠ 0 := by
        have : ((b - 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : b - 1 ≠ 0)
        have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
          have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
          push_cast at this; grind
        rw [hc] at this; exact this
      have hu0 := hu_all 0
      simp only [iterMat] at hu0
      have hw_pen : w (b - 2) = (2 * (2 * (b : Rat) - 3) / (2 * (b : Rat) - 1)) * w (b - 1) := by
        have hmul : (w (b - 2) - (2 * (2 * (b : Rat) - 3) / (2 * (b : Rat) - 1)) * w (b - 1)) *
            ((b : Rat) - 1) * (2 * (b : Rat) - 1) = 0 := by
          have ha := Rat.div_mul_cancel h2b3 (a := (b : Rat) - 1)
          have hb' := Rat.div_mul_cancel h2b1 (a := 2 * (b : Rat) - 2)
          have hc' := Rat.div_mul_cancel h2b1 (a := 2 * (2 * (b : Rat) - 3))
          have h1 : (((b : Rat) - 1) / (2 * (b : Rat) - 3) * w (b - 2) +
                     -((2 * (b : Rat) - 2) / (2 * (b : Rat) - 1)) * w (b - 1)) *
                    ((2 * (b : Rat) - 3) * (2 * (b : Rat) - 1)) = 0 := by rw [hu0]; grind
          grind
        rcases Rat.mul_eq_zero.mp hmul with h1 | h2
        · rcases Rat.mul_eq_zero.mp h1 with h3 | h4
          · grind
          · exact absurd h4 hbm1_ne
        · exact absurd h2 h2b1
      have hrow_last : matVec b (ringTI b) w (b - 1) =
          lI (b - 2) * w (b - 2) + dI (b - 1) * w (b - 1) := by
        unfold matVec
        have hcongr : sumTo b (fun c => ringTI b (b - 1) c * w c) =
            sumTo b (fun c =>
              (if c = b - 2 then lI (b - 2) * w (b - 2) else 0) +
              (if c = b - 1 then dI (b - 1) * w (b - 1) else 0)) := by
          apply sumTo_congr'; intro c hc
          rw [htri (b - 1) c (by omega) hc]
          by_cases e1 : c = b - 2
          · subst e1; simp [show b - 1 ≠ b - 2 by omega, show b - 1 = b - 2 + 1 by omega]
          · by_cases e2 : c = b - 1
            · subst e2; simp [e1]
            · simp [e1, e2, show b - 1 ≠ c by omega, show ¬ (b - 1 = c + 1) by omega,
                    show ¬ (c = b - 1 + 1) by omega]
        rw [hcongr, sumTo_add',
            sumTo_single' b (b - 2) _ (by omega) (fun c _ hne => by simp [hne]),
            sumTo_single' b (b - 1) _ (by omega) (fun c _ hne => by simp [hne])]
        simp
      have hlam_eq : lam = -2 := by
        have h1 := heig (b - 1) (by omega)
        rw [hrow_last, hw_pen] at h1
        simp only [lI, dI, hcast2, show b - 1 + 1 = b by omega, ↓reduceIte] at h1
        have hden_eq : 2 * ((b : Rat) - 2) + 1 = 2 * (b : Rat) - 3 := by grind
        rw [hden_eq] at h1
        have hmul : (lam + 2) * w (b - 1) * ((2 * (b : Rat) - 3) * (2 * (b : Rat) - 1)) = 0 := by
          have ha := Rat.div_mul_cancel h2b3 (a := 2 * ((b : Rat) - 2 + 1))
          have hb' := Rat.div_mul_cancel h2b1 (a := 2 * (2 * (b : Rat) - 3))
          have hc' := Rat.div_mul_cancel h2b1 (a := 2 * (4 * (b : Rat) - 3))
          grind
        rcases Rat.mul_eq_zero.mp hmul with h1' | h2'
        · rcases Rat.mul_eq_zero.mp h1' with h3 | h4
          · grind
          · exact absurd h4 hlast
        · exact absurd h2' (rat_mul_ne_zero h2b3 h2b1)
      -- Now (T_I + 2I) w = 0! By induction on q = 0..b-1, w q = (2q + 1) * w 0 for q < b - 1
      -- and w (b - 1) = ((2b - 1) / 2) * w 0!
      have hrow_I : ∀ q, q < b →
          (if 0 < q then lI (q - 1) * w (q - 1) else 0) +
          (dI q + 2) * w q +
          (if q + 1 < b then uI q * w (q + 1) else 0) = 0 := by
        intro q hq
        have h1 := heig q hq
        rw [hlam_eq] at h1
        have hmv : matVec b (ringTI b) w q =
            (if 0 < q then lI (q - 1) * w (q - 1) else 0) +
            dI q * w q +
            (if q + 1 < b then uI q * w (q + 1) else 0) := by
          unfold matVec
          have hcongr : sumTo b (fun c => ringTI b q c * w c) =
              sumTo b (fun c =>
                (if 0 < q ∧ c = q - 1 then lI (q - 1) * w (q - 1) else 0) +
                (if c = q then dI q * w q else 0) +
                (if q + 1 < b ∧ c = q + 1 then uI q * w (q + 1) else 0)) := by
            apply sumTo_congr'; intro c hc
            rw [htri q c hq hc]
            by_cases e1 : c = q
            · subst e1; simp [show ¬ (0 < c ∧ c = c - 1) by omega, show ¬ (c + 1 < b ∧ c = c + 1) by omega]
            · by_cases e2 : q = c + 1
              · subst e2; simp [show c + 1 ≠ c by omega, show 0 < c + 1 by omega, show ¬ (c + 1 + 1 < b ∧ c = c + 1 + 1) by omega]
              · by_cases e3 : c = q + 1
                · subst e3; simp [show q ≠ q + 1 by omega, show ¬ (q = q + 1 + 1) by omega,
                                  show q + 1 < b by omega, show ¬ (0 < q ∧ q + 1 = q - 1) by omega]
                · simp [e1, e2, e3, show q ≠ c by omega, show ¬ (0 < q ∧ c = q - 1) by omega, show ¬ (q + 1 < b ∧ c = q + 1) by omega]
          rw [hcongr, sumTo_add', sumTo_add']
          have s1 : sumTo b (fun c => if 0 < q ∧ c = q - 1 then lI (q - 1) * w (q - 1) else 0) =
              if 0 < q then lI (q - 1) * w (q - 1) else 0 := by
            by_cases hq0 : 0 < q
            · simp only [hq0, true_and, ↓reduceIte]
              rw [sumTo_single' b (q - 1) _ (by omega) (fun c _ hne => by simp [hne])]; simp
            · simp only [hq0, false_and, ↓reduceIte]
              exact sumTo_zero' b _ (fun _ _ => rfl)
          have s2 : sumTo b (fun c => if c = q then dI q * w q else 0) = dI q * w q := by
            rw [sumTo_single' b q _ hq (fun c _ hne => by simp [hne])]; simp
          have s3 : sumTo b (fun c => if q + 1 < b ∧ c = q + 1 then uI q * w (q + 1) else 0) =
              if q + 1 < b then uI q * w (q + 1) else 0 := by
            by_cases hql : q + 1 < b
            · simp only [hql, true_and, ↓reduceIte]
              rw [sumTo_single' b (q + 1) _ hql (fun c _ hne => by simp [hne])]; simp
            · simp only [hql, false_and, ↓reduceIte]
              exact sumTo_zero' b _ (fun _ _ => rfl)
          rw [s1, s2, s3]
        rw [hmv] at h1; grind
      have hstat : ∀ q, q < b →
          w q = (if q + 1 = b then (2 * (q : Rat) + 1) / 2 else 2 * (q : Rat) + 1) * w 0 := by
        intro q
        induction q using Nat.strongRecOn with
        | ind q ih =>
          intro hq
          match q with
          | 0 => simp [show ¬ (0 + 1 = b) by omega]
          | 1 =>
            have hr0 := hrow_I 0 (by omega)
            simp only [show ¬ (0 < 0) by omega, show 0 + 1 < b by omega, dI, uI,
                       show ¬ (0 + 1 = b) by omega, ↓reduceIte] at hr0
            by_cases hb2' : b = 2
            · subst hb2'; simp at hr0 ⊢; grind
            · simp only [show ¬ (0 + 2 = b) by omega, show ¬ (1 + 1 = b) by omega, ↓reduceIte] at hr0 ⊢
              grind
          | k + 2 =>
            have hr := hrow_I (k + 1) (by omega)
            have hk0 := ih k (by omega) (by omega)
            have hk1 := ih (k + 1) (by omega) (by omega)
            simp only [show ¬ (k + 1 = b) by omega, show ¬ (k + 1 + 1 = b) by omega, ↓reduceIte] at hk0 hk1
            simp only [show 0 < k + 1 by omega, show k + 1 + 1 < b by omega,
                       show k + 1 - 1 = k by omega, dI, lI, uI,
                       show ¬ (k + 1 + 1 = b) by omega, ↓reduceIte] at hr
            rw [hk0, hk1] at hr
            have h2k1 : 2 * (k : Rat) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
            have h2k3 : 2 * ((k : Rat) + 1) + 3 ≠ 0 := by
              have : ((2 * (k + 1) + 3 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (k + 1) + 3 ≠ 0)
              push_cast at this; exact this
            have hk2_ne : ((k : Rat) + 2) ≠ 0 := by
              have : ((k + 2 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
              push_cast at this; exact this
            have ha := Rat.div_mul_cancel h2k1 (a := 2 * ((k : Rat) + 1))
            push_cast at hr ⊢
            by_cases htop : k + 1 + 2 = b
            · simp only [htop, show k + 2 + 1 = b by omega, ↓reduceIte] at hr ⊢
              have hb' := Rat.div_mul_cancel h2k3 (a := 4 * ((k : Rat) + 1 + 1))
              have hmul : (w (k + 2) - (2 * ((k : Rat) + 2) + 1) / 2 * w 0) *
                  (4 * ((k : Rat) + 2)) = 0 := by
                have h1 : (((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 1)) * ((2 * (k : Rat) + 1) * w 0) +
                           (-4 + 2) * ((2 * ((k : Rat) + 1) + 1) * w 0) +
                           ((4 * ((k : Rat) + 1 + 1)) / (2 * ((k : Rat) + 1) + 3)) * w (k + 2)) *
                          (2 * ((k : Rat) + 1) + 3) = 0 := by rw [hr]; grind
                grind
              rcases Rat.mul_eq_zero.mp hmul with hz | h0
              · grind
              · exfalso; exact absurd h0 (rat_mul_ne_zero (by decide) hk2_ne)
            · simp only [htop, show ¬ (k + 2 + 1 = b) by omega, ↓reduceIte] at hr ⊢
              have hb' := Rat.div_mul_cancel h2k3 (a := 2 * ((k : Rat) + 1 + 1))
              have hmul : (w (k + 2) - (2 * ((k : Rat) + 2) + 1) * w 0) *
                  (2 * ((k : Rat) + 2)) = 0 := by
                have h1 : (((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 1)) * ((2 * (k : Rat) + 1) * w 0) +
                           (-4 + 2) * ((2 * ((k : Rat) + 1) + 1) * w 0) +
                           ((2 * ((k : Rat) + 1 + 1)) / (2 * ((k : Rat) + 1) + 3)) * w (k + 2)) *
                          (2 * ((k : Rat) + 1) + 3) = 0 := by rw [hr]; grind
                grind
              rcases Rat.mul_eq_zero.mp hmul with hz | h0
              · grind
              · exfalso; exact absurd h0 (rat_mul_ne_zero (by decide) hk2_ne)
      -- Now evaluate s · w = 0! Every term has positive coeff times w 0, forcing w 0 = 0, hence w (b-1) = 0!
      have hsw := hblind 0 (by omega)
      simp only [dot, iterMat] at hsw
      have hfactor : sumTo b (fun q => ringSensor b q * w q) =
          (sumTo b (fun q => (2 * (q : Rat) + 1) / 2)) * w 0 := by
        rw [← sumTo_mul_right']
        apply sumTo_congr'; intro q hq
        rw [hstat q hq]
        unfold ringSensor
        by_cases htop : q + 1 = b <;> simp [htop] <;> grind
      rw [hfactor] at hsw
      have hsum_pos : 0 < sumTo b (fun q => (2 * (q : Rat) + 1) / 2) := by
        have hsplit := sumTo_split_last b (fun q => (2 * (q : Rat) + 1) / 2) (by omega)
        rw [hsplit]
        have hnn : 0 ≤ sumTo (b - 1) (fun q => (2 * (q : Rat) + 1) / 2) :=
          sumTo_nonneg (b - 1) _ (fun q _ => by
            have hp : (0 : Rat) < 2 * (q : Rat) + 1 := by
              have : (0 : Rat) < ((2 * q + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * q + 1)
              push_cast at this; exact this
            exact Rat.le_of_lt (rat_div_pos hp (by decide)))
        have hp_last : (0 : Rat) < (2 * ((b - 1 : Nat) : Rat) + 1) / 2 := by
          have : (0 : Rat) < ((2 * (b - 1) + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * (b - 1) + 1)
          push_cast at this; exact rat_div_pos this (by decide)
        grind
      have hw0 : w 0 = 0 := by
        rcases Rat.mul_eq_zero.mp hsw with hs0 | hw0'
        · grind
        · exact hw0'
      have hwlast := hstat (b - 1) (by omega)
      rw [hw0] at hwlast
      exact hlast (by grind)

/-! ## 4. 2-Adic Spectral Coprimality of `T_E + 4I` and `T_I + 4I` (All `b ≥ 1`) -/

/-- Univariate polynomial over `ℤ`, stored in ascending coefficient order `[c_0, c_1, …]`. -/
abbrev ZPoly := List Int

def zCoeff : ZPoly → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, k + 1 => zCoeff p k

def zAdd : ZPoly → ZPoly → ZPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zAdd p q

def zNeg (p : ZPoly) : ZPoly := p.map (fun a => -a)
def zSub (p q : ZPoly) : ZPoly := zAdd p (zNeg q)
def zScale (c : Int) (p : ZPoly) : ZPoly := p.map (fun a => c * a)
def zMulX (p : ZPoly) : ZPoly := 0 :: p

def zMul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | a :: p, q => zAdd (zScale a q) (zMulX (zMul p q))

def zToQ (p : ZPoly) : QPoly := p.map (fun a : Int => (a : Rat))

private theorem int_dvd2_mul (x y : Int) (hx : ¬ ((2 : Int) ∣ x)) (h : (2 : Int) ∣ x * y) :
    (2 : Int) ∣ y := by
  have hx1 : x % 2 = 1 := by omega
  have hm : (x * y) % 2 = ((x % 2) * (y % 2)) % 2 := Int.mul_emod x y 2
  have h0 : (x * y) % 2 = 0 := by omega
  rw [hx1] at hm
  omega

private theorem int_odd_mul (x y : Int) (hx : ¬ ((2 : Int) ∣ x)) (hy : ¬ ((2 : Int) ∣ y)) :
    ¬ ((2 : Int) ∣ x * y) := by
  intro h; exact hy (int_dvd2_mul x y hx h)

def sumToZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumToZ n f + f n

private theorem sumToZ_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumToZ n f = sumToZ n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumToZ]; rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem sumToZ_zero (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → f k = 0) :
    sumToZ n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumToZ]; rw [ih (fun k hk => h k (by omega)), h m (by omega)]; grind

private theorem sumToZ_shift (m : Nat) (f : Nat → Int) :
    sumToZ (m + 1) f = f 0 + sumToZ m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [sumToZ]
  | succ m ih =>
    rw [show sumToZ (m + 1 + 1) f = sumToZ (m + 1) f + f (m + 1) from rfl, ih,
        show sumToZ (m + 1) (fun i => f (i + 1)) = sumToZ m (fun i => f (i + 1)) + f (m + 1) from rfl]
    grind

private theorem sumToZ_dvd (n : Nat) (d : Int) (f : Nat → Int) (h : ∀ k, k < n → d ∣ f k) :
    d ∣ sumToZ n f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ m ih =>
    simp only [sumToZ]
    exact Int.dvd_add (ih (fun k hk => h k (by omega))) (h m (by omega))

private theorem zCoeff_add (p q : ZPoly) (k : Nat) :
    zCoeff (zAdd p q) k = zCoeff p k + zCoeff q k := by
  induction p generalizing q k with
  | nil => cases k <;> simp [zAdd, zCoeff]
  | cons a p ih =>
    cases q with
    | nil => cases k <;> simp [zAdd, zCoeff]
    | cons b q =>
      cases k with
      | zero => simp [zAdd, zCoeff]
      | succ k => simp [zAdd, zCoeff, ih]

private theorem zCoeff_neg (p : ZPoly) (k : Nat) :
    zCoeff (zNeg p) k = -zCoeff p k := by
  induction p generalizing k with
  | nil => cases k <;> simp [zNeg, zCoeff]
  | cons a p ih =>
    cases k with
    | zero => simp [zNeg, zCoeff]
    | succ k => simpa [zNeg, zCoeff] using ih k

private theorem zCoeff_sub (p q : ZPoly) (k : Nat) :
    zCoeff (zSub p q) k = zCoeff p k - zCoeff q k := by
  unfold zSub; rw [zCoeff_add, zCoeff_neg]; grind

private theorem zCoeff_scale (c : Int) (p : ZPoly) (k : Nat) :
    zCoeff (zScale c p) k = c * zCoeff p k := by
  induction p generalizing k with
  | nil => cases k <;> simp [zScale, zCoeff]
  | cons a p ih =>
    cases k with
    | zero => simp [zScale, zCoeff]
    | succ k => simpa [zScale, zCoeff] using ih k

private theorem zCoeff_mulX (p : ZPoly) (k : Nat) :
    zCoeff (zMulX p) k = if k = 0 then 0 else zCoeff p (k - 1) := by
  cases k <;> simp [zMulX, zCoeff]

private theorem zCoeff_beyond (p : ZPoly) (k : Nat) (hk : p.length ≤ k) :
    zCoeff p k = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih k (by simp at hk; omega)

private theorem zCoeff_mul (p q : ZPoly) (k : Nat) :
    zCoeff (zMul p q) k = sumToZ (k + 1) (fun i => zCoeff p i * zCoeff q (k - i)) := by
  induction p generalizing k with
  | nil =>
    simp only [zMul, zCoeff]
    symm; exact sumToZ_zero (k + 1) _ (fun _ _ => by grind)
  | cons a p ih =>
    simp only [zMul, zCoeff_add, zCoeff_scale, zCoeff_mulX]
    cases k with
    | zero => simp [sumToZ, zCoeff]
    | succ k =>
      simp only [Nat.add_sub_cancel, show k + 1 ≠ 0 by omega, ↓reduceIte]
      rw [ih k, sumToZ_shift (k + 1) (fun i => zCoeff (a :: p) i * zCoeff q (k + 1 - i))]
      simp only [zCoeff, Nat.sub_zero]
      congr 1
      apply sumToZ_congr; intro i _
      simp only [zCoeff, show k + 1 - (i + 1) = k - i by omega]

private theorem qCoeff_zToQ (p : ZPoly) (k : Nat) :
    qCoeff (zToQ p) k = (zCoeff p k : Rat) := by
  induction p generalizing k with
  | nil => cases k <;> simp [zToQ, qCoeff, zCoeff]
  | cons a p ih =>
    cases k with
    | zero => simp [zToQ, qCoeff, zCoeff]
    | succ k => simpa [zToQ, qCoeff, zCoeff] using ih k

private theorem zToQ_mul_eq (p q : ZPoly) : qEq (zToQ (zMul p q)) (qMul (zToQ p) (zToQ q)) := by
  intro k
  rw [qCoeff_zToQ, zCoeff_mul, qCoeff_mul]
  have hcast : ∀ (m : Nat) (f : Nat → Int), ((sumToZ m f : Int) : Rat) = sumTo m (fun i => (f i : Rat)) := by
    intro m f
    induction m with
    | zero => simp [sumToZ, sumTo]
    | succ m ih => simp only [sumToZ, sumTo]; push_cast; rw [ih]
  rw [hcast]
  apply sumTo_congr'; intro i _
  rw [qCoeff_zToQ, qCoeff_zToQ]; push_cast; rfl

private theorem rat_den_mul (a : Rat) : ((a.den : Int) : Rat) * a = (a.num : Rat) := by
  cases a with
  | mk' num den den_nz reduced =>
    change ((den : Int) : Rat) * Rat.mk' num den den_nz reduced = (num : Rat)
    have h1 : Rat.mk' num den den_nz reduced = Rat.divInt num den := by
      simp [Rat.divInt, mkRat, Rat.normalize, reduced.gcd_eq_one, den_nz]
    rw [h1, Rat.divInt_eq_div]
    have hden : ((den : Int) : Rat) ≠ 0 := by exact_mod_cast den_nz
    rw [Rat.mul_comm, Rat.div_mul_cancel hden]

private theorem int_rat_inj (a b : Int) (h : (a : Rat) = (b : Rat)) : a = b := by
  have := congrArg Rat.num h
  simpa using this

private def allEven (p : ZPoly) : Prop := ∀ k, (2 : Int) ∣ zCoeff p k

private theorem exists_min_odd (p : ZPoly) (hne : ¬ allEven p) :
    ∃ i, ¬ ((2 : Int) ∣ zCoeff p i) ∧ ∀ t, t < i → (2 : Int) ∣ zCoeff p t := by
  have hex : ∃ k, ¬ ((2 : Int) ∣ zCoeff p k) := by
    apply Classical.byContradiction; intro h
    apply hne; intro k
    apply Classical.byContradiction; intro hk
    exact h ⟨k, hk⟩
  obtain ⟨k0, hk0⟩ := hex
  have hmin : ∀ n, (∃ k, k ≤ n ∧ ¬ ((2 : Int) ∣ zCoeff p k)) →
      ∃ i, ¬ ((2 : Int) ∣ zCoeff p i) ∧ ∀ t, t < i → (2 : Int) ∣ zCoeff p t := by
    intro n
    induction n with
    | zero =>
      intro ⟨k, hk, hodd⟩
      have hk0' : k = 0 := by omega
      subst hk0'
      exact ⟨0, hodd, fun _ ht => by omega⟩
    | succ n ih =>
      intro ⟨k, hk, hodd⟩
      by_cases hprev : ∃ k', k' ≤ n ∧ ¬ ((2 : Int) ∣ zCoeff p k')
      · exact ih hprev
      · have hkeq : k = n + 1 := by
          by_cases hle : k ≤ n
          · exact absurd ⟨k, hle, hodd⟩ hprev
          · omega
        subst hkeq
        refine ⟨n + 1, hodd, fun t ht => ?_⟩
        apply Classical.byContradiction; intro htodd
        exact hprev ⟨t, by omega, htodd⟩
  exact hmin k0 ⟨k0, Nat.le_refl _, hk0⟩

/-- **Gauss's Lemma at `p = 2`:** product of two non-even integer polynomials is non-even, with
least odd coefficient at the sum of the two least odd indices. -/
private theorem gauss_mod2_index (p q : ZPoly) (i j : Nat)
    (hi : ¬ ((2 : Int) ∣ zCoeff p i)) (hi_min : ∀ t, t < i → (2 : Int) ∣ zCoeff p t)
    (hj : ¬ ((2 : Int) ∣ zCoeff q j)) (hj_min : ∀ t, t < j → (2 : Int) ∣ zCoeff q t) :
    ¬ ((2 : Int) ∣ zCoeff (zMul p q) (i + j)) := by
  rw [zCoeff_mul]
  -- Split out term t = i from sumToZ (i + j + 1)
  have hsplit : sumToZ (i + j + 1) (fun t => zCoeff p t * zCoeff q (i + j - t)) =
      zCoeff p i * zCoeff q j +
      sumToZ (i + j + 1) (fun t => if t = i then 0 else zCoeff p t * zCoeff q (i + j - t)) := by
    have hdiff : ∀ n (f : Nat → Int), i < n →
        sumToZ n f = f i + sumToZ n (fun t => if t = i then 0 else f t) := by
      intro n f hn
      induction n with
      | zero => omega
      | succ m ih =>
        simp only [sumToZ]
        by_cases him : i = m
        · subst him
          have hcongr : sumToZ i (fun t => if t = i then 0 else f t) = sumToZ i f := by
            apply sumToZ_congr; intro t ht; simp [show t ≠ i by omega]
          rw [hcongr]; simp; grind
        · rw [ih (by omega)]; simp [show m ≠ i by omega]; grind
    have := hdiff (i + j + 1) (fun t => zCoeff p t * zCoeff q (i + j - t)) (by omega)
    simpa [show i + j - i = j by omega] using this
  rw [hsplit]
  have hrest_even : (2 : Int) ∣ sumToZ (i + j + 1) (fun t => if t = i then 0 else zCoeff p t * zCoeff q (i + j - t)) := by
    apply sumToZ_dvd; intro t ht
    by_cases hti : t = i
    · simp [hti]
    · simp only [hti, ↓reduceIte]
      by_cases hlt : t < i
      · exact Int.dvd_mul_of_dvd_left (hi_min t hlt)
      · exact Int.dvd_mul_of_dvd_right (hj_min (i + j - t) (by omega))
  intro hsum
  have hprod : (2 : Int) ∣ zCoeff p i * zCoeff q j := by
    obtain ⟨a, ha⟩ := hsum
    obtain ⟨b, hb⟩ := hrest_even
    exact ⟨a - b, by grind⟩
  -- Both zCoeff p i and zCoeff q j are odd, so their product is odd!
  have hp_odd : zCoeff p i % 2 = 1 := by omega
  have hq_odd : zCoeff q j % 2 = 1 := by omega
  obtain ⟨c, hc⟩ := hprod
  have : (zCoeff p i * zCoeff q j) % 2 = 0 := by omega
  have hmod : (zCoeff p i * zCoeff q j) % 2 = ((zCoeff p i % 2) * (zCoeff q j % 2)) % 2 :=
    Int.mul_emod _ _ _
  rw [hp_odd, hq_odd] at hmod
  omega

private theorem gauss_mod2 (p q : ZPoly) (hp : ¬ allEven p) (hq : ¬ allEven q) :
    ¬ allEven (zMul p q) := by
  obtain ⟨i, hi, hi_min⟩ := exists_min_odd p hp
  obtain ⟨j, hj, hj_min⟩ := exists_min_odd q hq
  intro hall
  exact gauss_mod2_index p q i j hi hi_min hj hj_min (hall (i + j))

/-- Clear denominators and strip all factors of 2 from a nonzero `QPoly`. -/
private def prodDen : QPoly → Nat
  | [] => 1
  | a :: p => a.den * prodDen p

private theorem prodDen_pos (p : QPoly) : 0 < prodDen p := by
  induction p with
  | nil => simp [prodDen]
  | cons a p ih =>
    simp only [prodDen]
    have ha : 0 < a.den := Nat.pos_of_ne_zero a.den_nz
    exact Nat.mul_pos ha ih

private def clearRatList (D : Nat) : QPoly → ZPoly
  | [] => []
  | a :: p => (a.num * ((D / a.den : Nat) : Int)) :: clearRatList D p

private theorem clearRatList_spec (p : QPoly) (D : Nat) (hdvd : ∀ a, a ∈ p → a.den ∣ D) :
    (clearRatList D p).length = p.length ∧
    ∀ k, (zCoeff (clearRatList D p) k : Rat) = ((D : Int) : Rat) * qCoeff p k := by
  induction p with
  | nil =>
    refine ⟨rfl, fun k => by cases k <;> simp [clearRatList, zCoeff, qCoeff]⟩
  | cons a p ih =>
    have ha_dvd : a.den ∣ D := hdvd a (by simp)
    obtain ⟨hlen, hcoeff⟩ := ih (fun x hx => hdvd x (by simp [hx]))
    refine ⟨by simp [clearRatList, hlen], fun k => ?_⟩
    cases k with
    | zero =>
      simp only [clearRatList, zCoeff, qCoeff]
      have hD : (D / a.den) * a.den = D := Nat.div_mul_cancel ha_dvd
      have hDr : (((D / a.den : Nat) : Int) : Rat) * ((a.den : Int) : Rat) = ((D : Int) : Rat) := by
        exact_mod_cast hD
      have hm := rat_den_mul a
      have h1 : ((a.num * ((D / a.den : Nat) : Int) : Int) : Rat) =
          (((D / a.den : Nat) : Int) : Rat) * (a.num : Rat) := by push_cast; grind
      rw [h1, ← hm, ← Rat.mul_assoc, hDr]
    | succ k => exact hcoeff k

private theorem mem_dvd_prodDen (p : QPoly) (a : Rat) (ha : a ∈ p) : a.den ∣ prodDen p := by
  induction p with
  | nil => cases ha
  | cons b p ih =>
    simp only [prodDen]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.dvd_mul_right _ _
    · obtain ⟨k, hk⟩ := ih hmem
      exact ⟨b.den * k, by rw [hk]; grind⟩

private def maxNatAbs : ZPoly → Nat
  | [] => 0
  | a :: p => max a.natAbs (maxNatAbs p)

private theorem zCoeff_le_maxNatAbs (p : ZPoly) (k : Nat) :
    (zCoeff p k).natAbs ≤ maxNatAbs p := by
  induction p generalizing k with
  | nil => cases k <;> simp [zCoeff, maxNatAbs]
  | cons a p ih =>
    cases k with
    | zero => simp only [zCoeff, maxNatAbs]; exact Nat.le_max_left _ _
    | succ k =>
      simp only [zCoeff, maxNatAbs]
      exact Nat.le_trans (ih k) (Nat.le_max_right _ _)

private theorem strip_twos (P : ZPoly) (hnz : ∃ k, zCoeff P k ≠ 0) :
    ∃ (Q : ZPoly) (s : Nat), Q.length = P.length ∧ ¬ allEven Q ∧
      ∀ k, zCoeff P k = (2 : Int) ^ s * zCoeff Q k := by
  -- Strong induction on maxNatAbs P
  have hmain : ∀ M (P : ZPoly), maxNatAbs P ≤ M → (∃ k, zCoeff P k ≠ 0) →
      ∃ (Q : ZPoly) (s : Nat), Q.length = P.length ∧ ¬ allEven Q ∧
        ∀ k, zCoeff P k = (2 : Int) ^ s * zCoeff Q k := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      intro P hM hnzP
      by_cases hev : allEven P
      · let P' : ZPoly := P.map (fun a => a / 2)
        have hP'_coeff : ∀ k, zCoeff P k = 2 * zCoeff P' k := by
          intro k
          have hdiv := hev k
          clear hM hnzP ih hev
          induction P generalizing k with
          | nil => cases k <;> simp [P', zCoeff]
          | cons a p ihp =>
            cases k with
            | zero => simp only [P', List.map, zCoeff] at hdiv ⊢; omega
            | succ k => exact ihp k hdiv
        have hP'_len : P'.length = P.length := by simp [P']
        have hP'_nz : ∃ k, zCoeff P' k ≠ 0 := by
          obtain ⟨k, hk⟩ := hnzP
          exact ⟨k, by have := hP'_coeff k; omega⟩
        have hP'_lt : maxNatAbs P' < maxNatAbs P := by
          have hpos : 0 < maxNatAbs P := by
            obtain ⟨k, hk⟩ := hnzP
            have hle := zCoeff_le_maxNatAbs P k
            omega
          have hle_half : ∀ R : ZPoly, (∀ k, (2 : Int) ∣ zCoeff R k) →
              2 * maxNatAbs (R.map (fun a => a / 2)) ≤ maxNatAbs R := by
            intro R hRev
            induction R with
            | nil => simp [maxNatAbs]
            | cons a r ihr =>
              simp only [List.map, maxNatAbs]
              have ha_ev : (2 : Int) ∣ a := hRev 0
              have ha : 2 * (a / 2).natAbs ≤ a.natAbs := by
                obtain ⟨t, ht⟩ := ha_ev
                have hdiv : a / 2 = t := by omega
                rw [hdiv, ht]; omega
              have hr := ihr (fun k => hRev (k + 1))
              omega
          have hhalf := hle_half P hev
          change maxNatAbs (P.map (fun a => a / 2)) < maxNatAbs P
          omega
        obtain ⟨Q, s, hlen, hne, hspec⟩ := ih (maxNatAbs P') (by omega) P' (Nat.le_refl _) hP'_nz
        refine ⟨Q, s + 1, by omega, hne, fun k => ?_⟩
        rw [hP'_coeff k, hspec k, Int.pow_succ]; grind
      · exact ⟨P, 0, rfl, hev, fun k => by simp⟩
  exact hmain (maxNatAbs P) P (Nat.le_refl _) hnz

/-- Convert any trimmed nonzero `QPoly` into a primitive-at-2 `ZPoly` of the exact same length! -/
private theorem qpoly_to_prim2 (g : QPoly) (hne : qTrim g ≠ []) :
    ∃ (G : ZPoly) (cg : Rat), 0 < cg ∧ G.length = (qTrim g).length ∧ ¬ allEven G ∧
      ∀ k, (zCoeff G k : Rat) = cg * qCoeff g k := by
  let gt := qTrim g
  let D := prodDen gt
  have hD_pos : 0 < D := prodDen_pos gt
  let P := clearRatList D gt
  obtain ⟨hlenP, hspecP⟩ := clearRatList_spec gt D (fun a ha => mem_dvd_prodDen gt a ha)
  have hnzP : ∃ k, zCoeff P k ≠ 0 := by
    have hlast := qTrim_last_ne_zero g hne
    refine ⟨gt.length - 1, ?_⟩
    intro hz
    have h1 := hspecP (gt.length - 1)
    rw [hz] at h1
    have hD_ne : ((D : Int) : Rat) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    rcases Rat.mul_eq_zero.mp h1.symm with h0 | hq0
    · exact hD_ne h0
    · exact hlast hq0
  obtain ⟨G, s, hlenG, hneG, hspecG⟩ := strip_twos P hnzP
  have h2s_pos : (0 : Rat) < ((2 : Int) ^ s : Rat) := by
    have hnat : 0 < 2 ^ s := Nat.pow_pos (by omega)
    have hq : (0 : Rat) < ((2 ^ s : Nat) : Rat) := by exact_mod_cast hnat
    simpa using hq
  have h2s_ne : ((2 : Int) ^ s : Rat) ≠ 0 := by grind
  have hD_qpos : (0 : Rat) < ((D : Int) : Rat) := by exact_mod_cast hD_pos
  have hlenG_eq : G.length = (qTrim g).length := by rw [hlenG, hlenP]
  refine ⟨G, ((D : Int) : Rat) / ((2 : Int) ^ s : Rat), rat_div_pos hD_qpos h2s_pos, hlenG_eq, hneG, ?_⟩
  intro k
  have h1 := hspecP k
  have h2 := hspecG k
  have h2r : (zCoeff P k : Rat) = ((2 : Int) ^ s : Rat) * (zCoeff G k : Rat) := by
    exact_mod_cast h2
  rw [h2r] at h1
  have hqt : qCoeff gt k = qCoeff g k := qCoeff_trim g k
  rw [hqt] at h1
  have hmul : ((zCoeff G k : Rat) - (((D : Int) : Rat) / ((2 : Int) ^ s : Rat)) * qCoeff g k) *
      ((2 : Int) ^ s : Rat) = 0 := by
    have hc := Rat.div_mul_cancel h2s_ne (a := ((D : Int) : Rat))
    grind
  rcases Rat.mul_eq_zero.mp hmul with hz | h0
  · grind
  · exact absurd h0 h2s_ne

/-- **Factorization at `p = 2`:** if `F : ZPoly` is primitive-at-2 (`¬ allEven F`), `G` is a
primitive-at-2 scaling of `g`, and `zToQ F = g * h`, then there exist a primitive-at-2 `H` and
ODD integers `u, v` with `u • F = v • (G * H)` and `H.length = (qTrim h).length`. -/
private theorem gauss_factor_at_2 (F G : ZPoly) (g h : QPoly) (cg : Rat)
    (hF : ¬ allEven F) (hG : ¬ allEven G) (hcg : 0 < cg)
    (hG_eq : ∀ k, (zCoeff G k : Rat) = cg * qCoeff g k)
    (hfac : qEq (zToQ F) (qMul g h)) :
    ∃ (H : ZPoly) (u v : Int), H.length = (qTrim h).length ∧ ¬ allEven H ∧
      ¬ ((2 : Int) ∣ u) ∧ ¬ ((2 : Int) ∣ v) ∧
      ∀ k, u * zCoeff F k = v * zCoeff (zMul G H) k := by
  have hh_ne : qTrim h ≠ [] := by
    intro hnil
    apply hF; intro k
    have h1 := hfac k
    rw [qCoeff_zToQ, qCoeff_mul] at h1
    have hz : sumTo (k + 1) (fun i => qCoeff g i * qCoeff h (k - i)) = 0 := by
      apply sumTo_zero'; intro i _
      have := (qTrim_eq_nil_iff h).mp hnil (k - i)
      rw [this]; grind
    rw [hz] at h1
    have hzk : zCoeff F k = 0 := int_rat_inj _ _ h1
    rw [hzk]; exact Int.dvd_zero 2
  obtain ⟨H, ch, hch, hlenH, hneH, hH_eq⟩ := qpoly_to_prim2 h hh_ne
  let c : Rat := cg * ch
  have hc_pos : 0 < c := Rat.mul_pos hcg hch
  have hc_ne : c ≠ 0 := by grind
  -- Show (c.den : Int) * (G * H) = c.num * F!
  have hmul_eq : ∀ k, (c.num : Int) * zCoeff F k = (c.den : Int) * zCoeff (zMul G H) k := by
    intro k
    apply int_rat_inj
    push_cast
    have h1 : (zCoeff (zMul G H) k : Rat) = c * (zCoeff F k : Rat) := by
      rw [← qCoeff_zToQ, zToQ_mul_eq, qCoeff_mul]
      have hcongr : sumTo (k + 1) (fun i => qCoeff (zToQ G) i * qCoeff (zToQ H) (k - i)) =
          c * sumTo (k + 1) (fun i => qCoeff g i * qCoeff h (k - i)) := by
        rw [← sumTo_mul_left']
        apply sumTo_congr'; intro i _
        rw [qCoeff_zToQ, qCoeff_zToQ, hG_eq i, hH_eq (k - i)]; grind
      rw [hcongr, ← qCoeff_mul, ← hfac k, qCoeff_zToQ]
    rw [h1]
    have hdm : (c.den : Rat) * c = (c.num : Rat) := by
      have h := rat_den_mul c
      push_cast at h
      exact h
    have hstep : (c.den : Rat) * (c * (zCoeff F k : Rat)) =
        ((c.den : Rat) * c) * (zCoeff F k : Rat) := by grind
    rw [hstep, hdm]
  -- Both c.num and c.den are ODD by gauss_mod2 and Rat.reduced!
  have hGH : ¬ allEven (zMul G H) := gauss_mod2 G H hG hneH
  have hcop : c.num.natAbs.Coprime c.den := c.reduced
  have hu_odd : ¬ ((2 : Int) ∣ c.num) := by
    intro h2u
    have hv_odd : ¬ ((2 : Int) ∣ (c.den : Int)) := by
      intro h2v
      have h2ua : 2 ∣ c.num.natAbs := by
        obtain ⟨t, ht⟩ := h2u; exact ⟨t.natAbs, by omega⟩
      have h2va : 2 ∣ c.den := by
        obtain ⟨t, ht⟩ := h2v; exact ⟨t.natAbs, by omega⟩
      have hdvd_gcd : 2 ∣ Nat.gcd c.num.natAbs c.den := Nat.dvd_gcd h2ua h2va
      rw [hcop.gcd_eq_one] at hdvd_gcd; omega
    apply hGH; intro k
    have h1 := hmul_eq k
    have hev : (2 : Int) ∣ (c.den : Int) * zCoeff (zMul G H) k := by
      rw [← h1]; exact Int.dvd_mul_of_dvd_left h2u
    exact int_dvd2_mul (c.den : Int) (zCoeff (zMul G H) k) hv_odd hev
  have hv_odd : ¬ ((2 : Int) ∣ (c.den : Int)) := by
    intro h2v
    apply hF; intro k
    have h1 := hmul_eq k
    have hev : (2 : Int) ∣ c.num * zCoeff F k := by
      rw [h1]; exact Int.dvd_mul_of_dvd_left h2v
    exact int_dvd2_mul c.num (zCoeff F k) hu_odd hev
  exact ⟨H, c.num, (c.den : Int), hlenH, hneH, hu_odd, hv_odd, hmul_eq⟩

/-! ### Exact Integer Characteristic Polynomials `polyAE` and `polyMI` / `polyAI` -/

/-- Shifted exterior ring matrix `A_E = T_E + 4I`. -/
def matAE (b : Nat) : Nat → Nat → Rat := shiftMat (ringTE b) 4

/-- Shifted interior ring matrix `A_I = T_I + 4I`. -/
def matAI (b : Nat) : Nat → Nat → Rat := shiftMat (ringTI b) 4

/-- Tridiagonal parameters of `A_E = T_E + 4I` (`b ≥ 2`). -/
def dAE (b r : Nat) : Rat :=
  if r = 0 then 1
  else if r + 1 = b then -((2 : Rat) / (2 * (b : Rat) - 1))
  else 0

def lAE (_ : Nat) : Rat := 1
def uAE (b r : Nat) : Rat := if r + 2 = b then 2 else 1

/-- Tridiagonal parameters of `A_I = T_I + 4I` (`b ≥ 2`). -/
def dAI (b r : Nat) : Rat :=
  if r + 1 = b then (2 : Rat) / (2 * (b : Rat) - 1) else 0

def lAI (c : Nat) : Rat := (2 * ((c : Rat) + 1)) / (2 * (c : Rat) + 1)

def uAI (b r : Nat) : Rat :=
  if r + 2 = b then (4 * ((r : Rat) + 1)) / (2 * (r : Rat) + 3)
  else (2 * ((r : Rat) + 1)) / (2 * (r : Rat) + 3)

/-- Monic characteristic polynomial of `A_E` (degree `b`). -/
def charpolyAE (b : Nat) : QPoly :=
  if b ≤ 1 then [0, 1] else tridiagPoly (dAE b) lAE (uAE b) b

/-- Monic characteristic polynomial of `A_I` (degree `b`). -/
def charpolyAI (b : Nat) : QPoly :=
  if b ≤ 1 then [-2, 1] else tridiagPoly (dAI b) lAI (uAI b) b

/-- Leading principal polynomials `p_k(y)` of `A_E` (`p_0 = 1, p_1 = y - 1, p_{k+2} = y p_{k+1} - p_k`). -/
def zPolyEPrefix : Nat → ZPoly
  | 0 => [1]
  | 1 => [-1, 1]
  | k + 2 => zSub (zMulX (zPolyEPrefix (k + 1))) (zPolyEPrefix k)

/-- Exact integer polynomial `f_E(y) = (2b - 1) * charpoly(A_E)` for `b ≥ 2`:
`f_E(y) = ((2b - 1) y + 2) p_{b-1}(y) - 2(2b - 1) p_{b-2}(y)`. -/
def zPolyE (b : Nat) : ZPoly :=
  zSub
    (zAdd (zScale (2 * (b : Int) - 1) (zMulX (zPolyEPrefix (b - 1))))
          (zScale 2 (zPolyEPrefix (b - 1))))
    (zScale (2 * (2 * (b : Int) - 1)) (zPolyEPrefix (b - 2)))

/-- Exact integer polynomial prefix `Q_k(z) = (∏_{r<k} (2r+1)) * det(zI - M_I[:k,:k])`:
`Q_0 = 1, Q_1 = z, Q_{k+2} = (2k+3) z Q_{k+1} - (k+1)^2 Q_k`. -/
def zPolyMIPrefix : Nat → ZPoly
  | 0 => [1]
  | 1 => [0, 1]
  | k + 2 => zSub (zScale (2 * (k : Int) + 3) (zMulX (zPolyMIPrefix (k + 1))))
                  (zScale (((k : Int) + 1) * ((k : Int) + 1)) (zPolyMIPrefix k))

/-- Full integer polynomial `Q_b(z) = (∏_{r<b} (2r+1)) * det(zI - M_I)` (`b ≥ 2`):
`Q_b(z) = ((2b - 1) z - 1) Q_{b-1}(z) - 2 (b - 1)^2 Q_{b-2}(z)`. -/
def zPolyMI (b : Nat) : ZPoly :=
  zSub
    (zSub (zScale (2 * (b : Int) - 1) (zMulX (zPolyMIPrefix (b - 1))))
          (zPolyMIPrefix (b - 1)))
    (zScale (2 * ((b : Int) - 1) * ((b : Int) - 1)) (zPolyMIPrefix (b - 2)))

/-- Scale `Q_b(z)` to `f_I(y) = 2^b Q_b(y / 2)` by multiplying `[z^k]` by `2^(b - k)`. -/
def zScalePow2 (b : Nat) (p : ZPoly) : ZPoly :=
  (List.range (b + 1)).map (fun k => (2 : Int) ^ (b - k) * zCoeff p k)

def zPolyI (b : Nat) : ZPoly := zScalePow2 b (zPolyMI b)

/-- Double factorial `oddProd k = ∏_{r < k} (2r + 1)` (always odd and positive). -/
def oddProd : Nat → Int
  | 0 => 1
  | k + 1 => oddProd k * (2 * (k : Int) + 1)

private theorem oddProd_pos_odd (k : Nat) : 0 < oddProd k ∧ ¬ ((2 : Int) ∣ oddProd k) := by
  induction k with
  | zero => simp [oddProd]
  | succ k ih =>
    simp only [oddProd]
    refine ⟨Int.mul_pos ih.1 (by omega), int_odd_mul _ _ ih.2 (by omega)⟩

/-! ### Exact 2-adic Properties of `zPolyE b`, `zPolyMI b`, and `zPolyI b` (`b ≥ 2`) -/

private theorem zPolyEPrefix_const (k : Nat) :
    (k % 2 = 0 → zCoeff (zPolyEPrefix k) 0 = (if (k / 2) % 2 = 0 then 1 else -1)) ∧
    (k % 2 = 1 → zCoeff (zPolyEPrefix k) 0 = (if (k / 2) % 2 = 0 then -1 else 1)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [zPolyEPrefix, zCoeff]
    | 1 => simp [zPolyEPrefix, zCoeff]
    | k + 2 =>
      have h0 := ih k (by omega)
      have hstep : zCoeff (zPolyEPrefix (k + 2)) 0 = - zCoeff (zPolyEPrefix k) 0 := by
        simp [zPolyEPrefix, zCoeff_sub, zCoeff_mulX]
      rw [hstep]
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      constructor
      · intro hev
        have h1 := h0.1 (by omega)
        rw [h1, hdiv]
        by_cases hp : (k / 2) % 2 = 0
        · simp [hp, show (k / 2 + 1) % 2 ≠ 0 by omega]
        · simp [hp, show (k / 2 + 1) % 2 = 0 by omega]
      · intro hodd
        have h1 := h0.2 (by omega)
        rw [h1, hdiv]
        by_cases hp : (k / 2) % 2 = 0
        · simp [hp, show (k / 2 + 1) % 2 ≠ 0 by omega]
        · simp [hp, show (k / 2 + 1) % 2 = 0 by omega]

private theorem zPolyE_const_div8 (b : Nat) (hb : 2 ≤ b) :
    (8 : Int) ∣ zCoeff (zPolyE b) 0 ∧ zCoeff (zPolyE b) 0 ≠ 0 := by
  unfold zPolyE
  rw [zCoeff_sub, zCoeff_add, zCoeff_scale, zCoeff_mulX, zCoeff_scale, zCoeff_scale]
  simp only [↓reduceIte, Int.mul_zero, Int.zero_add]
  have h1 := zPolyEPrefix_const (b - 1)
  have h2 := zPolyEPrefix_const (b - 2)
  by_cases hpar : b % 2 = 0
  · have hm1 := h1.2 (by omega)
    have hm2 := h2.1 (by omega)
    rw [hm1, hm2]
    by_cases hp : ((b - 1) / 2) % 2 = 0
    · have hp2 : ((b - 2) / 2) % 2 = 0 := by omega
      simp only [hp, hp2, ↓reduceIte]
      have hval : 2 * (-1 : Int) - 2 * (2 * (b : Int) - 1) * 1 = -4 * (b : Int) := by grind
      rw [hval]
      refine ⟨⟨-((b : Int) / 2), by omega⟩, by omega⟩
    · have hp2 : ((b - 2) / 2) % 2 ≠ 0 := by omega
      simp only [hp, hp2, ↓reduceIte]
      have hval : 2 * (1 : Int) - 2 * (2 * (b : Int) - 1) * (-1) = 4 * (b : Int) := by grind
      rw [hval]
      refine ⟨⟨(b : Int) / 2, by omega⟩, by omega⟩
  · have hm1 := h1.1 (by omega)
    have hm2 := h2.2 (by omega)
    rw [hm1, hm2]
    by_cases hp : ((b - 1) / 2) % 2 = 0
    · have hp2 : ((b - 2) / 2) % 2 ≠ 0 := by omega
      simp only [hp, hp2, ↓reduceIte]
      have hval : 2 * (1 : Int) - 2 * (2 * (b : Int) - 1) * 1 = -4 * ((b : Int) - 1) := by grind
      rw [hval]
      refine ⟨⟨-(((b : Int) - 1) / 2), by omega⟩, by omega⟩
    · have hp2 : ((b - 2) / 2) % 2 = 0 := by omega
      simp only [hp, hp2, ↓reduceIte]
      have hval : 2 * (-1 : Int) - 2 * (2 * (b : Int) - 1) * (-1) = 4 * ((b : Int) - 1) := by grind
      rw [hval]
      refine ⟨⟨((b : Int) - 1) / 2, by omega⟩, by omega⟩

private theorem zPolyE_lin_odd (b : Nat) (hb : 2 ≤ b) :
    ¬ ((2 : Int) ∣ zCoeff (zPolyE b) 1) := by
  unfold zPolyE
  rw [zCoeff_sub, zCoeff_add, zCoeff_scale, zCoeff_mulX, zCoeff_scale, zCoeff_scale]
  simp only [show 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_self]
  have h1 := zPolyEPrefix_const (b - 1)
  have hp_odd : zCoeff (zPolyEPrefix (b - 1)) 0 = 1 ∨ zCoeff (zPolyEPrefix (b - 1)) 0 = -1 := by
    by_cases hpar : (b - 1) % 2 = 0
    · have h := h1.1 hpar
      by_cases hp : ((b - 1) / 2) % 2 = 0
      · left; simpa [hp] using h
      · right; simpa [hp] using h
    · have h := h1.2 (by omega)
      by_cases hp : ((b - 1) / 2) % 2 = 0
      · right; simpa [hp] using h
      · left; simpa [hp] using h
  have h2t : (2 : Int) ∣ 2 * (2 * (b : Int) - 1) * zCoeff (zPolyEPrefix (b - 2)) 1 :=
    ⟨(2 * (b : Int) - 1) * zCoeff (zPolyEPrefix (b - 2)) 1, by grind⟩
  rcases hp_odd with heq | heq <;> rw [heq] <;> omega

private theorem zPolyE_prim2 (b : Nat) (hb : 2 ≤ b) : ¬ allEven (zPolyE b) := by
  intro hall; exact zPolyE_lin_odd b hb (hall 1)

private theorem zPolyMIPrefix_const (k : Nat) :
    (k % 2 = 1 → zCoeff (zPolyMIPrefix k) 0 = 0) ∧
    (k % 2 = 0 → ¬ ((2 : Int) ∣ zCoeff (zPolyMIPrefix k) 0)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [zPolyMIPrefix, zCoeff]
    | 1 => simp [zPolyMIPrefix, zCoeff]
    | k + 2 =>
      have h0 := ih k (by omega)
      have hstep : zCoeff (zPolyMIPrefix (k + 2)) 0 =
          - (((k : Int) + 1) * ((k : Int) + 1)) * zCoeff (zPolyMIPrefix k) 0 := by
        simp [zPolyMIPrefix, zCoeff_sub, zCoeff_scale, zCoeff_mulX]; grind
      rw [hstep]
      constructor
      · intro hodd
        rw [h0.1 (by omega)]; grind
      · intro hev
        have hprev := h0.2 (by omega)
        have hsq : ¬ ((2 : Int) ∣ ((k : Int) + 1) * ((k : Int) + 1)) :=
          int_odd_mul _ _ (by omega) (by omega)
        have hneg : ¬ ((2 : Int) ∣ -(((k : Int) + 1) * ((k : Int) + 1))) := by
          intro h2; exact hsq (Int.dvd_neg.mp h2)
        exact int_odd_mul _ _ hneg hprev

private theorem zPolyMI_const_not_div4 (b : Nat) (hb : 2 ≤ b) :
    ¬ ((4 : Int) ∣ zCoeff (zPolyMI b) 0) := by
  unfold zPolyMI
  rw [zCoeff_sub, zCoeff_sub, zCoeff_scale, zCoeff_mulX, zCoeff_scale]
  simp only [↓reduceIte, Int.mul_zero, Int.zero_sub]
  have h1 := zPolyMIPrefix_const (b - 1)
  have h2 := zPolyMIPrefix_const (b - 2)
  by_cases hpar : b % 2 = 0
  · rw [h1.1 (by omega)]
    have hprev := h2.2 (by omega)
    have hsq : ¬ ((2 : Int) ∣ ((b : Int) - 1) * ((b : Int) - 1)) :=
      int_odd_mul _ _ (by omega) (by omega)
    have hprod : ¬ ((2 : Int) ∣ (((b : Int) - 1) * ((b : Int) - 1)) * zCoeff (zPolyMIPrefix (b - 2)) 0) :=
      int_odd_mul _ _ hsq hprev
    intro h4
    have hre : -(0 : Int) - 2 * ((b : Int) - 1) * ((b : Int) - 1) * zCoeff (zPolyMIPrefix (b - 2)) 0 =
        -2 * ((((b : Int) - 1) * ((b : Int) - 1)) * zCoeff (zPolyMIPrefix (b - 2)) 0) := by grind
    rw [hre] at h4
    omega
  · rw [h2.1 (by omega)]
    have hprev := h1.2 (by omega)
    omega

private theorem zPolyMIPrefix_deg (k : Nat) :
    (∀ j, k < j → zCoeff (zPolyMIPrefix k) j = 0) ∧
    zCoeff (zPolyMIPrefix k) k = oddProd k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => refine ⟨fun j hj => by cases j with | zero => omega | succ j => rfl, rfl⟩
    | 1 => refine ⟨fun j hj => by cases j with | zero => omega | succ j => cases j with | zero => omega | succ j => rfl, rfl⟩
    | k + 2 =>
      obtain ⟨h1z, h1l⟩ := ih (k + 1) (by omega)
      obtain ⟨h0z, _⟩ := ih k (by omega)
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [zPolyMIPrefix, zCoeff_sub, zCoeff_scale, zCoeff_mulX, show j ≠ 0 by omega, ↓reduceIte]
        rw [h1z (j - 1) (by omega), h0z j (by omega)]; grind
      · simp only [zPolyMIPrefix, zCoeff_sub, zCoeff_scale, zCoeff_mulX,
                   show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega, ↓reduceIte]
        rw [h1l, h0z (k + 2) (by omega)]
        simp only [oddProd]; push_cast; grind

private theorem oddProd_pred (k : Nat) (hk : 1 ≤ k) :
    oddProd k = oddProd (k - 1) * (2 * ((k - 1 : Nat) : Int) + 1) := by
  cases k with
  | zero => omega
  | succ m => rfl

private theorem zPolyMI_deg (b : Nat) (hb : 2 ≤ b) :
    (∀ j, b < j → zCoeff (zPolyMI b) j = 0) ∧
    zCoeff (zPolyMI b) b = oddProd b := by
  obtain ⟨h1z, h1l⟩ := zPolyMIPrefix_deg (b - 1)
  obtain ⟨h0z, _⟩ := zPolyMIPrefix_deg (b - 2)
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [zPolyMI, zCoeff_sub, zCoeff_scale, zCoeff_mulX, show j ≠ 0 by omega, ↓reduceIte]
    rw [h1z (j - 1) (by omega), h1z j (by omega), h0z j (by omega)]; grind
  · simp only [zPolyMI, zCoeff_sub, zCoeff_scale, zCoeff_mulX, show b ≠ 0 by omega, ↓reduceIte]
    rw [h1l, h1z b (by omega), h0z b (by omega)]
    have hprod := oddProd_pred b (by omega)
    have hcast : 2 * ((b - 1 : Nat) : Int) + 1 = 2 * (b : Int) - 1 := by omega
    rw [hprod, hcast]; grind

private theorem zCoeff_scalePow2 (b : Nat) (p : ZPoly) (k : Nat) :
    zCoeff (zScalePow2 b p) k = if k ≤ b then (2 : Int) ^ (b - k) * zCoeff p k else 0 := by
  unfold zScalePow2
  have hgen : ∀ (L : List Nat) (f : Nat → Int) (k : Nat),
      zCoeff (L.map f) k = match L[k]? with | some x => f x | none => 0 := by
    intro L f
    induction L with
    | nil => intro k; cases k <;> rfl
    | cons x xs ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k => exact ih k
  rw [hgen]
  by_cases hkb : k ≤ b
  · have hlt : k < (List.range (b + 1)).length := by simp; omega
    simp only [hkb, ↓reduceIte, List.getElem?_eq_getElem hlt, List.getElem_range]
  · have hge : (List.range (b + 1)).length ≤ k := by simp; omega
    simp only [hkb, ↓reduceIte, List.getElem?_eq_none hge]

private theorem zPolyI_mod2 (b : Nat) (hb : 2 ≤ b) :
    (∀ k, k < b → (2 : Int) ∣ zCoeff (zPolyI b) k) ∧
    ¬ ((2 : Int) ∣ zCoeff (zPolyI b) b) ∧
    (∀ k, b < k → zCoeff (zPolyI b) k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold zPolyI
    rw [zCoeff_scalePow2]
    simp only [show k ≤ b by omega, ↓reduceIte]
    have hpos : 0 < b - k := by omega
    have hpow : (2 : Int) ∣ (2 : Int) ^ (b - k) := by
      have heq : b - k = (b - k - 1) + 1 := by omega
      rw [heq, Int.pow_succ]; exact Int.dvd_mul_left _ _
    exact Int.dvd_mul_of_dvd_left hpow
  · unfold zPolyI
    rw [zCoeff_scalePow2]
    simp only [Nat.le_refl, Nat.sub_self, Int.pow_zero, Int.one_mul, ↓reduceIte]
    rw [(zPolyMI_deg b hb).2]
    exact (oddProd_pos_odd b).2
  · intro k hk
    unfold zPolyI
    rw [zCoeff_scalePow2]
    simp only [show ¬ (k ≤ b) by omega, ↓reduceIte]

/-! ### Linking `zPolyE b` and `zPolyI b` to `charpolyAE b` and `charpolyAI b` -/

private theorem zPolyE_eq_charpolyAE (b : Nat) (hb : 2 ≤ b) :
    qEq (zToQ (zPolyE b)) (qScale (2 * (b : Rat) - 1) (charpolyAE b)) := by
  -- First show zToQ (zPolyEPrefix k) = tridiagPoly (dAE b) lAE (uAE b) k for all k < b!
  have hpref : ∀ k, k < b → qEq (zToQ (zPolyEPrefix k)) (tridiagPoly (dAE b) lAE (uAE b) k) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk j
      match k with
      | 0 => cases j <;> simp [zPolyEPrefix, tridiagPoly, zToQ, qCoeff]
      | 1 =>
        simp only [zPolyEPrefix, tridiagPoly, dAE, ↓reduceIte]
        cases j with
        | zero => simp [zToQ, qCoeff]
        | succ j => cases j <;> simp [zToQ, qCoeff]
      | k + 2 =>
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih0 := ih k (by omega) (by omega)
        rw [qCoeff_zToQ]
        simp only [zPolyEPrefix, zCoeff_sub, zCoeff_mulX, tridiagPoly, qCoeff_sub, qCoeff_scale,
                   dAE, lAE, uAE, show k + 1 ≠ 0 by omega, show ¬ (k + 1 + 1 = b) by omega,
                   show ¬ (k + 2 = b) by omega, ↓reduceIte]
        have hmul : qCoeff (qMul [-0, 1] (tridiagPoly (dAE b) lAE (uAE b) (k + 1))) j =
            if j = 0 then 0 else qCoeff (tridiagPoly (dAE b) lAE (uAE b) (k + 1)) (j - 1) := by
          simp only [qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
          cases j with
          | zero => simp [qCoeff]
          | succ j =>
            simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel,
                       qCoeff_add, qCoeff_scale, qCoeff_mulX, qCoeff]
            cases j <;> simp [qCoeff]
        rw [hmul]
        push_cast
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte]; rw [← qCoeff_zToQ, ih0 0]; grind
        · simp only [hj0, ↓reduceIte]; rw [← qCoeff_zToQ, ← qCoeff_zToQ, ih1 (j - 1), ih0 j]; grind
  -- Now match the last step k = b!
  intro j
  have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
    have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
    have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
      have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
      push_cast at this; grind
    push_cast at hq; rw [hc] at hq; grind
  have hnot1 : ¬ (b ≤ 1) := by omega
  have hb_eq : b = (b - 2) + 2 := by omega
  rw [qCoeff_zToQ]
  unfold zPolyE charpolyAE
  simp only [hnot1, ↓reduceIte, qCoeff_scale]
  rw [hb_eq]
  simp only [tridiagPoly, qCoeff_sub, qCoeff_scale,
             show b - 2 + 1 = b - 1 by omega, show b - 2 + 2 = b by omega,
             dAE, lAE, uAE, show b - 1 ≠ 0 by omega, show b - 1 + 1 = b by omega, ↓reduceIte]
  rw [zCoeff_sub, zCoeff_add, zCoeff_scale, zCoeff_mulX, zCoeff_scale, zCoeff_scale]
  have hmul : qCoeff (qMul [- -((2 : Rat) / (2 * (b : Rat) - 1)), 1]
                (tridiagPoly (dAE b) lAE (uAE b) (b - 1))) j =
      ((2 : Rat) / (2 * (b : Rat) - 1)) * qCoeff (tridiagPoly (dAE b) lAE (uAE b) (b - 1)) j +
      (if j = 0 then 0 else qCoeff (tridiagPoly (dAE b) lAE (uAE b) (b - 1)) (j - 1)) := by
    simp only [qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
    cases j with
    | zero => simp [qCoeff]
    | succ j =>
      simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel,
                 qCoeff_add, qCoeff_scale, qCoeff_mulX, qCoeff]
      cases j <;> (simp [qCoeff]; try grind)
  rw [hmul]
  have h1 := hpref (b - 1) (by omega)
  have h0 := hpref (b - 2) (by omega)
  have hcancel := Rat.div_mul_cancel h2b1 (a := (2 : Rat))
  push_cast
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    rw [← qCoeff_zToQ, ← qCoeff_zToQ, h1 0, h0 0]
    grind
  · simp only [hj0, ↓reduceIte]
    rw [← qCoeff_zToQ, ← qCoeff_zToQ, ← qCoeff_zToQ, h1 (j - 1), h1 j, h0 j]
    grind

private theorem zPolyI_eq_charpolyAI (b : Nat) (hb : 2 ≤ b) :
    qEq (zToQ (zPolyI b)) (qScale (oddProd b : Rat) (charpolyAI b)) := by
  -- First show for all k < b and all j:
  -- (2^(k - j) * zCoeff (zPolyMIPrefix k) j : Rat) = oddProd k * qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) j (for j ≤ k)
  have hpref : ∀ k, k < b → ∀ j,
      (if j ≤ k then ((2 : Int) ^ (k - j) * zCoeff (zPolyMIPrefix k) j : Rat) else 0) =
      (oddProd k : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk j
      match k with
      | 0 =>
        cases j with
        | zero => simp [zPolyMIPrefix, tridiagPoly, oddProd, zCoeff, qCoeff]
        | succ j => simp [zPolyMIPrefix, tridiagPoly, qCoeff]
      | 1 =>
        simp only [tridiagPoly, dAI, show ¬ (0 + 1 = b) by omega, ↓reduceIte]
        cases j with
        | zero => simp [zPolyMIPrefix, zCoeff, qCoeff]
        | succ j =>
          cases j with
          | zero => simp [zPolyMIPrefix, oddProd, zCoeff, qCoeff]
          | succ j => simp [qCoeff]
      | k + 2 =>
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih0 := ih k (by omega) (by omega)
        have h2k1 : 2 * (k : Rat) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
        have h2k3 : 2 * (k : Rat) + 3 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
        have hprod1 : (oddProd (k + 2) : Rat) = (oddProd (k + 1) : Rat) * (2 * (k : Rat) + 3) := by
          simp only [oddProd]; push_cast; grind
        have hprod2 : (oddProd (k + 2) : Rat) = (oddProd k : Rat) * ((2 * (k : Rat) + 1) * (2 * (k : Rat) + 3)) := by
          simp only [oddProd]; push_cast; grind
        simp only [tridiagPoly, qCoeff_sub, qCoeff_scale, dAI, lAI, uAI,
                   show ¬ (k + 1 + 1 = b) by omega, show ¬ (k + 2 = b) by omega, ↓reduceIte]
        have hmul : qCoeff (qMul [-0, 1] (tridiagPoly (dAI b) lAI (uAI b) (k + 1))) j =
            if j = 0 then 0 else qCoeff (tridiagPoly (dAI b) lAI (uAI b) (k + 1)) (j - 1) := by
          simp only [qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
          cases j with
          | zero => simp [qCoeff]
          | succ j =>
            simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel,
                       qCoeff_add, qCoeff_scale, qCoeff_mulX, qCoeff]
            cases j <;> simp [qCoeff]
        rw [hmul]
        -- Simplify oddProd (k + 2) * (lAI k * uAI k) = oddProd k * (4 * (k + 1)^2)
        have hlu : (oddProd (k + 2) : Rat) *
            (((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 1)) * ((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 3))) =
            (oddProd k : Rat) * (4 * ((k : Rat) + 1) * ((k : Rat) + 1)) := by
          rw [hprod2]
          have hc1 := Rat.div_mul_cancel h2k1 (a := 2 * ((k : Rat) + 1))
          have hc2 := Rat.div_mul_cancel h2k3 (a := 2 * ((k : Rat) + 1))
          have hstep : ((oddProd k : Rat) * ((2 * (k : Rat) + 1) * (2 * (k : Rat) + 3))) *
              (((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 1)) * ((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 3))) =
              (oddProd k : Rat) * (((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 1) * (2 * (k : Rat) + 1)) *
                                   ((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 3) * (2 * (k : Rat) + 3))) := by grind
          rw [hstep, hc1, hc2]; grind
        by_cases hjle : j ≤ k + 2
        · simp only [hjle, ↓reduceIte]
          simp only [zPolyMIPrefix, zCoeff_sub, zCoeff_scale, zCoeff_mulX]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [↓reduceIte, Nat.sub_zero]
            have h0 := ih0 0
            simp only [Nat.zero_le, Nat.sub_zero, ↓reduceIte] at h0
            have hpow : ((2 : Int) ^ (k + 2) : Rat) = 4 * ((2 : Int) ^ k : Rat) := by
              have hnat : (2 : Int) ^ (k + 2) = 4 * (2 : Int) ^ k := by
                rw [Int.pow_succ, Int.pow_succ]; grind
              exact_mod_cast hnat
            push_cast
            have hsub_mul : (oddProd (k + 2) : Rat) *
                (0 - (2 * ((k : Rat) + 1) / (2 * (k : Rat) + 1) * (2 * ((k : Rat) + 1) / (2 * (k : Rat) + 3))) *
                  qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) 0) =
                -(((oddProd (k + 2) : Rat) * (2 * ((k : Rat) + 1) / (2 * (k : Rat) + 1) *
                  (2 * ((k : Rat) + 1) / (2 * (k : Rat) + 3)))) *
                  qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) 0) := by grind
            rw [hsub_mul, hlu,
                show (oddProd k : Rat) * (4 * ((k : Rat) + 1) * ((k : Rat) + 1)) *
                  qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) 0 =
                  (4 * ((k : Rat) + 1) * ((k : Rat) + 1)) *
                  ((oddProd k : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) 0) by grind,
                ← h0]
            push_cast at hpow ⊢
            rw [hpow]; grind
          · simp only [hj0, ↓reduceIte]
            have h1 := ih1 (j - 1)
            have h0 := ih0 j
            simp only [show j - 1 ≤ k + 1 by omega, show k + 1 - (j - 1) = k + 2 - j by omega, ↓reduceIte] at h1
            push_cast
            have hsub_mul : (oddProd (k + 2) : Rat) *
                (qCoeff (tridiagPoly (dAI b) lAI (uAI b) (k + 1)) (j - 1) -
                  (2 * ((k : Rat) + 1) / (2 * (k : Rat) + 1) * (2 * ((k : Rat) + 1) / (2 * (k : Rat) + 3))) *
                  qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) j) =
                (oddProd (k + 2) : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (k + 1)) (j - 1) -
                ((oddProd (k + 2) : Rat) * (2 * ((k : Rat) + 1) / (2 * (k : Rat) + 1) *
                  (2 * ((k : Rat) + 1) / (2 * (k : Rat) + 3)))) *
                  qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) j := by grind
            rw [hsub_mul,
                show (oddProd (k + 2) : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (k + 1)) (j - 1) =
                     (2 * (k : Rat) + 3) * ((oddProd (k + 1) : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (k + 1)) (j - 1)) by
                  rw [hprod1]; grind,
                ← h1, hlu,
                show (oddProd k : Rat) * (4 * ((k : Rat) + 1) * ((k : Rat) + 1)) *
                  qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) j =
                  (4 * ((k : Rat) + 1) * ((k : Rat) + 1)) *
                  ((oddProd k : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) k) j) by grind,
                ← h0]
            by_cases hjk : j ≤ k
            · simp only [hjk, ↓reduceIte]
              have hpow : ((2 : Int) ^ (k + 2 - j) : Rat) = 4 * ((2 : Int) ^ (k - j) : Rat) := by
                have hnat : (2 : Int) ^ (k + 2 - j) = 4 * (2 : Int) ^ (k - j) := by
                  have heq : k + 2 - j = (k - j) + 2 := by omega
                  rw [heq, Int.pow_succ, Int.pow_succ]; grind
                exact_mod_cast hnat
              push_cast at hpow ⊢
              rw [hpow]; grind
            · simp only [hjk, ↓reduceIte]
              have hkz := (zPolyMIPrefix_deg k).1 j (by omega)
              rw [hkz]; push_cast; grind
        · simp only [hjle, ↓reduceIte]
          have h1z := (tridiagPoly_deg (dAI b) lAI (uAI b) (k + 1)).1 (j - 1) (by omega)
          have h0z := (tridiagPoly_deg (dAI b) lAI (uAI b) k).1 j (by omega)
          simp only [show j ≠ 0 by omega, ↓reduceIte]
          rw [h1z, h0z]; grind
  -- Now match the last step k = b!
  intro j
  have hnot1 : ¬ (b ≤ 1) := by omega
  have hb_eq : b = (b - 2) + 2 := by omega
  have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
    have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
    have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
      have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
      push_cast at this; grind
    push_cast at hq; rw [hc] at hq; grind
  have h2b3 : 2 * (b : Rat) - 3 ≠ 0 := by
    have hq : ((2 * (b - 2) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 2) + 1 ≠ 0)
    have hc : ((b - 2 : Nat) : Rat) = (b : Rat) - 2 := by
      have : ((b - 2 + 2 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 2 + 2 = b)
      push_cast at this; grind
    push_cast at hq; rw [hc] at hq; grind
  have hprod1 : (oddProd b : Rat) = (oddProd (b - 1) : Rat) * (2 * (b : Rat) - 1) := by
    have hnat := oddProd_pred b (by omega)
    have hcast : 2 * ((b - 1 : Nat) : Int) + 1 = 2 * (b : Int) - 1 := by omega
    rw [hnat, hcast]; push_cast; rfl
  have hprod2 : (oddProd b : Rat) = (oddProd (b - 2) : Rat) * ((2 * (b : Rat) - 3) * (2 * (b : Rat) - 1)) := by
    have hnat1 := oddProd_pred b (by omega)
    have hnat2 := oddProd_pred (b - 1) (by omega)
    have hc1 : 2 * ((b - 1 : Nat) : Int) + 1 = 2 * (b : Int) - 1 := by omega
    have hc2 : 2 * ((b - 2 : Nat) : Int) + 1 = 2 * (b : Int) - 3 := by omega
    have hsub : b - 1 - 1 = b - 2 := by omega
    rw [hsub] at hnat2
    rw [hnat1, hnat2, hc1, hc2]; push_cast; grind
  rw [qCoeff_zToQ]
  unfold zPolyI charpolyAI
  rw [zCoeff_scalePow2]
  simp only [hnot1, ↓reduceIte, qCoeff_scale]
  by_cases hjb : j ≤ b
  · simp only [hjb, ↓reduceIte]
    rw [hb_eq]
    simp only [tridiagPoly, qCoeff_sub, qCoeff_scale,
               show b - 2 + 1 = b - 1 by omega, show b - 2 + 2 = b by omega,
               dAI, lAI, uAI, show b - 1 + 1 = b by omega, ↓reduceIte]
    have hmul : qCoeff (qMul [-((2 : Rat) / (2 * (b : Rat) - 1)), 1]
                  (tridiagPoly (dAI b) lAI (uAI b) (b - 1))) j =
        -((2 : Rat) / (2 * (b : Rat) - 1)) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) j +
        (if j = 0 then 0 else qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) (j - 1)) := by
      simp only [qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
      cases j with
      | zero => simp [qCoeff]
      | succ j =>
        simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel,
                   qCoeff_add, qCoeff_scale, qCoeff_mulX, qCoeff]
        cases j <;> (simp [qCoeff]; try grind)
    rw [hmul]
    have hcast2 : ((b - 2 : Nat) : Rat) = (b : Rat) - 2 := by
      have : ((b - 2 + 2 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 2 + 2 = b)
      push_cast at this; grind
    rw [hcast2, show 2 * ((b : Rat) - 2) + 1 = 2 * (b : Rat) - 3 by grind,
        show 2 * ((b : Rat) - 2) + 3 = 2 * (b : Rat) - 1 by grind,
        show ((b : Rat) - 2) + 1 = (b : Rat) - 1 by grind]
    have hlu : (oddProd b : Rat) *
        (((2 * ((b : Rat) - 1)) / (2 * (b : Rat) - 3)) * ((4 * ((b : Rat) - 1)) / (2 * (b : Rat) - 1))) =
        (oddProd (b - 2) : Rat) * (8 * ((b : Rat) - 1) * ((b : Rat) - 1)) := by
      rw [hprod2]
      have hc1 := Rat.div_mul_cancel h2b3 (a := 2 * ((b : Rat) - 1))
      have hc2 := Rat.div_mul_cancel h2b1 (a := 4 * ((b : Rat) - 1))
      have hstep : ((oddProd (b - 2) : Rat) * ((2 * (b : Rat) - 3) * (2 * (b : Rat) - 1))) *
          (((2 * ((b : Rat) - 1)) / (2 * (b : Rat) - 3)) * ((4 * ((b : Rat) - 1)) / (2 * (b : Rat) - 1))) =
          (oddProd (b - 2) : Rat) * (((2 * ((b : Rat) - 1)) / (2 * (b : Rat) - 3) * (2 * (b : Rat) - 3)) *
                                     ((4 * ((b : Rat) - 1)) / (2 * (b : Rat) - 1) * (2 * (b : Rat) - 1))) := by grind
      rw [hstep, hc1, hc2]; grind
    have hd_cancel : (oddProd b : Rat) * (-((2 : Rat) / (2 * (b : Rat) - 1))) =
        (-2 : Rat) * (oddProd (b - 1) : Rat) := by
      rw [hprod1]
      have hc := Rat.div_mul_cancel h2b1 (a := (2 : Rat))
      grind
    unfold zPolyMI
    rw [zCoeff_sub, zCoeff_sub, zCoeff_scale, zCoeff_mulX, zCoeff_scale]
    have h1j := hpref (b - 1) (by omega) j
    have h0j := hpref (b - 2) (by omega) j
    push_cast
    have hexpand : (oddProd b : Rat) *
        (-((2 : Rat) / (2 * (b : Rat) - 1)) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) j +
         (if j = 0 then 0 else qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) (j - 1)) -
         (2 * ((b : Rat) - 1) / (2 * (b : Rat) - 3) * (4 * ((b : Rat) - 1) / (2 * (b : Rat) - 1))) *
         qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 2)) j) =
        ((oddProd b : Rat) * -((2 : Rat) / (2 * (b : Rat) - 1))) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) j +
        (oddProd b : Rat) * (if j = 0 then 0 else qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) (j - 1)) -
        ((oddProd b : Rat) * (2 * ((b : Rat) - 1) / (2 * (b : Rat) - 3) *
          (4 * ((b : Rat) - 1) / (2 * (b : Rat) - 1)))) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 2)) j := by grind
    rw [hexpand, hd_cancel,
        show (-2 : Rat) * (oddProd (b - 1) : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) j =
             (-2 : Rat) * ((oddProd (b - 1) : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) j) by grind,
        ← h1j, hlu,
        show (oddProd (b - 2) : Rat) * (8 * ((b : Rat) - 1) * ((b : Rat) - 1)) *
              qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 2)) j =
             (8 * ((b : Rat) - 1) * ((b : Rat) - 1)) *
             ((oddProd (b - 2) : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 2)) j) by grind,
        ← h0j]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Nat.zero_le, Nat.sub_zero]
      have hpow1 : ((2 : Int) ^ b : Rat) = 2 * ((2 : Int) ^ (b - 1) : Rat) := by
        have hnat : (2 : Int) ^ b = 2 * (2 : Int) ^ (b - 1) := by
          have heq : b = (b - 1) + 1 := by omega
          rw [heq, Int.pow_succ]; grind
        exact_mod_cast hnat
      have hpow2 : ((2 : Int) ^ b : Rat) = 4 * ((2 : Int) ^ (b - 2) : Rat) := by
        have hnat : (2 : Int) ^ b = 4 * (2 : Int) ^ (b - 2) := by
          have heq : b = (b - 2) + 2 := by omega
          rw [heq, Int.pow_succ, Int.pow_succ]; grind
        exact_mod_cast hnat
      push_cast at hpow1 hpow2 ⊢
      grind
    · simp only [hj0, ↓reduceIte]
      have h1jm := hpref (b - 1) (by omega) (j - 1)
      simp only [show j - 1 ≤ b - 1 by omega, show b - 1 - (j - 1) = b - j by omega, ↓reduceIte] at h1jm
      rw [show (oddProd b : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) (j - 1) =
               (2 * (b : Rat) - 1) * ((oddProd (b - 1) : Rat) * qCoeff (tridiagPoly (dAI b) lAI (uAI b) (b - 1)) (j - 1)) by
            rw [hprod1]; grind,
          ← h1jm]
      by_cases hjb2 : j ≤ b - 2
      · simp only [show j ≤ b - 1 by omega, hjb2, ↓reduceIte]
        have hpow1 : ((2 : Int) ^ (b - j) : Rat) = 2 * ((2 : Int) ^ (b - 1 - j) : Rat) := by
          have hnat : (2 : Int) ^ (b - j) = 2 * (2 : Int) ^ (b - 1 - j) := by
            have heq : b - j = (b - 1 - j) + 1 := by omega
            rw [heq, Int.pow_succ]; grind
          exact_mod_cast hnat
        have hpow2 : ((2 : Int) ^ (b - j) : Rat) = 4 * ((2 : Int) ^ (b - 2 - j) : Rat) := by
          have hnat : (2 : Int) ^ (b - j) = 4 * (2 : Int) ^ (b - 2 - j) := by
            have heq : b - j = (b - 2 - j) + 2 := by omega
            rw [heq, Int.pow_succ, Int.pow_succ]; grind
          exact_mod_cast hnat
        push_cast at hpow1 hpow2 ⊢
        grind
      · by_cases hjb1 : j ≤ b - 1
        · simp only [hjb1, hjb2, ↓reduceIte]
          have h0z := (zPolyMIPrefix_deg (b - 2)).1 j (by omega)
          rw [h0z]
          have hpow1 : ((2 : Int) ^ (b - j) : Rat) = 2 * ((2 : Int) ^ (b - 1 - j) : Rat) := by
            have hnat : (2 : Int) ^ (b - j) = 2 * (2 : Int) ^ (b - 1 - j) := by
              have heq : b - j = (b - 1 - j) + 1 := by omega
              rw [heq, Int.pow_succ]; grind
            exact_mod_cast hnat
          push_cast at hpow1 ⊢
          grind
        · simp only [hjb1, hjb2, ↓reduceIte]
          have h1z := (zPolyMIPrefix_deg (b - 1)).1 j (by omega)
          have h0z := (zPolyMIPrefix_deg (b - 2)).1 j (by omega)
          rw [h1z, h0z]; push_cast; grind
  · simp only [hjb, ↓reduceIte]
    have hdeg := (tridiagPoly_deg (dAI b) lAI (uAI b) b).1 j (by omega)
    rw [hdeg]; grind

/-! ### Polynomial Evaluation and Euclidean Bézout over `ℚ[y]` -/

private theorem qEval_eq_sum (p : QPoly) (x : Rat) :
    qEval p x = sumTo p.length (fun k => qCoeff p k * x ^ k) := by
  induction p with
  | nil => simp [qEval, sumTo]
  | cons a p ih =>
    simp only [qEval, List.length]
    rw [sumTo_shift p.length]
    simp only [qCoeff, Rat.pow_zero, Rat.mul_one]
    congr 1
    rw [ih, ← sumTo_mul_left']
    apply sumTo_congr'; intro k _
    simp only [qCoeff, Rat.pow_succ]; grind

private theorem qEval_congr (p q : QPoly) (h : qEq p q) (x : Rat) :
    qEval p x = qEval q x := by
  rw [qEval_eq_sum, qEval_eq_sum]
  have hpad : ∀ (n : Nat) (f : QPoly), f.length ≤ n →
      sumTo f.length (fun k => qCoeff f k * x ^ k) = sumTo n (fun k => qCoeff f k * x ^ k) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      have h0 : f.length = 0 := by omega
      rw [h0]
    | succ k ihk =>
      intro f hf
      by_cases hfk : f.length ≤ k
      · rw [show sumTo (k + 1) (fun j => qCoeff f j * x ^ j) =
                 sumTo k (fun j => qCoeff f j * x ^ j) + qCoeff f k * x ^ k from rfl,
            ← ihk f hfk, qCoeff_beyond_len f k hfk]; grind
      · have hlen : f.length = k + 1 := by omega
        rw [hlen]
  rw [hpad (max p.length q.length) p (Nat.le_max_left _ _),
      hpad (max p.length q.length) q (Nat.le_max_right _ _)]
  apply sumTo_congr'; intro k _; rw [h k]

private theorem qEval_add (p q : QPoly) (x : Rat) :
    qEval (qAdd p q) x = qEval p x + qEval q x := by
  induction p generalizing q with
  | nil => simp [qAdd, qEval]
  | cons a p ih =>
    cases q with
    | nil => simp [qAdd, qEval]
    | cons b q => simp only [qAdd, qEval, ih]; grind

private theorem qEval_scale (c : Rat) (p : QPoly) (x : Rat) :
    qEval (qScale c p) x = c * qEval p x := by
  induction p with
  | nil => simp [qScale, qEval]
  | cons a p ih =>
    change (c * a) + x * qEval (qScale c p) x = c * (a + x * qEval p x)
    rw [ih]; grind

private theorem qEval_mul (p q : QPoly) (x : Rat) :
    qEval (qMul p q) x = qEval p x * qEval q x := by
  induction p with
  | nil => simp [qMul, qEval]
  | cons a p ih =>
    simp only [qMul, qEval_add, qEval_scale, qMulX, qEval, ih]; grind

/-- Shift by `x^d`: `qShift d p = x^d * p`. -/
def qShift : Nat → QPoly → QPoly
  | 0, p => p
  | d + 1, p => 0 :: qShift d p

private theorem qCoeff_shift (d : Nat) (p : QPoly) (k : Nat) :
    qCoeff (qShift d p) k = if d ≤ k then qCoeff p (k - d) else 0 := by
  induction d generalizing k with
  | zero => simp [qShift]
  | succ d ih =>
    cases k with
    | zero => simp [qShift, qCoeff]
    | succ k =>
      simp only [qShift, qCoeff]
      rw [ih k]
      by_cases hdk : d ≤ k <;> simp [hdk, show (d + 1 ≤ k + 1) ↔ (d ≤ k) by omega,
                                     show k + 1 - (d + 1) = k - d by omega]

private theorem qShift_eq_mul (d : Nat) (p : QPoly) :
    qEq (qShift d p) (qMul (qShift d [1]) p) := by
  intro k
  rw [qCoeff_shift, qCoeff_mul]
  by_cases hdk : d ≤ k
  · simp only [hdk, ↓reduceIte]
    rw [sumTo_single' (k + 1) d _ (by omega) (fun i _ hne => by
          rw [qCoeff_shift]; by_cases hdi : d ≤ i
          · simp only [hdi, ↓reduceIte]
            have hne0 : i - d ≠ 0 := by omega
            cases hsub : i - d with
            | zero => omega
            | succ t => simp [qCoeff]
          · simp [hdi])]
    rw [qCoeff_shift]; simp [qCoeff]
  · simp only [hdk, ↓reduceIte]
    symm; apply sumTo_zero'; intro i hi
    rw [qCoeff_shift]; simp [show ¬ (d ≤ i) by omega]

/-- Polynomial Euclidean Bézout identity over `ℚ[y]`: for any `p, q : QPoly` with `qTrim q ≠ []`,
there exist `g, u, v, kp, kq : QPoly` with `qTrim g ≠ []`, `p = g * kp`, `q = g * kq`, and
`u * p + v * q = g`. -/
private theorem qpoly_bezout (p q : QPoly) (hq : qTrim q ≠ []) :
    ∃ g u v kp kq : QPoly,
      qTrim g ≠ [] ∧
      qEq p (qMul g kp) ∧
      qEq q (qMul g kq) ∧
      qEq (qAdd (qMul u p) (qMul v q)) g := by
  -- Strong induction on (qTrim q).length
  have hmain : ∀ n (p q : QPoly), (qTrim q).length ≤ n → qTrim q ≠ [] →
      ∃ g u v kp kq : QPoly,
        qTrim g ≠ [] ∧
        qEq p (qMul g kp) ∧
        qEq q (qMul g kq) ∧
        qEq (qAdd (qMul u p) (qMul v q)) g := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p q hlen hqne
      -- One Euclidean division: write p = quot * q + rem with (qTrim rem).length < (qTrim q).length!
      have hdiv : ∀ m (p : QPoly), (qTrim p).length ≤ m →
          ∃ quot rem : QPoly,
            (qTrim rem).length < (qTrim q).length ∧
            qEq p (qAdd (qMul quot q) rem) := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro p hpm
          by_cases hlt : (qTrim p).length < (qTrim q).length
          · exact ⟨[], p, hlt, fun k => by simp [qAdd, qMul, qCoeff]⟩
          · have hp_ne : qTrim p ≠ [] := by
              intro hnil
              have hqpos : 0 < (qTrim q).length := by cases hqt : qTrim q with | nil => exact absurd hqt hqne | cons _ _ => simp
              apply hlt
              rw [hnil]; exact hqpos
            let dp := (qTrim p).length - 1
            let dq := (qTrim q).length - 1
            let lp := qCoeff (qTrim p) dp
            let lq := qCoeff (qTrim q) dq
            have hlq : lq ≠ 0 := qTrim_last_ne_zero q hqne
            let term : QPoly := qScale (lp / lq) (qShift (dp - dq) [1])
            let p' : QPoly := qSub p (qMul term q)
            have hp'_deg : ∀ k, dp ≤ k → qCoeff p' k = 0 := by
              intro k hk
              have hterm_mul : qCoeff (qMul term q) k =
                  (lp / lq) * (if dp - dq ≤ k then qCoeff q (k - (dp - dq)) else 0) := by
                have h1 : qEq (qMul term q) (qScale (lp / lq) (qShift (dp - dq) q)) := by
                  intro t
                  have hs1 : qEq term (qMul [lp / lq] (qShift (dp - dq) [1])) := by
                    intro s; simp only [term, qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
                    cases s <;> simp [qCoeff]
                  have hmul_c : qEq (qMul term q) (qMul [lp / lq] (qMul (qShift (dp - dq) [1]) q)) := by
                    intro s
                    have h1' : qCoeff (qMul term q) s = qCoeff (qMul (qMul [lp / lq] (qShift (dp - dq) [1])) q) s := by
                      rw [qCoeff_mul, qCoeff_mul]; apply sumTo_congr'; intro i _; rw [hs1 i]
                    rw [h1', qMul_assoc_eq]
                  rw [hmul_c t]
                  have h2' : qCoeff (qMul [lp / lq] (qMul (qShift (dp - dq) [1]) q)) t =
                      (lp / lq) * qCoeff (qMul (qShift (dp - dq) [1]) q) t := by
                    simp only [qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
                    cases t <;> simp [qCoeff]
                  rw [h2', ← qShift_eq_mul (dp - dq) q t, qCoeff_scale]
                rw [h1 k, qCoeff_scale, qCoeff_shift]
              simp only [p', qCoeff_sub, hterm_mul]
              have hge_d : dp - dq ≤ k := by omega
              simp only [hge_d, ↓reduceIte]
              by_cases hk_eq : k = dp
              · subst hk_eq
                have hsub : dp - (dp - dq) = dq := by omega
                rw [hsub, ← qCoeff_trim p dp, ← qCoeff_trim q dq]
                change lp - lp / lq * lq = 0
                rw [Rat.div_mul_cancel hlq]; grind
              · have hgt : dp < k := by omega
                have hp0 : qCoeff p k = 0 := by
                  rw [← qCoeff_trim p k]; exact qCoeff_beyond_len (qTrim p) k (by omega)
                have hq0 : qCoeff q (k - (dp - dq)) = 0 := by
                  rw [← qCoeff_trim q]; exact qCoeff_beyond_len (qTrim q) _ (by omega)
                rw [hp0, hq0]; grind
            have hp'_len : (qTrim p').length < (qTrim p).length := by
              by_cases hp'nil : qTrim p' = []
              · rw [hp'nil]
                cases htp : qTrim p with | nil => exact absurd htp hp_ne | cons _ _ => simp
              · have hlast := qTrim_last_ne_zero p' hp'nil
                by_cases hlt' : (qTrim p').length < (qTrim p).length
                · exact hlt'
                · exfalso
                  have hge : dp ≤ (qTrim p').length - 1 := by omega
                  have hz := hp'_deg ((qTrim p').length - 1) hge
                  rw [qCoeff_trim] at hlast
                  exact hlast hz
            obtain ⟨quot', rem, hrem_lt, hrem_eq⟩ := ihm (qTrim p').length (by omega) p' (Nat.le_refl _)
            refine ⟨qAdd term quot', rem, hrem_lt, fun k => ?_⟩
            have hp_eq : qCoeff p k = qCoeff (qMul term q) k + qCoeff p' k := by
              simp only [p', qCoeff_sub]; grind
            rw [hp_eq, hrem_eq k, qCoeff_add, qCoeff_add, qCoeff_mul, qCoeff_mul, qCoeff_mul]
            have hadd_m : sumTo (k + 1) (fun i => qCoeff (qAdd term quot') i * qCoeff q (k - i)) =
                sumTo (k + 1) (fun i => qCoeff term i * qCoeff q (k - i)) +
                sumTo (k + 1) (fun i => qCoeff quot' i * qCoeff q (k - i)) := by
              rw [← sumTo_add']
              apply sumTo_congr'; intro i _; rw [qCoeff_add]; grind
            rw [hadd_m]; grind
      obtain ⟨quot, rem, hrem_lt, hrem_eq⟩ := hdiv (qTrim p).length p (Nat.le_refl _)
      by_cases hrem_nil : qTrim rem = []
      · refine ⟨q, [], [1], quot, [1], hqne, ?_, ?_, ?_⟩
        · intro k
          rw [hrem_eq k, qCoeff_add, (qTrim_eq_nil_iff rem).mp hrem_nil k, qMul_comm_eq]; grind
        · intro k; rw [qMul_comm_eq]; simp [qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
          cases k <;> simp [qCoeff]
        · intro k; simp [qAdd, qMul, qCoeff_add, qCoeff_scale, qCoeff_mulX]
          cases k <;> simp [qCoeff]
      · obtain ⟨g, u', v', kq', kr', hg_ne, hq_fac, hr_fac, hbez⟩ :=
          ih (qTrim rem).length (by omega) q rem (Nat.le_refl _) hrem_nil
        -- p = quot * q + rem = g * (quot * kq' + kr')
        -- g = u' * q + v' * rem = u' * q + v' * (p - quot * q) = v' * p + (u' - v' * quot) * q
        refine ⟨g, v', qSub u' (qMul v' quot), qAdd (qMul quot kq') kr', kq', hg_ne, ?_, hq_fac, ?_⟩
        · intro k
          rw [hrem_eq k, qCoeff_add, hr_fac k]
          have h1 : qCoeff (qMul quot q) k = qCoeff (qMul g (qMul quot kq')) k := by
            have ha : qCoeff (qMul quot q) k = qCoeff (qMul quot (qMul g kq')) k := by
              rw [qCoeff_mul, qCoeff_mul]; apply sumTo_congr'; intro i _; rw [hq_fac (k - i)]
            rw [ha, ← qMul_assoc_eq,
                show qCoeff (qMul (qMul quot g) kq') k = qCoeff (qMul (qMul g quot) kq') k by
                  rw [qCoeff_mul, qCoeff_mul]; apply sumTo_congr'; intro i _; rw [qMul_comm_eq quot g i],
                qMul_assoc_eq]
          rw [h1, qCoeff_mul, qCoeff_mul, qCoeff_mul, ← sumTo_add']
          apply sumTo_congr'; intro i _; rw [qCoeff_add]; grind
        · intro k
          have hrem_sub : ∀ t, qCoeff rem t = qCoeff p t - qCoeff (qMul quot q) t := by
            intro t; have := hrem_eq t; rw [qCoeff_add] at this; grind
          rw [← hbez k, qCoeff_add, qCoeff_add]
          have h1 : qCoeff (qMul v' rem) k = qCoeff (qMul v' p) k - qCoeff (qMul (qMul v' quot) q) k := by
            rw [qCoeff_mul, qCoeff_mul, qMul_assoc_eq, qCoeff_mul, ← sumTo_sub']
            apply sumTo_congr'; intro i _; rw [hrem_sub (k - i)]; grind
          have h2 : qCoeff (qMul (qSub u' (qMul v' quot)) q) k =
              qCoeff (qMul u' q) k - qCoeff (qMul (qMul v' quot) q) k := by
            rw [qCoeff_mul, qCoeff_mul, qCoeff_mul, ← sumTo_sub']
            apply sumTo_congr'; intro i _; rw [qCoeff_sub]; grind
          rw [h1, h2]; grind
  exact hmain (qTrim q).length p q (Nat.le_refl _) hq

/-- **2-adic Spectral Coprimality of `charpoly(T_E + 4I)` and `charpoly(T_I + 4I)` (all `b ≥ 1`):**
there exist `U, V : QPoly` such that `U * charpolyAE b + V * charpolyAI b = 1` over `ℚ[y]`. -/
theorem ring_charpoly_coprime (b : Nat) (hb : 1 ≤ b) :
    ∃ U V : QPoly, qEq (qAdd (qMul U (charpolyAE b)) (qMul V (charpolyAI b))) [1] := by
  by_cases hb1 : b = 1
  · subst hb1
    refine ⟨[1 / 2], [-1 / 2], fun k => ?_⟩
    cases k with
    | zero => simp [charpolyAE, charpolyAI, qAdd, qMul, qScale, qMulX, qCoeff]; grind
    | succ k =>
      cases k with
      | zero => simp [charpolyAE, charpolyAI, qAdd, qMul, qScale, qMulX, qCoeff]; grind
      | succ k => simp [charpolyAE, charpolyAI, qAdd, qMul, qScale, qMulX, qCoeff]
  · have hb2 : 2 ≤ b := by omega
    have hnot1 : ¬ (b ≤ 1) := by omega
    have hAI_ne : qTrim (charpolyAI b) ≠ [] := by
      intro hnil
      have h1 := (qTrim_eq_nil_iff _).mp hnil b
      unfold charpolyAI at h1; simp only [hnot1, ↓reduceIte] at h1
      rw [(tridiagPoly_deg (dAI b) lAI (uAI b) b).2] at h1
      exact absurd h1 (by decide)
    obtain ⟨g, u, v, kE, kI, hg_ne, hE_fac, hI_fac, hbez⟩ :=
      qpoly_bezout (charpolyAE b) (charpolyAI b) hAI_ne
    -- Prove (qTrim g).length = 1 by contradiction using our 2-adic valuation proof!
    have hdeg_g : (qTrim g).length = 1 := by
      have hpos : 1 ≤ (qTrim g).length := by
        cases hgt : qTrim g with | nil => exact absurd hgt hg_ne | cons _ _ => simp
      by_cases hgt1 : 1 < (qTrim g).length
      · exfalso
        obtain ⟨G, cg, hcg, hlenG, hneG, hG_eq⟩ := qpoly_to_prim2 g hg_ne
        -- Factor zPolyE b and zPolyI b using G
        have hFE_fac : qEq (zToQ (zPolyE b)) (qMul g (qScale (2 * (b : Rat) - 1) kE)) := by
          intro k
          rw [zPolyE_eq_charpolyAE b hb2 k, qCoeff_scale, hE_fac k, qCoeff_mul, qCoeff_mul, ← sumTo_mul_left']
          apply sumTo_congr'; intro i _; rw [qCoeff_scale]; grind
        have hFI_fac : qEq (zToQ (zPolyI b)) (qMul g (qScale (oddProd b : Rat) kI)) := by
          intro k
          rw [zPolyI_eq_charpolyAI b hb2 k, qCoeff_scale, hI_fac k, qCoeff_mul, qCoeff_mul, ← sumTo_mul_left']
          apply sumTo_congr'; intro i _; rw [qCoeff_scale]; grind
        have hFI_prim : ¬ allEven (zPolyI b) := fun hall => (zPolyI_mod2 b hb2).2.1 (hall b)
        obtain ⟨HE, uE, vE, _, hneHE, huE_odd, hvE_odd, hFE_int⟩ :=
          gauss_factor_at_2 (zPolyE b) G g (qScale (2 * (b : Rat) - 1) kE) cg
            (zPolyE_prim2 b hb2) hneG hcg hG_eq hFE_fac
        obtain ⟨HI, uI, vI, hlenHI, hneHI, huI_odd, hvI_odd, hFI_int⟩ :=
          gauss_factor_at_2 (zPolyI b) G g (qScale (oddProd b : Rat) kI) cg
            hFI_prim hneG hcg hG_eq hFI_fac
        -- Step 1: From uI * F_I = vI * (G * H_I), the least odd index of G MUST equal deg G = G.length - 1!
        obtain ⟨d, hd_odd, hd_min⟩ := exists_min_odd G hneG
        obtain ⟨e, he_odd, he_min⟩ := exists_min_odd HI hneHI
        have hde_odd : ¬ ((2 : Int) ∣ zCoeff (zMul G HI) (d + e)) :=
          gauss_mod2_index G HI d e hd_odd hd_min he_odd he_min
        have hFI_de_odd : ¬ ((2 : Int) ∣ zCoeff (zPolyI b) (d + e)) := by
          intro h2
          have h1 := hFI_int (d + e)
          have h2r : (2 : Int) ∣ vI * zCoeff (zMul G HI) (d + e) := by
            rw [← h1]; exact Int.dvd_mul_of_dvd_right h2
          exact hde_odd (int_dvd2_mul vI _ hvI_odd h2r)
        have hde_eq_b : d + e = b := by
          by_cases hlt : d + e < b
          · exact absurd ((zPolyI_mod2 b hb2).1 (d + e) hlt) hFI_de_odd
          · by_cases hgt : b < d + e
            · have hz := (zPolyI_mod2 b hb2).2.2 (d + e) hgt
              rw [hz] at hFI_de_odd; exact absurd (Int.dvd_zero 2) hFI_de_odd
            · omega
        -- Check degree bound: d ≤ G.length - 1 and e ≤ HI.length - 1 and (G.length - 1) + (HI.length - 1) = b!
        have hd_le : d ≤ G.length - 1 := by
          by_cases hle : d ≤ G.length - 1
          · exact hle
          · exfalso; have := zCoeff_beyond G d (by omega); rw [this] at hd_odd; exact hd_odd (Int.dvd_zero 2)
        have he_le : e ≤ HI.length - 1 := by
          by_cases hle : e ≤ HI.length - 1
          · exact hle
          · exfalso; have := zCoeff_beyond HI e (by omega); rw [this] at he_odd; exact he_odd (Int.dvd_zero 2)
        have hdeg_sum : (G.length - 1) + (HI.length - 1) ≤ b := by
          have hHI_qne : qTrim (qScale (oddProd b : Rat) kI) ≠ [] := by
            intro hnil; rw [hnil] at hlenHI
            have : HI = [] := List.eq_nil_of_length_eq_zero hlenHI
            rw [this] at he_odd; exact he_odd (Int.dvd_zero 2)
          let dg := (qTrim g).length - 1
          let dh := (qTrim (qScale (oddProd b : Rat) kI)).length - 1
          have htop_nz : qCoeff (qMul g (qScale (oddProd b : Rat) kI)) (dg + dh) ≠ 0 := by
            rw [qCoeff_mul]
            have hsingle : sumTo (dg + dh + 1)
                (fun i => qCoeff g i * qCoeff (qScale (oddProd b : Rat) kI) (dg + dh - i)) =
                qCoeff g dg * qCoeff (qScale (oddProd b : Rat) kI) dh := by
              have hs := sumTo_single' (dg + dh + 1) dg
                (fun i => qCoeff g i * qCoeff (qScale (oddProd b : Rat) kI) (dg + dh - i))
                (by omega) (fun i hi hne => by
                  by_cases hgt : dg < i
                  · rw [← qCoeff_trim g i, qCoeff_beyond_len (qTrim g) i (by omega)]; grind
                  · rw [← qCoeff_trim (qScale (oddProd b : Rat) kI) (dg + dh - i),
                        qCoeff_beyond_len (qTrim (qScale (oddProd b : Rat) kI)) (dg + dh - i) (by omega)]; grind)
              simpa [show dg + dh - dg = dh by omega] using hs
            rw [hsingle, ← qCoeff_trim g dg, ← qCoeff_trim (qScale (oddProd b : Rat) kI) dh]
            exact rat_mul_ne_zero (qTrim_last_ne_zero g hg_ne)
              (qTrim_last_ne_zero (qScale (oddProd b : Rat) kI) hHI_qne)
          by_cases hle : (G.length - 1) + (HI.length - 1) ≤ b
          · exact hle
          · exfalso
            have hgt : b < dg + dh := by omega
            have hz := hFI_fac (dg + dh)
            rw [qCoeff_zToQ, (zPolyI_mod2 b hb2).2.2 (dg + dh) hgt] at hz
            exact htop_nz (by simpa using hz.symm)
        -- Therefore d = G.length - 1 ≥ 1!
        have hd_eq : d = G.length - 1 := by omega
        -- Step 2: If d ≥ 2, then G[0] and G[1] are both even, contradicting uE * F_E[1] odd!
        have hd_eq1 : d = 1 := by
          by_cases hge2 : 2 ≤ d
          · exfalso
            have hG0 : (2 : Int) ∣ zCoeff G 0 := hd_min 0 (by omega)
            have hG1 : (2 : Int) ∣ zCoeff G 1 := hd_min 1 (by omega)
            have hmul1 : zCoeff (zMul G HE) 1 = zCoeff G 0 * zCoeff HE 1 + zCoeff G 1 * zCoeff HE 0 := by
              rw [zCoeff_mul]; simp [sumToZ]
            have hev_prod : (2 : Int) ∣ zCoeff (zMul G HE) 1 := by
              rw [hmul1]
              exact Int.dvd_add (Int.dvd_mul_of_dvd_left hG0) (Int.dvd_mul_of_dvd_left hG1)
            have h1 := hFE_int 1
            have hev_lhs : (2 : Int) ∣ uE * zCoeff (zPolyE b) 1 := by
              rw [h1]; exact Int.dvd_mul_of_dvd_right hev_prod
            exact zPolyE_lin_odd b hb2 (int_dvd2_mul uE _ huE_odd hev_lhs)
          · omega
        -- Step 3: G is linear: G[k] = 0 for k ≥ 2, g0 = G[0] even, g1 = G[1] odd; and 8 ∣ g0!
        let g0 : Int := zCoeff G 0
        let g1 : Int := zCoeff G 1
        have hg0_even : (2 : Int) ∣ g0 := hd_min 0 (by omega)
        have hg1_odd : ¬ ((2 : Int) ∣ g1) := by simpa [hd_eq1, g1] using hd_odd
        have hg_tail : ∀ k, 2 ≤ k → zCoeff G k = 0 := fun k hk => zCoeff_beyond G k (by omega)
        have hHE0_odd : ¬ ((2 : Int) ∣ zCoeff HE 0) := by
          intro h2
          have h1 := hFE_int 1
          have hmul1 : zCoeff (zMul G HE) 1 = g0 * zCoeff HE 1 + g1 * zCoeff HE 0 := by
            rw [zCoeff_mul]; simp [sumToZ, g0, g1]
          have hev_rhs : (2 : Int) ∣ vE * zCoeff (zMul G HE) 1 := by
            rw [hmul1]
            exact Int.dvd_mul_of_dvd_right
              (Int.dvd_add (Int.dvd_mul_of_dvd_left hg0_even) (Int.dvd_mul_of_dvd_right h2))
          rw [← h1] at hev_rhs
          exact zPolyE_lin_odd b hb2 (int_dvd2_mul uE _ huE_odd hev_rhs)
        have hg0_div8 : (8 : Int) ∣ g0 := by
          have h0 := hFE_int 0
          have hmul0 : zCoeff (zMul G HE) 0 = g0 * zCoeff HE 0 := by
            rw [zCoeff_mul]; simp [sumToZ, g0]
          rw [hmul0] at h0
          have h8_lhs : (8 : Int) ∣ uE * zCoeff (zPolyE b) 0 :=
            Int.dvd_mul_of_dvd_right (zPolyE_const_div8 b hb2).1
          rw [h0] at h8_lhs
          have hprod_odd : ¬ ((2 : Int) ∣ vE * zCoeff HE 0) := by
            intro h2
            have hm : (vE * zCoeff HE 0) % 2 = ((vE % 2) * (zCoeff HE 0 % 2)) % 2 := Int.mul_emod _ _ _
            have h1' : vE % 2 = 1 := by omega
            have h2' : zCoeff HE 0 % 2 = 1 := by omega
            rw [h1', h2'] at hm; omega
          have hmul_re : vE * (g0 * zCoeff HE 0) = g0 * (vE * zCoeff HE 0) := by grind
          rw [hmul_re] at h8_lhs
          -- 8 ∣ g0 * odd ⇒ 8 ∣ g0
          have hodd_dvd8 : ∀ (x y : Int), ¬ ((2 : Int) ∣ y) → (8 : Int) ∣ x * y → (8 : Int) ∣ x := by
            intro x y hy h8
            have hm : (x * y) % 8 = ((x % 8) * (y % 8)) % 8 := Int.mul_emod _ _ _
            have h0' : (x * y) % 8 = 0 := by omega
            have hy_odd : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
            rcases hy_odd with h | h | h | h <;> rw [h] at hm <;> omega
          exact hodd_dvd8 g0 (vE * zCoeff HE 0) hprod_odd h8_lhs
        -- Step 4: Evaluate F_I(-g0 / g1) = 0 ⇒ Q_b(-m / g1) = 0 where g0 = 2m, 4 ∣ m!
        let m : Int := g0 / 2
        have hm_eq : g0 = 2 * m := by omega
        have hm_div4 : (4 : Int) ∣ m := by omega
        have hg1_ne : (g1 : Rat) ≠ 0 := by
          intro hz; have : g1 = 0 := int_rat_inj g1 0 hz
          rw [this] at hg1_odd; exact hg1_odd (Int.dvd_zero 2)
        let z0 : Rat := -((m : Rat) / (g1 : Rat))
        let y0 : Rat := 2 * z0
        have hG_eval0 : qEval (zToQ G) y0 = 0 := by
          rw [qEval_congr (zToQ G) [(g0 : Rat), (g1 : Rat)] (fun k => by
                rw [qCoeff_zToQ]
                match k with
                | 0 => rfl
                | 1 => rfl
                | k + 2 => rw [hg_tail (k + 2) (by omega)]; rfl)]
          simp only [qEval, y0, z0, hm_eq]
          push_cast
          have hc := Rat.div_mul_cancel hg1_ne (a := (m : Rat))
          grind
        have hg_eval0 : qEval g y0 = 0 := by
          have h1 : qEval (zToQ G) y0 = cg * qEval g y0 := by
            rw [qEval_congr (zToQ G) (qScale cg g) (fun k => by rw [qCoeff_zToQ, qCoeff_scale]; exact hG_eq k),
                qEval_scale]
          rw [hG_eval0] at h1
          rcases Rat.mul_eq_zero.mp h1.symm with h0 | hz
          · grind
          · exact hz
        have hFI_eval0 : qEval (zToQ (zPolyI b)) y0 = 0 := by
          rw [qEval_congr (zToQ (zPolyI b)) (qMul g (qScale (oddProd b : Rat) kI)) hFI_fac,
              qEval_mul, hg_eval0]; grind
        -- Express qEval (zToQ (zPolyI b)) (2 * z0) = 2^b * sumTo (b + 1) (fun k => Q_b[k] * z0^k)
        have hFI_sum : qEval (zToQ (zPolyI b)) y0 =
            ((2 : Int) ^ b : Rat) * sumTo (b + 1) (fun k => (zCoeff (zPolyMI b) k : Rat) * z0 ^ k) := by
          rw [qEval_eq_sum]
          have hlen_I : (zToQ (zPolyI b)).length = b + 1 := by
            simp [zToQ, zPolyI, zScalePow2]
          rw [hlen_I, ← sumTo_mul_left']
          apply sumTo_congr'; intro k hk
          rw [qCoeff_zToQ, zPolyI, zCoeff_scalePow2]
          simp only [show k ≤ b by omega, ↓reduceIte]
          have hpow : ((2 : Int) ^ (b - k) : Rat) * (2 * z0) ^ k = ((2 : Int) ^ b : Rat) * z0 ^ k := by
            have hmul_pow : ∀ (t : Nat) (a c : Rat), (a * c) ^ t = a ^ t * c ^ t := by
              intro t a c; induction t with
              | zero => simp
              | succ t iht => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, iht]; grind
            have h2pow : ((2 : Int) ^ (b - k) : Rat) * (2 : Rat) ^ k = ((2 : Int) ^ b : Rat) := by
              have hcast : ((2 : Int) ^ (b - k) : Rat) * ((2 : Int) ^ k : Rat) = ((2 : Int) ^ b : Rat) := by
                have hnat : (2 : Int) ^ (b - k) * (2 : Int) ^ k = (2 : Int) ^ b := by
                  rw [← Int.pow_add, show b - k + k = b by omega]
                exact_mod_cast hnat
              simpa using hcast
            rw [hmul_pow, ← Rat.mul_assoc, h2pow]
          push_cast at hpow ⊢
          rw [show ((2 : Rat) ^ (b - k) * (zCoeff (zPolyMI b) k : Rat)) * (2 * z0) ^ k =
                   (zCoeff (zPolyMI b) k : Rat) * (((2 : Rat) ^ (b - k)) * (2 * z0) ^ k) by grind,
              hpow]
          grind
        rw [hFI_sum] at hFI_eval0
        have h2b_ne : ((2 : Int) ^ b : Rat) ≠ 0 := by
          have : 0 < 2 ^ b := Nat.pow_pos (by omega)
          have hq : (0 : Rat) < ((2 ^ b : Nat) : Rat) := by exact_mod_cast this
          have : ((2 : Int) ^ b : Rat) = ((2 ^ b : Nat) : Rat) := by push_cast; rfl
          grind
        have hMI_eval0 : sumTo (b + 1) (fun k => (zCoeff (zPolyMI b) k : Rat) * z0 ^ k) = 0 := by
          rcases Rat.mul_eq_zero.mp hFI_eval0 with h0 | hz
          · exact absurd h0 h2b_ne
          · exact hz
        -- Clear denominator g1^b to get exact integer equation!
        have hZ_eq : sumToZ (b + 1) (fun k => zCoeff (zPolyMI b) k * (-m) ^ k * g1 ^ (b - k)) = 0 := by
          apply int_rat_inj
          have hcast : ∀ (n : Nat) (f : Nat → Int),
              ((sumToZ n f : Int) : Rat) = sumTo n (fun k => (f k : Rat)) := by
            intro n f; induction n with
            | zero => simp [sumToZ, sumTo]
            | succ n ihn => simp only [sumToZ, sumTo]; push_cast; rw [ihn]
          rw [hcast]
          have hmul_g1b : sumTo (b + 1) (fun k => ((zCoeff (zPolyMI b) k * (-m) ^ k * g1 ^ (b - k) : Int) : Rat)) =
              (g1 : Rat) ^ b * sumTo (b + 1) (fun k => (zCoeff (zPolyMI b) k : Rat) * z0 ^ k) := by
            rw [← sumTo_mul_left']
            apply sumTo_congr'; intro k hk
            push_cast
            have hpow_z0 : (g1 : Rat) ^ b * z0 ^ k = (- (m : Rat)) ^ k * (g1 : Rat) ^ (b - k) := by
              have hdiv_pow : ∀ (t : Nat) (a c : Rat), c ≠ 0 → (-(a / c)) ^ t * c ^ t = (-a) ^ t := by
                intro t a c hc
                induction t with
                | zero => simp
                | succ t iht =>
                  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ]
                  have hstep : (-(a / c)) ^ t * -(a / c) * (c ^ t * c) =
                      ((-(a / c)) ^ t * c ^ t) * (-(a / c) * c) := by grind
                  rw [hstep, iht]
                  have h1 := Rat.div_mul_cancel hc (a := a)
                  grind
              have hsplit_g : (g1 : Rat) ^ b = (g1 : Rat) ^ (b - k) * (g1 : Rat) ^ k := by
                have hpa : ∀ (x : Rat) (p q : Nat), x ^ (p + q) = x ^ p * x ^ q := by
                  intro x p q; induction q with
                  | zero => simp
                  | succ q ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind
                rw [← hpa, show b - k + k = b by omega]
              rw [hsplit_g]
              have hre : (g1 : Rat) ^ (b - k) * (g1 : Rat) ^ k * z0 ^ k =
                  (z0 ^ k * (g1 : Rat) ^ k) * (g1 : Rat) ^ (b - k) := by grind
              rw [hre, hdiv_pow k (m : Rat) (g1 : Rat) hg1_ne]
            rw [show (g1 : Rat) ^ b * ((zCoeff (zPolyMI b) k : Rat) * z0 ^ k) =
                     (zCoeff (zPolyMI b) k : Rat) * ((g1 : Rat) ^ b * z0 ^ k) by grind,
                hpow_z0]
            grind
          rw [hmul_g1b, hMI_eval0]; grind
        -- Split out k = 0: every k ≥ 1 is divisible by m, hence by 4!
        rw [sumToZ_shift b] at hZ_eq
        simp only [Int.pow_zero, Int.mul_one, Nat.sub_zero] at hZ_eq
        have htail_div4 : (4 : Int) ∣ sumToZ b (fun i => zCoeff (zPolyMI b) (i + 1) * (-m) ^ (i + 1) * g1 ^ (b - (i + 1))) := by
          apply sumToZ_dvd; intro i _
          rw [Int.pow_succ]
          have hm_neg : (4 : Int) ∣ -m := Int.dvd_neg.mpr hm_div4
          exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right hm_neg))
        have hhead_div4 : (4 : Int) ∣ zCoeff (zPolyMI b) 0 * g1 ^ b := by
          obtain ⟨t, ht⟩ := htail_div4
          exact ⟨-t, by omega⟩
        -- Since g1 is odd, g1^b is odd, so 4 ∣ zCoeff (zPolyMI b) 0, contradicting zPolyMI_const_not_div4!
        have hg1b_odd : ¬ ((2 : Int) ∣ g1 ^ b) := by
          have hpow_odd : ∀ n : Nat, ¬ ((2 : Int) ∣ g1 ^ n) := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [Int.pow_succ]
              exact int_odd_mul _ _ ihn hg1_odd
          exact hpow_odd b
        have h4_const : (4 : Int) ∣ zCoeff (zPolyMI b) 0 := by
          have hm : (zCoeff (zPolyMI b) 0 * g1 ^ b) % 4 =
              ((zCoeff (zPolyMI b) 0 % 4) * (g1 ^ b % 4)) % 4 := Int.mul_emod _ _ _
          have h0' : (zCoeff (zPolyMI b) 0 * g1 ^ b) % 4 = 0 := by omega
          have hodd4 : g1 ^ b % 4 = 1 ∨ g1 ^ b % 4 = 3 := by omega
          rcases hodd4 with h | h <;> rw [h] at hm <;> omega
        exact zPolyMI_const_not_div4 b hb2 h4_const
      · omega
    -- Now (qTrim g).length = 1, so g is a nonzero constant!
    have hg_const : qEq g [qCoeff g 0] ∧ qCoeff g 0 ≠ 0 := by
      have h0 : qCoeff g 0 ≠ 0 := by
        have hlast := qTrim_last_ne_zero g hg_ne
        rw [hdeg_g, qCoeff_trim] at hlast; exact hlast
      refine ⟨fun k => ?_, h0⟩
      cases k with
      | zero => rfl
      | succ k =>
        rw [← qCoeff_trim g (k + 1), qCoeff_beyond_len (qTrim g) (k + 1) (by omega)]; rfl
    let c0 := qCoeff g 0
    have hc0 : c0 ≠ 0 := hg_const.2
    refine ⟨qScale (1 / c0) u, qScale (1 / c0) v, fun k => ?_⟩
    have h1 : qCoeff (qAdd (qMul (qScale (1 / c0) u) (charpolyAE b))
                           (qMul (qScale (1 / c0) v) (charpolyAI b))) k =
        (1 / c0) * qCoeff (qAdd (qMul u (charpolyAE b)) (qMul v (charpolyAI b))) k := by
      rw [qCoeff_add, qCoeff_add, qCoeff_mul, qCoeff_mul, qCoeff_mul, qCoeff_mul, Rat.mul_add,
          ← sumTo_mul_left', ← sumTo_mul_left']
      congr 1
      · apply sumTo_congr'; intro i _; rw [qCoeff_scale]; grind
      · apply sumTo_congr'; intro i _; rw [qCoeff_scale]; grind
    rw [h1, hbez k, hg_const.1 k]
    cases k with
    | zero =>
      simp only [qCoeff]
      have := Rat.div_mul_cancel hc0 (a := (1 : Rat))
      grind
    | succ k => simp [qCoeff]

/-! ## 5. Complete Proof of Core Lemma `(M-ring)` (`ring_pair_observable`, All `b ≥ 1`) -/

/-- Shifting a matrix by `α I` preserves joint Krylov vanishing up to any order `N`:
if `s · M_1^j w_1 + s · M_2^j w_2 = 0` for all `j < N`, then the same holds for `M_1 + α I` and `M_2 + α I`. -/
private theorem shift_joint_blind (b N : Nat) (M1 M2 : Nat → Nat → Rat) (α : Rat)
    (s w1 w2 : Nat → Rat)
    (h : ∀ j, j < N → dot b s (iterMat b M1 j w1) + dot b s (iterMat b M2 j w2) = 0) :
    ∀ j, j < N →
      dot b s (iterMat b (shiftMat M1 α) j w1) + dot b s (iterMat b (shiftMat M2 α) j w2) = 0 := by
  -- Prove by induction on j that (M + α I)^j w = ∑_{k ≤ j} C(j, k) α^(j-k) M^k w
  -- Even simpler: prove ∀ j, ∀ m, j + m < N → dot s (A1^j M1^m w1) + dot s (A2^j M2^m w2) = 0!
  have hgen : ∀ j m, j + m < N →
      dot b s (iterMat b (shiftMat M1 α) j (iterMat b M1 m w1)) +
      dot b s (iterMat b (shiftMat M2 α) j (iterMat b M2 m w2)) = 0 := by
    intro j
    induction j with
    | zero => intro m hm; simpa [iterMat] using h m (by omega)
    | succ j ih =>
      intro m hm
      have hstep : ∀ (M : Nat → Nat → Rat) (v : Nat → Rat) (r : Nat), r < b →
          iterMat b (shiftMat M α) (j + 1) v r =
          iterMat b (shiftMat M α) j (matVec b M v) r + α * iterMat b (shiftMat M α) j v r := by
        intro M v r hr
        rw [show iterMat b (shiftMat M α) (j + 1) v r =
                 matVec b (shiftMat M α) (iterMat b (shiftMat M α) j v) r from rfl,
            ← iterMat_matVec_comm b (shiftMat M α) j v r]
        have hmv : ∀ q, q < b → matVec b (shiftMat M α) v q = matVec b M v q + α * v q := by
          intro q hq
          unfold matVec shiftMat
          have hcongr : sumTo b (fun c => (M q c + if q = c then α else 0) * v c) =
              sumTo b (fun c => M q c * v c + if c = q then α * v q else 0) := by
            apply sumTo_congr'; intro c _
            by_cases hqc : q = c
            · subst hqc; simp; grind
            · simp [hqc, show c ≠ q by omega]
          have hs := sumTo_single' b q (fun c => if c = q then α * v q else 0) hq (fun c _ hne => by simp [hne])
          rw [hcongr, sumTo_add', hs]; simp
        rw [iterMat_congr_lt b (shiftMat M α) j _ (fun q => matVec b M v q + α * v q) hmv r hr,
            iterMat_add, iterMat_scale]
      unfold dot
      have hc1 := sumTo_congr' b
        (fun r => s r * iterMat b (shiftMat M1 α) (j + 1) (iterMat b M1 m w1) r)
        (fun r => s r * iterMat b (shiftMat M1 α) j (iterMat b M1 (m + 1) w1) r +
                  α * (s r * iterMat b (shiftMat M1 α) j (iterMat b M1 m w1) r))
        (fun r hr => by rw [hstep M1 _ r hr]; simp only [iterMat]; grind)
      have hc2 := sumTo_congr' b
        (fun r => s r * iterMat b (shiftMat M2 α) (j + 1) (iterMat b M2 m w2) r)
        (fun r => s r * iterMat b (shiftMat M2 α) j (iterMat b M2 (m + 1) w2) r +
                  α * (s r * iterMat b (shiftMat M2 α) j (iterMat b M2 m w2) r))
        (fun r hr => by rw [hstep M2 _ r hr]; simp only [iterMat]; grind)
      rw [hc1, hc2, sumTo_add', sumTo_add', sumTo_mul_left', sumTo_mul_left']
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      unfold dot at h1 h2
      grind
  intro j hj
  simpa [iterMat] using hgen j 0 (by omega)

/-- Single-matrix shift preserves Krylov vanishing up to `N`. -/
private theorem shift_single_blind (b N : Nat) (M : Nat → Nat → Rat) (α : Rat)
    (s w : Nat → Rat)
    (h : ∀ j, j < N → dot b s (iterMat b M j w) = 0) :
    ∀ j, j < N → dot b s (iterMat b (shiftMat M α) j w) = 0 := by
  have h2 := shift_joint_blind b N M M α s w (fun _ => 0) (fun j hj => by
    have hz : ∀ r, r < b → iterMat b M j (fun _ => 0) r = 0 := by
      clear h hj; induction j with
      | zero => intro _ _; rfl
      | succ j ihj => intro r _; simp only [iterMat]; rw [matVec_congr b M _ (fun _ => 0) ihj r, matVec_zero]
    unfold dot at h ⊢
    have h0 := sumTo_zero' b (fun r => s r * iterMat b M j (fun _ => 0) r) (fun r hr => by rw [hz r hr]; grind)
    rw [h j hj, h0]; grind)
  intro j hj
  have h3 := h2 j hj
  have hz : ∀ r, r < b → iterMat b (shiftMat M α) j (fun _ => 0) r = 0 := by
    clear h h2 h3 hj; induction j with
    | zero => intro _ _; rfl
    | succ j ihj =>
      intro r _; simp only [iterMat]
      rw [matVec_congr b (shiftMat M α) _ (fun _ => 0) ihj r, matVec_zero]
  unfold dot at h3 ⊢
  have h0 := sumTo_zero' b (fun r => s r * iterMat b (shiftMat M α) j (fun _ => 0) r) (fun r hr => by rw [hz r hr]; grind)
  rw [h0] at h3
  grind

private theorem matAE_annihilated (b : Nat) (hb : 1 ≤ b) :
    ∀ w : Nat → Rat, ∀ r, r < b → evalMat b (matAE b) (charpolyAE b) w r = 0 := by
  by_cases hb1 : b ≤ 1
  · have hb_eq : b = 1 := by omega
    subst hb_eq
    intro w r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [charpolyAE, evalMat, matVec, matAE, shiftMat, ringTE, sumTo]; grind
  · have hb2 : 2 ≤ b := by omega
    have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
      have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
      have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
        have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
        push_cast at this; grind
      push_cast at hq; rw [hc] at hq; grind
    unfold charpolyAE; simp only [hb1, ↓reduceIte]
    apply tridiag_cayley_hamilton b hb (matAE b) (dAE b) lAE (uAE b)
    · intro r c _ _
      unfold matAE shiftMat ringTE dAE lAE uAE
      simp only [hb1, ↓reduceIte]
      by_cases h1 : r = c
      · subst h1
        simp only [↓reduceIte]
        by_cases hr0 : r = 0
        · simp [hr0]; grind
        · by_cases htop : r + 1 = b
          · simp only [hr0, htop, ↓reduceIte]
            have hd1 := Rat.div_mul_cancel h2b1 (a := 2 * (4 * (b : Rat) - 1))
            have hd2 := Rat.div_mul_cancel h2b1 (a := (2 : Rat))
            have hdiff : ((-((2 * (4 * (b : Rat) - 1)) / (2 * (b : Rat) - 1)) + 4) -
                          -((2 : Rat) / (2 * (b : Rat) - 1))) * (2 * (b : Rat) - 1) = 0 := by grind
            rcases Rat.mul_eq_zero.mp hdiff with hz | h0
            · grind
            · exact absurd h0 h2b1
          · simp [hr0, htop]; grind
      · by_cases h2 : r = c + 1
        · simp [h1, h2]
        · by_cases h3 : c = r + 1
          · subst h3; simp [h1, h2, show (r + 1 + 1 = b) ↔ (r + 2 = b) by omega]
          · simp [h1, h2, h3]
    · intro _ _; simp [lAE]

private theorem matAI_annihilated (b : Nat) (hb : 1 ≤ b) :
    ∀ w : Nat → Rat, ∀ r, r < b → evalMat b (matAI b) (charpolyAI b) w r = 0 := by
  by_cases hb1 : b ≤ 1
  · have hb_eq : b = 1 := by omega
    subst hb_eq
    intro w r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [charpolyAI, evalMat, matVec, matAI, shiftMat, ringTI, sumTo]; grind
  · have hb2 : 2 ≤ b := by omega
    have h2b1 : 2 * (b : Rat) - 1 ≠ 0 := by
      have hq : ((2 * (b - 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (b - 1) + 1 ≠ 0)
      have hc : ((b - 1 : Nat) : Rat) = (b : Rat) - 1 := by
        have : ((b - 1 + 1 : Nat) : Rat) = (b : Rat) := by exact_mod_cast (by omega : b - 1 + 1 = b)
        push_cast at this; grind
      push_cast at hq; rw [hc] at hq; grind
    unfold charpolyAI; simp only [hb1, ↓reduceIte]
    apply tridiag_cayley_hamilton b hb (matAI b) (dAI b) lAI (uAI b)
    · intro r c _ _
      unfold matAI shiftMat ringTI dAI lAI uAI
      simp only [hb1, ↓reduceIte]
      by_cases h1 : r = c
      · subst h1
        simp only [↓reduceIte]
        by_cases htop : r + 1 = b
        · simp only [htop, ↓reduceIte]
          have hd1 := Rat.div_mul_cancel h2b1 (a := 2 * (4 * (b : Rat) - 3))
          have hd2 := Rat.div_mul_cancel h2b1 (a := (2 : Rat))
          have hdiff : ((-((2 * (4 * (b : Rat) - 3)) / (2 * (b : Rat) - 1)) + 4) -
                        (2 : Rat) / (2 * (b : Rat) - 1)) * (2 * (b : Rat) - 1) = 0 := by grind
          rcases Rat.mul_eq_zero.mp hdiff with hz | h0
          · grind
          · exact absurd h0 h2b1
        · simp [htop]; grind
      · by_cases h2 : r = c + 1
        · simp [h1, h2]
        · by_cases h3 : c = r + 1
          · subst h3; simp [h1, h2, show (r + 1 + 1 = b) ↔ (r + 2 = b) by omega]
          · simp [h1, h2, h3]
    · intro q _
      have hnum : (0 : Rat) < 2 * ((q : Rat) + 1) := by
        have : (0 : Rat) < ((2 * (q + 1) : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * (q + 1))
        push_cast at this; exact this
      have hden : (0 : Rat) < 2 * (q : Rat) + 1 := by
        have : (0 : Rat) < ((2 * q + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * q + 1)
        push_cast at this; exact this
      have hpos := rat_div_pos hnum hden
      change (2 * ((q : Rat) + 1)) / (2 * (q : Rat) + 1) ≠ 0
      grind

/-- **Core Lemma `(M-ring)` (`CORE.md` §3, `V5`–`V6`, PROVED FOR ALL `b ≥ 1`):**
for every `b ≥ 1`, the sealed (`g = 0`) core ring pair `(T_E, T_I)` of `Cone3D(b + 1)` observed by
the single meridian bin `s = (1/2, …, 1/2, 1)` has **full Krylov rank `2b`** over `ℚ`:
if `(w_E, w_I) ∈ ℚ^b × ℚ^b` satisfies `s · T_E^j w_E + s · T_I^j w_I = 0` for all `j < 2b`, then
`w_E = 0` and `w_I = 0` on `0..b-1`. -/
theorem ring_pair_observable (b : Nat) (hb : 1 ≤ b) (wE wI : Nat → Rat)
    (hblind : ∀ j, j < 2 * b →
      dot b (ringSensor b) (iterMat b (ringTE b) j wE) +
      dot b (ringSensor b) (iterMat b (ringTI b) j wI) = 0) :
    ∀ q, q < b → wE q = 0 ∧ wI q = 0 := by
  -- Step 1: Shift by +4I to A_E = T_E + 4I and A_I = T_I + 4I
  have hA_init : ∀ j, j < 2 * b →
      dot b (ringSensor b) (iterMat b (matAE b) j wE) +
      dot b (ringSensor b) (iterMat b (matAI b) j wI) = 0 :=
    shift_joint_blind b (2 * b) (ringTE b) (ringTI b) 4 (ringSensor b) wE wI hblind
  -- Step 2: p_both = charpolyAE b * charpolyAI b is monic of degree 2b and annihilates BOTH A_E and A_I!
  let pE := charpolyAE b
  let pI := charpolyAI b
  let pBoth := qMul pE pI
  have hpE_deg : (∀ j, b < j → qCoeff pE j = 0) ∧ qCoeff pE b = 1 := by
    by_cases hb1 : b ≤ 1
    · have hb_eq : b = 1 := by omega
      subst hb_eq
      refine ⟨fun j hj => ?_, rfl⟩
      cases j with | zero => omega | succ j => cases j with | zero => omega | succ j => rfl
    · unfold pE charpolyAE; simp only [hb1, ↓reduceIte]; exact tridiagPoly_deg (dAE b) lAE (uAE b) b
  have hpI_deg : (∀ j, b < j → qCoeff pI j = 0) ∧ qCoeff pI b = 1 := by
    by_cases hb1 : b ≤ 1
    · have hb_eq : b = 1 := by omega
      subst hb_eq
      refine ⟨fun j hj => ?_, rfl⟩
      cases j with | zero => omega | succ j => cases j with | zero => omega | succ j => rfl
    · unfold pI charpolyAI; simp only [hb1, ↓reduceIte]; exact tridiagPoly_deg (dAI b) lAI (uAI b) b
  have hpBoth_deg : (∀ j, 2 * b < j → qCoeff pBoth j = 0) ∧ qCoeff pBoth (2 * b) = 1 := by
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [qCoeff_mul]
      apply sumTo_zero'; intro i hi
      by_cases h1 : b < i
      · rw [hpE_deg.1 i h1]; grind
      · rw [hpI_deg.1 (j - i) (by omega)]; grind
    · rw [qCoeff_mul]
      have hs := sumTo_single' (2 * b + 1) b (fun i => qCoeff pE i * qCoeff pI (2 * b - i))
        (by omega) (fun i hi hne => by
          by_cases h1 : b < i
          · rw [hpE_deg.1 i h1]; grind
          · rw [hpI_deg.1 (2 * b - i) (by omega)]; grind)
      rw [hs, show 2 * b - b = b by omega, hpE_deg.2, hpI_deg.2]; grind
  have hannE : ∀ v r, r < b → evalMat b (matAE b) pBoth v r = 0 := by
    intro v r hr
    rw [evalMat_congr_poly b (matAE b) pBoth (qMul pI pE) (qMul_comm_eq pE pI),
        evalMat_mul,
        evalMat_congr_vec b (matAE b) pI _ (fun _ => 0) (matAE_annihilated b hb v) r hr,
        evalMat_zero_vec]
  have hannI : ∀ v r, r < b → evalMat b (matAI b) pBoth v r = 0 := by
    intro v r hr
    rw [evalMat_mul,
        evalMat_congr_vec b (matAI b) pE _ (fun _ => 0) (matAI_annihilated b hb v) r hr,
        evalMat_zero_vec]
  -- Step 3: Extend joint vanishing to ALL j : Nat via the shared degree-2b recurrence pBoth!
  have hA_all : ∀ j,
      dot b (ringSensor b) (iterMat b (matAE b) j wE) +
      dot b (ringSensor b) (iterMat b (matAI b) j wI) = 0 := by
    -- Express M^(2b) v = - ∑_{i < 2b} c_i M^i v for both M = matAE b and M = matAI b
    have hrec : ∀ (M : Nat → Nat → Rat),
        (∀ v r, r < b → evalMat b M pBoth v r = 0) →
        ∀ v r, r < b →
          iterMat b M (2 * b) v r = - sumTo (2 * b) (fun i => qCoeff pBoth i * iterMat b M i v r) := by
      intro M hann v r hr
      have h0 := hann v r hr
      rw [evalMat_eq_sum] at h0
      have hlen : 2 * b < pBoth.length := by
        by_cases hlt : 2 * b < pBoth.length
        · exact hlt
        · exfalso; have := qCoeff_beyond_len pBoth (2 * b) (by omega)
          rw [hpBoth_deg.2] at this; exact absurd this (by decide)
      have htail : ∀ m, 2 * b + 1 ≤ m →
          sumTo m (fun j => qCoeff pBoth j * iterMat b M j v r) =
          sumTo (2 * b + 1) (fun j => qCoeff pBoth j * iterMat b M j v r) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases heq : 2 * b + 1 = m + 1
          · rw [heq]
          · rw [show sumTo (m + 1) (fun j => qCoeff pBoth j * iterMat b M j v r) =
                     sumTo m (fun j => qCoeff pBoth j * iterMat b M j v r) +
                     qCoeff pBoth m * iterMat b M m v r from rfl,
                ihm (by omega), hpBoth_deg.1 m (by omega)]; grind
      rw [htail pBoth.length (by omega)] at h0
      simp only [sumTo, hpBoth_deg.2, Rat.one_mul] at h0; grind
    have hiter_add : ∀ (M : Nat → Nat → Rat) (w : Nat → Rat) (a c r : Nat), r < b →
        iterMat b M (a + c) w r = iterMat b M a (iterMat b M c w) r := by
      intro M w a c
      induction a with
      | zero => intro r _; simp [iterMat]
      | succ a iha =>
        intro r _; rw [show a + 1 + c = (a + c) + 1 by omega]; simp only [iterMat]
        exact matVec_congr b M _ _ iha r
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hlt : j < 2 * b
      · exact hA_init j hlt
      · let k := j - 2 * b
        have hjk : j = 2 * b + k := by omega
        have hdot_rec : ∀ (M : Nat → Nat → Rat) (w : Nat → Rat),
            (∀ v r, r < b → evalMat b M pBoth v r = 0) →
            dot b (ringSensor b) (iterMat b M j w) =
            - sumTo (2 * b) (fun i => qCoeff pBoth i * dot b (ringSensor b) (iterMat b M (i + k) w)) := by
          intro M w hann
          unfold dot
          have h1 : sumTo b (fun r => ringSensor b r * iterMat b M j w r) =
              (-1 : Rat) * sumTo b (fun r => sumTo (2 * b) (fun i =>
                ringSensor b r * (qCoeff pBoth i * iterMat b M (i + k) w r))) := by
            rw [← sumTo_mul_left']
            apply sumTo_congr'; intro r hr
            rw [hjk, hiter_add M w (2 * b) k r hr, hrec M hann (iterMat b M k w) r hr]
            have h2 : sumTo (2 * b) (fun i => ringSensor b r * (qCoeff pBoth i * iterMat b M (i + k) w r)) =
                ringSensor b r * sumTo (2 * b) (fun i => qCoeff pBoth i * iterMat b M i (iterMat b M k w) r) := by
              rw [← sumTo_mul_left']
              apply sumTo_congr'; intro i _; rw [hiter_add M w i k r hr]
            rw [h2]; grind
          rw [h1, sumTo_swap']
          have h3 : sumTo (2 * b) (fun i => sumTo b (fun r => ringSensor b r * (qCoeff pBoth i * iterMat b M (i + k) w r))) =
              sumTo (2 * b) (fun i => qCoeff pBoth i * sumTo b (fun r => ringSensor b r * iterMat b M (i + k) w r)) := by
            apply sumTo_congr'; intro i _
            rw [← sumTo_mul_left']
            apply sumTo_congr'; intro r _; grind
          rw [h3]; grind
        rw [hdot_rec (matAE b) wE hannE, hdot_rec (matAI b) wI hannI]
        have hsum0 : sumTo (2 * b) (fun i => qCoeff pBoth i * dot b (ringSensor b) (iterMat b (matAE b) (i + k) wE)) +
            sumTo (2 * b) (fun i => qCoeff pBoth i * dot b (ringSensor b) (iterMat b (matAI b) (i + k) wI)) = 0 := by
          rw [← sumTo_add']
          apply sumTo_zero'; intro i hi
          have hih := ih (i + k) (by omega)
          grind
        grind
  -- Step 4: For EVERY polynomial P, s · P(A_E) w_E + s · P(A_I) w_I = 0!
  have hpoly_all : ∀ P : QPoly,
      dot b (ringSensor b) (evalMat b (matAE b) P wE) +
      dot b (ringSensor b) (evalMat b (matAI b) P wI) = 0 := by
    intro P
    have hdot_P : ∀ (M : Nat → Nat → Rat) (w : Nat → Rat),
        dot b (ringSensor b) (evalMat b M P w) =
        sumTo P.length (fun j => qCoeff P j * dot b (ringSensor b) (iterMat b M j w)) := by
      intro M w
      unfold dot
      have h1 : sumTo b (fun r => ringSensor b r * evalMat b M P w r) =
          sumTo b (fun r => sumTo P.length (fun j => qCoeff P j * (ringSensor b r * iterMat b M j w r))) := by
        apply sumTo_congr'; intro r _
        rw [evalMat_eq_sum, ← sumTo_mul_left']
        apply sumTo_congr'; intro j _; grind
      rw [h1, sumTo_swap']
      apply sumTo_congr'; intro j _
      rw [← sumTo_mul_left']
    rw [hdot_P (matAE b) wE, hdot_P (matAI b) wI, ← sumTo_add']
    apply sumTo_zero'; intro j _
    have hj := hA_all j; grind
  -- Step 5: Apply to P = X^j * pI to kill wI and get s · A_E^j (pI(A_E) wE) = 0 for all j < b!
  let vE : Nat → Rat := evalMat b (matAE b) pI wE
  have hvE_A_blind : ∀ j, j < b → dot b (ringSensor b) (iterMat b (matAE b) j vE) = 0 := by
    intro j _
    have hP := hpoly_all (qShift j pI)
    have hshift_eval : ∀ (k : Nat) (M : Nat → Nat → Rat) (w : Nat → Rat) (r : Nat), r < b →
        evalMat b M (qShift k pI) w r = iterMat b M k (evalMat b M pI w) r := by
      intro k M w
      induction k with
      | zero => intro r _; rfl
      | succ t iht =>
        intro r _
        simp only [qShift, evalMat, iterMat]
        rw [matVec_congr b M _ _ iht r]; grind
    have hI_zero : dot b (ringSensor b) (evalMat b (matAI b) (qShift j pI) wI) = 0 := by
      unfold dot
      apply sumTo_zero'; intro r hr
      rw [hshift_eval j (matAI b) wI r hr,
          iterMat_congr_lt b (matAI b) j _ (fun _ => 0) (matAI_annihilated b hb wI) r hr]
      have hz : ∀ m q, q < b → iterMat b (matAI b) m (fun _ => 0) q = 0 := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm => intro q _; simp only [iterMat]; rw [matVec_congr b (matAI b) _ (fun _ => 0) ihm q, matVec_zero]
      rw [hz j r hr]; grind
    rw [hI_zero] at hP
    unfold dot at hP ⊢
    rw [sumTo_congr' b _ (fun r => ringSensor b r * evalMat b (matAE b) (qShift j pI) wE r)
          (fun r hr => by rw [hshift_eval j (matAE b) wE r hr])]
    grind
  -- Shift back by -4I to get s · T_E^j vE = 0 for all j < b!
  have hvE_T_blind : ∀ j, j < b → dot b (ringSensor b) (iterMat b (ringTE b) j vE) = 0 := by
    have hs := shift_single_blind b b (matAE b) (-4) (ringSensor b) vE hvE_A_blind
    intro j hj
    have hEqM : ∀ m r, r < b →
        iterMat b (shiftMat (matAE b) (-4)) m vE r = iterMat b (ringTE b) m vE r := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro r _
        simp only [iterMat, matVec]
        apply sumTo_congr'; intro c hc
        rw [ihm c hc]
        have hmat : shiftMat (matAE b) (-4) r c = ringTE b r c := by
          unfold matAE shiftMat
          by_cases hrc : r = c <;> simp [hrc] <;> grind
        rw [hmat]
    have h1 := hs j hj
    unfold dot at h1 ⊢
    rw [sumTo_congr' b _ _ (fun r hr => by rw [← hEqM j r hr])]
    exact h1
  -- By ring_TE_cyclic, vE = pI(A_E) wE = 0 on 0..b-1!
  have hvE_zero : ∀ q, q < b → vE q = 0 := ring_TE_cyclic b hb vE hvE_T_blind
  -- Step 6: By ring_charpoly_coprime (U * pE + V * pI = 1), wE = 0 on 0..b-1!
  obtain ⟨U, V, hUV⟩ := ring_charpoly_coprime b hb
  have hwE_zero : ∀ q, q < b → wE q = 0 := by
    intro q hq
    have h1 : evalMat b (matAE b) (qAdd (qMul U pE) (qMul V pI)) wE q = wE q := by
      rw [evalMat_congr_poly b (matAE b) _ [1] hUV wE q]
      simp [evalMat, matVec_zero]
    rw [← h1, evalMat_add, evalMat_mul, evalMat_mul,
        evalMat_congr_vec b (matAE b) U _ (fun _ => 0) (matAE_annihilated b hb wE) q hq,
        evalMat_congr_vec b (matAE b) V _ (fun _ => 0) hvE_zero q hq,
        evalMat_zero_vec, evalMat_zero_vec]
    grind
  -- Step 7: Plug wE = 0 back into hblind to get s · T_I^j wI = 0 for all j < b, then ring_TI_cyclic!
  have hwI_blind : ∀ j, j < b → dot b (ringSensor b) (iterMat b (ringTI b) j wI) = 0 := by
    intro j hj
    have h1 := hblind j (by omega)
    have hE0 : dot b (ringSensor b) (iterMat b (ringTE b) j wE) = 0 := by
      unfold dot
      apply sumTo_zero'; intro r hr
      rw [iterMat_congr_lt b (ringTE b) j wE (fun _ => 0) hwE_zero r hr]
      have hz : ∀ m q, q < b → iterMat b (ringTE b) m (fun _ => 0) q = 0 := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm => intro q _; simp only [iterMat]; rw [matVec_congr b (ringTE b) _ (fun _ => 0) ihm q, matVec_zero]
      rw [hz j r hr]; grind
    grind
  have hwI_zero : ∀ q, q < b → wI q = 0 := ring_TI_cyclic b hb wI hwI_blind
  intro q hq
  exact ⟨hwE_zero q hq, hwI_zero q hq⟩

end Obelisk.Readings.RingChains
