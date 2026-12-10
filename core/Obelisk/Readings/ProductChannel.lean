import Obelisk.Readings.CellRadical

/-!
# Reading: the two-sided product transport channel (`Check R`, `P1`, `P2`, `P3`)

Lean core only. Formalizes the exact rational two-sided lattice transport generator
`L(g) = L₀ + g L₁` of `engine/arena` (`hosts.py`, `evaluate.py`, `contact_balance/replay.py`) on
`Cone3D(n)` (`ring = true`, 3D cylindrical ring weights `r_i = (2i + 1)/(2n)` and face radii
`(i + 1)/n`, equal diagonal halves) and `FlatMeridian(n)` (`ring = false`, unit weights), together
with the `n`-bin fine pooled sensor `R_fine`, the `4`-bin coarse pooled sensor `Q₄` (`n = 4m`), and
the exterior block preparation discrepancy `δ = u_I − u_II`.

**Proved here for all lattice sizes and all exchange strengths `g : Rat`:**
* `sensor_partner_invariant`, `finePooled_oddPart_zero`, `comm_kills_odd_iter`: `R_fine ∘ S = R_fine`,
  `R_fine ∘ P_− = 0`, and any operator commuting with partner exchange kills the odd projection at
  every order.
* `finePooled_L1_zero`, `second_order_affine_in_g`: partner exchange is invisible to `R_fine`
  (`R_fine L₁ = 0` for all `n`), so whenever orders `0` and `1` vanish, the second-order reading
  `R_fine L(g)² v = R_fine L₀² v + g · R_fine L₀ L₁ v` is strictly affine in `g`.
* `delta_not_odd`: the preparation discrepancy `δ` has both `P_+ δ ≠ 0` and `P_− δ ≠ 0` for every
  `m ≥ 1`.
* `finePooled_L0_decomp` (**Check R**): for every `n ≥ 1`,
  `R_fine L₀ v = A_f v + D_f v`, where `A_f v = ½ (K_rad (margI v) + K_ax (margJ v))` and the
  diagonal defect `D_f` vanishes identically on `FlatMeridian` (`ring = false`) and on every
  mirror-even state (`D_f (P_+ w) = 0`).
* `P3_flat_autonomous`, `P3_flat_all_orders_zero` (**Proposition P3**, all `n ≥ 1`, all `g`): on
  `FlatMeridian(n)`, `R_fine L_flat(g) v = K_ax (R_fine v)`, so `R_fine L_flat(g)^r v = 0` for all
  `r : Nat`, all `g : Rat`, and every `v ∈ ker R_fine` (in particular `v = δ`).
* `P2_cone_even_autonomous`, `P2_even_carrier_vanishes` (**Proposition P2**, all `n = 4m ≥ 4`,
  all `g`): on `Cone3D(n)`, `R_fine L_ee(g) w = ½ (K_rad + K_ax)(R_fine (P_+ w))`, and both
  even-carrier paths `R_fine L_ee(g)² δ_+ = 0` and `R_fine L_ee(g) L_eo(g) δ_− = 0` vanish
  identically for all `m ≥ 1` and all `g : Rat`.
* `delta_eq_prepI_sub_prepII`: for every `ring : Bool` and every `m ≥ 1`, `delta ring m` equals
  the literal block-preparation difference `subVec (prepI ring m) (prepII ring m)`.
* `P1_S0_m1`, `P1_r1_m1`, `P1_S0_ge2`, `P1_r1_bin3`, `P1_order_two_nonzero`,
  `P1_prep_diff_order_two_nonzero` (**Proposition P1**, all `n = 4m ≥ 4`, all `g : Rat`):
  closed-form coarse 4-bin second-order response `Q₄ L(g)² δ = S₀ + g · r₁`, proving
  `∃ b < 4, (Q₄ L(g)² (prepI − prepII))_b ≠ 0` for every `m ≥ 1` and every `g : Rat`.
-/
namespace Obelisk.Readings.ProductChannel

open Obelisk Obelisk.EndpointKernel Obelisk.Readings.CellPermanent

/-! ## 1. Two-sided lattice sites, vectors, summation, and partner involution -/

/-- The two field sheets meeting along the diagonal `i = j`: exterior `E` (`j ≤ i`) and
interior `I` (`i ≤ j`). -/
inductive Side where
  | E : Side
  | I : Side
  deriving DecidableEq, Repr

/-- Swap exterior and interior sheets. -/
def Side.flip : Side → Side
  | Side.E => Side.I
  | Side.I => Side.E

@[simp] theorem Side.flip_flip (s : Side) : s.flip.flip = s := by
  cases s <;> rfl

/-- Membership in the valid site set of the `n`-bin two-sided host (`n(n + 1)` sites total). -/
def validSite (n : Nat) (s : Side) (i j : Nat) : Prop :=
  match s with
  | Side.E => j ≤ i ∧ i < n
  | Side.I => i ≤ j ∧ j < n

/-- Amount vector over two-sided sites `(s, i, j)`. -/
abbrev Vec := Side → Nat → Nat → Rat

def zeroVec : Vec := fun _ _ _ => 0
def addVec (u v : Vec) : Vec := fun s i j => u s i j + v s i j
def subVec (u v : Vec) : Vec := fun s i j => u s i j - v s i j
def scaleVec (c : Rat) (v : Vec) : Vec := fun s i j => c * v s i j

/-- Basis unit vector carrying amount `1` at `(s₀, i₀, j₀)`. -/
def unitVec (s₀ : Side) (i₀ j₀ : Nat) : Vec :=
  fun s i j => if s = s₀ ∧ i = i₀ ∧ j = j₀ then 1 else 0

/-- Mirror partner involution `(S v)(s, i, j) = v(flip s, j, i)`. -/
def partnerVec (v : Vec) : Vec :=
  fun s i j => v s.flip j i

/-- Mirror-even and mirror-odd projections `P_+ = (I + S)/2` and `P_− = (I − S)/2`. -/
def evenPart (v : Vec) : Vec :=
  fun s i j => (1 / 2 : Rat) * (v s i j + v s.flip j i)

def oddPart (v : Vec) : Vec :=
  fun s i j => (1 / 2 : Rat) * (v s i j - v s.flip j i)

theorem partnerVec_involutive (v : Vec) : partnerVec (partnerVec v) = v := by
  funext s i j
  simp [partnerVec]

theorem even_add_odd (v : Vec) (s : Side) (i j : Nat) :
    evenPart v s i j + oddPart v s i j = v s i j := by
  simp only [evenPart, oddPart]
  grind

theorem partnerVec_oddPart (v : Vec) (s : Side) (i j : Nat) :
    partnerVec (oddPart v) s i j = - oddPart v s i j := by
  simp only [partnerVec, oddPart, Side.flip_flip]
  grind

@[simp] private theorem rat_add_zero (x : Rat) : x + 0 = x := by grind
@[simp] private theorem rat_zero_add (x : Rat) : 0 + x = x := by grind
@[simp] private theorem rat_mul_zero (x : Rat) : x * 0 = 0 := by grind
@[simp] private theorem rat_zero_mul (x : Rat) : 0 * x = 0 := by grind
@[simp] private theorem rat_one_mul (x : Rat) : 1 * x = x := by grind
@[simp] private theorem rat_mul_one (x : Rat) : x * 1 = x := by grind
@[simp] private theorem rat_sub_self (x : Rat) : x - x = 0 := by grind
@[simp] private theorem rat_sub_zero (x : Rat) : x - 0 = x := by grind
@[simp] private theorem rat_neg_zero : (-0 : Rat) = 0 := by grind

@[simp] private theorem ite_vec_apply (c : Prop) [Decidable c] (u v : Vec) (s : Side) (i j : Nat) :
    (if c then u else v) s i j = if c then u s i j else v s i j := by
  split <;> rfl

theorem rat_div_eq_of_mul_eq (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  have h1 : (a / b) * b = a := by grind
  have h2 : (c / d) * d = c := by grind
  grind

theorem rat_neg_div_mul_neg_div (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
    (- (a / b)) * (- (c / d)) = (a * c) / (b * d) := by
  have h1 : (a / b) * b = a := by grind
  have h2 : (c / d) * d = c := by grind
  have hbd : b * d ≠ 0 := by grind
  have h3 : ((a * c) / (b * d)) * (b * d) = a * c := by grind
  grind

theorem rat_neg_div_mul_div (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
    (- (a / b)) * (c / d) = (- (a * c)) / (b * d) := by
  have h1 : (a / b) * b = a := by grind
  have h2 : (c / d) * d = c := by grind
  have hbd : b * d ≠ 0 := by grind
  have h3 : ((- (a * c)) / (b * d)) * (b * d) = - (a * c) := by grind
  grind

theorem rat_neg_one_div (b : Rat) (hb : b ≠ 0) :
    - (1 / b) = (-1 : Rat) / b := by
  have h1 : (1 / b) * b = 1 := by grind
  have h2 : ((-1 : Rat) / b) * b = -1 := by grind
  grind

theorem rat_add_div_eq (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have h1 : (a / b) * b = a := by grind
  have h2 : (c / d) * d = c := by grind
  have hbd : b * d ≠ 0 := by grind
  have h3 : ((a * d + c * b) / (b * d)) * (b * d) = a * d + c * b := by grind
  grind

theorem evenPart_idem (v : Vec) : evenPart (evenPart v) = evenPart v := by
  funext s i j
  simp only [evenPart, Side.flip_flip]
  grind

theorem sumTo_add_eq (m : Nat) (f g : Nat → Rat) :
    sumTo m (fun k => f k + g k) = sumTo m f + sumTo m g := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih]; grind

theorem sumTo_sub_eq (m : Nat) (f g : Nat → Rat) :
    sumTo m (fun k => f k - g k) = sumTo m f - sumTo m g := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih]; grind

/-- Sum over `m` consecutive naturals `a, a + 1, ..., a + m - 1`. -/
def sumRange (a m : Nat) (f : Nat → Rat) : Rat :=
  sumTo m (fun k => f (a + k))

theorem sumRange_congr (a m : Nat) (f g : Nat → Rat)
    (h : ∀ k, a ≤ k → k < a + m → f k = g k) :
    sumRange a m f = sumRange a m g := by
  unfold sumRange
  apply sumTo_congr
  intro k hk
  exact h (a + k) (by omega) (by omega)

theorem sumRange_add (a m : Nat) (f g : Nat → Rat) :
    sumRange a m (fun k => f k + g k) = sumRange a m f + sumRange a m g := by
  unfold sumRange
  exact sumTo_add_eq m (fun k => f (a + k)) (fun k => g (a + k))

theorem sumRange_sub (a m : Nat) (f g : Nat → Rat) :
    sumRange a m (fun k => f k - g k) = sumRange a m f - sumRange a m g := by
  unfold sumRange
  exact sumTo_sub_eq m (fun k => f (a + k)) (fun k => g (a + k))

theorem sumRange_mul (a m : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange a m (fun k => c * f k) = c * sumRange a m f := by
  unfold sumRange
  exact sumTo_mul m c (fun k => f (a + k))

theorem sumRange_zero (a m : Nat) (f : Nat → Rat)
    (h : ∀ k, a ≤ k → k < a + m → f k = 0) :
    sumRange a m f = 0 := by
  unfold sumRange
  exact sumTo_zero m _ (fun k hk => h (a + k) (by omega) (by omega))

theorem sumTo_split (a b : Nat) (f : Nat → Rat) :
    sumTo (a + b) f = sumTo a f + sumRange a b f := by
  induction b with
  | zero => simp [sumRange, sumTo]
  | succ b ih =>
    have hab : a + (b + 1) = (a + b) + 1 := by omega
    rw [hab, sumTo, ih]
    unfold sumRange
    rw [sumTo]
    grind

theorem sumTo_comm (n m : Nat) (f : Nat → Nat → Rat) :
    sumTo n (fun i => sumTo m (fun j => f i j)) =
      sumTo m (fun j => sumTo n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumTo]
    symm
    exact sumTo_zero m _ (fun _ _ => rfl)
  | succ n ih =>
    rw [sumTo, ih, ← sumTo_add_eq]
    apply sumTo_congr
    intro j _
    rw [sumTo]

/-- Sum over all `n(n + 1)` valid sites of the two-sided host. -/
def sumSites (n : Nat) (f : Side → Nat → Nat → Rat) : Rat :=
  sumTo n (fun i => sumTo n (fun j =>
    (if j ≤ i then f Side.E i j else 0) + (if i ≤ j then f Side.I i j else 0)))

theorem sumSites_add (n : Nat) (f g : Side → Nat → Nat → Rat) :
    sumSites n (fun s i j => f s i j + g s i j) = sumSites n f + sumSites n g := by
  unfold sumSites
  rw [← sumTo_add_eq]
  apply sumTo_congr; intro i _
  rw [← sumTo_add_eq]
  apply sumTo_congr; intro j _
  split <;> split <;> grind

theorem sumSites_sub (n : Nat) (f g : Side → Nat → Nat → Rat) :
    sumSites n (fun s i j => f s i j - g s i j) = sumSites n f - sumSites n g := by
  unfold sumSites
  rw [← sumTo_sub_eq]
  apply sumTo_congr; intro i _
  rw [← sumTo_sub_eq]
  apply sumTo_congr; intro j _
  split <;> split <;> grind

theorem sumSites_mul (n : Nat) (c : Rat) (f : Side → Nat → Nat → Rat) :
    sumSites n (fun s i j => c * f s i j) = c * sumSites n f := by
  unfold sumSites
  rw [← sumTo_mul]
  apply sumTo_congr; intro i _
  rw [← sumTo_mul]
  apply sumTo_congr; intro j _
  split <;> split <;> grind

theorem sumSites_zero (n : Nat) (f : Side → Nat → Nat → Rat)
    (h : ∀ s i j, validSite n s i j → f s i j = 0) :
    sumSites n f = 0 := by
  unfold sumSites
  apply sumTo_zero; intro i hi
  apply sumTo_zero; intro j hj
  by_cases hji : j ≤ i
  · have hE := h Side.E i j ⟨hji, hi⟩
    by_cases hij : i ≤ j
    · have hI := h Side.I i j ⟨hij, hj⟩
      simp [hji, hij, hE, hI]
    · simp [hji, hij, hE]
  · have hij : i ≤ j := by omega
    have hI := h Side.I i j ⟨hij, hj⟩
    simp [hji, hij, hI]

theorem sumSites_congr (n : Nat) (f g : Side → Nat → Nat → Rat)
    (h : ∀ s i j, validSite n s i j → f s i j = g s i j) :
    sumSites n f = sumSites n g := by
  have hsub : sumSites n (fun s i j => f s i j - g s i j) = 0 :=
    sumSites_zero n _ (fun s i j hs => by rw [h s i j hs]; grind)
  rw [sumSites_sub] at hsub
  grind

theorem sumSites_unit (n : Nat) (s₀ : Side) (i₀ j₀ : Nat) (hs₀ : validSite n s₀ i₀ j₀)
    (g : Side → Nat → Nat → Rat) :
    sumSites n (fun s i j => unitVec s₀ i₀ j₀ s i j * g s i j) = g s₀ i₀ j₀ := by
  unfold sumSites
  cases s₀ with
  | E =>
    rcases hs₀ with ⟨hji₀, hi₀⟩
    have hj₀ : j₀ < n := Nat.lt_of_le_of_lt hji₀ hi₀
    rw [sumTo_single n i₀ _ hi₀ (fun i _ hne => by
      apply sumTo_zero; intro j _
      simp [unitVec, hne])]
    rw [sumTo_single n j₀ _ hj₀ (fun j _ hne => by
      simp [unitVec, hne])]
    simp [unitVec, hji₀]
  | I =>
    rcases hs₀ with ⟨hij₀, hj₀⟩
    have hi₀ : i₀ < n := Nat.lt_of_le_of_lt hij₀ hj₀
    rw [sumTo_single n i₀ _ hi₀ (fun i _ hne => by
      apply sumTo_zero; intro j _
      simp [unitVec, hne])]
    rw [sumTo_single n j₀ _ hj₀ (fun j _ hne => by
      simp [unitVec, hne])]
    simp [unitVec, hij₀]

/-! ## 2. Marginals and the `n`-bin / `4`-bin pooled sensors -/

/-- Radius-coordinate (`i`) marginal on `0 .. n - 1`. -/
def margI (n : Nat) (v : Vec) (i : Nat) : Rat :=
  if i < n then
    sumTo n (fun j => (if j ≤ i then v Side.E i j else 0) + (if i ≤ j then v Side.I i j else 0))
  else 0

/-- Depth-coordinate (`j`) marginal on `0 .. n - 1`. -/
def margJ (n : Nat) (v : Vec) (j : Nat) : Rat :=
  if j < n then
    sumTo n (fun i => (if j ≤ i then v Side.E i j else 0) + (if i ≤ j then v Side.I i j else 0))
  else 0

/-- Fine `n`-bin pooled sensor `R_fine` (`evaluate.py:fine_pooled`). -/
def finePooled (n : Nat) (v : Vec) (k : Nat) : Rat :=
  (1 / 2 : Rat) * (margI n v k + margJ n v k)

/-- Coarse `4`-bin pooled sensor `Q₄` on `n = 4m` (`evaluate.py:pooled`). -/
def coarsePooled (m : Nat) (v : Vec) (b : Nat) : Rat :=
  if b < 4 then sumRange (b * m) m (finePooled (4 * m) v) else 0

theorem margI_partner (n : Nat) (v : Vec) (k : Nat) :
    margI n (partnerVec v) k = margJ n v k := by
  unfold margI margJ partnerVec
  split
  · apply sumTo_congr; intro l _
    simp only [Side.flip]
    grind
  · rfl

theorem margJ_partner (n : Nat) (v : Vec) (k : Nat) :
    margJ n (partnerVec v) k = margI n v k := by
  have h := margI_partner n (partnerVec v) k
  rw [partnerVec_involutive] at h
  exact h.symm

theorem margI_add (n : Nat) (u v : Vec) (k : Nat) :
    margI n (addVec u v) k = margI n u k + margI n v k := by
  unfold margI addVec
  split
  · rw [← sumTo_add_eq]
    apply sumTo_congr; intro j _
    split <;> split <;> grind
  · grind

theorem margJ_add (n : Nat) (u v : Vec) (k : Nat) :
    margJ n (addVec u v) k = margJ n u k + margJ n v k := by
  unfold margJ addVec
  split
  · rw [← sumTo_add_eq]
    apply sumTo_congr; intro i _
    split <;> split <;> grind
  · grind

theorem margI_scale (n : Nat) (c : Rat) (v : Vec) (k : Nat) :
    margI n (scaleVec c v) k = c * margI n v k := by
  unfold margI scaleVec
  split
  · rw [← sumTo_mul]
    apply sumTo_congr; intro j _
    split <;> split <;> grind
  · grind

theorem margJ_scale (n : Nat) (c : Rat) (v : Vec) (k : Nat) :
    margJ n (scaleVec c v) k = c * margJ n v k := by
  unfold margJ scaleVec
  split
  · rw [← sumTo_mul]
    apply sumTo_congr; intro i _
    split <;> split <;> grind
  · grind

theorem finePooled_add (n : Nat) (u v : Vec) (k : Nat) :
    finePooled n (addVec u v) k = finePooled n u k + finePooled n v k := by
  simp only [finePooled, margI_add, margJ_add]
  grind

theorem finePooled_sub (n : Nat) (u v : Vec) (k : Nat) :
    finePooled n (subVec u v) k = finePooled n u k - finePooled n v k := by
  have heq : subVec u v = addVec u (scaleVec (-1) v) := by
    funext s i j; simp [subVec, addVec, scaleVec]; grind
  rw [heq, finePooled_add]
  simp only [finePooled, margI_scale, margJ_scale]
  grind

theorem finePooled_scale (n : Nat) (c : Rat) (v : Vec) (k : Nat) :
    finePooled n (scaleVec c v) k = c * finePooled n v k := by
  simp only [finePooled, margI_scale, margJ_scale]
  grind

theorem finePooled_eq_sumSites (n : Nat) (v : Vec) (k : Nat) (hk : k < n) :
    finePooled n v k =
      sumSites n (fun s i j =>
        ((if i = k then (1 / 2 : Rat) else 0) + (if j = k then (1 / 2 : Rat) else 0)) * v s i j) := by
  have hL : sumSites n (fun s i j => (if i = k then (1 / 2 : Rat) else 0) * v s i j) =
      (1 / 2 : Rat) * margI n v k := by
    unfold sumSites margI
    simp only [hk, ↓reduceIte]
    rw [sumTo_single n k _ hk (fun i _ hne => by
      apply sumTo_zero; intro j _
      simp [hne])]
    rw [← sumTo_mul]
    apply sumTo_congr; intro j _
    split <;> split <;> grind
  have hR : sumSites n (fun s i j => (if j = k then (1 / 2 : Rat) else 0) * v s i j) =
      (1 / 2 : Rat) * margJ n v k := by
    unfold sumSites margJ
    simp only [hk, ↓reduceIte]
    rw [sumTo_comm, sumTo_single n k _ hk (fun j _ hne => by
      apply sumTo_zero; intro i _
      simp [hne])]
    rw [← sumTo_mul]
    apply sumTo_congr; intro i _
    split <;> split <;> grind
  have hsplit : sumSites n (fun s i j =>
        ((if i = k then (1 / 2 : Rat) else 0) + (if j = k then (1 / 2 : Rat) else 0)) * v s i j) =
      sumSites n (fun s i j => (if i = k then (1 / 2 : Rat) else 0) * v s i j) +
        sumSites n (fun s i j => (if j = k then (1 / 2 : Rat) else 0) * v s i j) := by
    rw [← sumSites_add]
    apply sumSites_congr; intro s i j _
    grind
  rw [hsplit, hL, hR]
  unfold finePooled
  grind

theorem finePooled_unit (n : Nat) (s₀ : Side) (i₀ j₀ : Nat) (hs₀ : validSite n s₀ i₀ j₀)
    (k : Nat) (hk : k < n) :
    finePooled n (unitVec s₀ i₀ j₀) k =
      (if i₀ = k then (1 / 2 : Rat) else 0) + (if j₀ = k then (1 / 2 : Rat) else 0) := by
  rw [finePooled_eq_sumSites n _ k hk]
  have hcomm : (fun s i j =>
      ((if i = k then (1 / 2 : Rat) else 0) + (if j = k then (1 / 2 : Rat) else 0)) *
        unitVec s₀ i₀ j₀ s i j) =
      (fun s i j => unitVec s₀ i₀ j₀ s i j *
        ((if i = k then (1 / 2 : Rat) else 0) + (if j = k then (1 / 2 : Rat) else 0))) := by
    funext s i j; grind
  rw [hcomm, sumSites_unit n s₀ i₀ j₀ hs₀]

/-- **Sensor partner invariance (`R S = R`):** pooling both coordinates makes `R_fine` invariant
under the mirror involution `S`. -/
theorem sensor_partner_invariant (n : Nat) (v : Vec) (k : Nat) :
    finePooled n (partnerVec v) k = finePooled n v k := by
  simp only [finePooled, margI_partner, margJ_partner]
  grind

/-- **Partner-odd invisibility (`R P_− = 0`):** every mirror-odd vector is in `ker R_fine`. -/
theorem finePooled_oddPart_zero (n : Nat) (v : Vec) (k : Nat) :
    finePooled n (oddPart v) k = 0 := by
  have heq : oddPart v = scaleVec (1 / 2) (subVec v (partnerVec v)) := by
    funext s i j; simp [oddPart, scaleVec, subVec, partnerVec]
  rw [heq, finePooled_scale, finePooled_sub, sensor_partner_invariant]
  grind

theorem margI_evenPart (n : Nat) (v : Vec) (k : Nat) :
    margI n (evenPart v) k = finePooled n v k := by
  have heq : evenPart v = scaleVec (1 / 2) (addVec v (partnerVec v)) := by
    funext s i j; simp [evenPart, scaleVec, addVec, partnerVec]
  rw [heq, margI_scale, margI_add, margI_partner]
  rfl

theorem margJ_evenPart (n : Nat) (v : Vec) (k : Nat) :
    margJ n (evenPart v) k = finePooled n v k := by
  have heq : evenPart v = scaleVec (1 / 2) (addVec v (partnerVec v)) := by
    funext s i j; simp [evenPart, scaleVec, addVec, partnerVec]
  rw [heq, margJ_scale, margJ_add, margJ_partner]
  unfold finePooled
  grind

theorem finePooled_evenPart (n : Nat) (v : Vec) (k : Nat) :
    finePooled n (evenPart v) k = finePooled n v k := by
  simp only [finePooled, margI_evenPart, margJ_evenPart]
  grind

theorem margI_evenPart_fn (n : Nat) (v : Vec) :
    margI n (evenPart v) = finePooled n v := by
  funext k; exact margI_evenPart n v k

theorem margJ_evenPart_fn (n : Nat) (v : Vec) :
    margJ n (evenPart v) = finePooled n v := by
  funext k; exact margJ_evenPart n v k

/-- Iterating an operator `T`. -/
def iterOp (T : Vec → Vec) : Nat → Vec → Vec
  | 0, v => v
  | r + 1, v => T (iterOp T r v)

/-- Any linear-in-negation operator `T` commuting with `partnerVec` preserves mirror-oddness and
therefore produces identically zero `R_fine` reading on `oddPart v` at every order `r`. -/
theorem comm_kills_odd_iter (n : Nat) (T : Vec → Vec)
    (hcomm : ∀ w, partnerVec (T w) = T (partnerVec w))
    (hodd_map : ∀ w, partnerVec w = scaleVec (-1) w → T (scaleVec (-1) w) = scaleVec (-1) (T w))
    (v : Vec) (r : Nat) (k : Nat) :
    finePooled n (iterOp T r (oddPart v)) k = 0 := by
  have hodd_r : ∀ r : Nat, partnerVec (iterOp T r (oddPart v)) =
      scaleVec (-1) (iterOp T r (oddPart v)) := by
    intro r
    induction r with
    | zero =>
      funext s i j
      simp only [iterOp, scaleVec, partnerVec_oddPart]
      grind
    | succ r ih =>
      simp only [iterOp]
      rw [hcomm, ← hodd_map _ ih, ← ih]
  have hinv := sensor_partner_invariant n (iterOp T r (oddPart v)) k
  rw [hodd_r r, finePooled_scale] at hinv
  grind

/-! ## 3. Exact transport generator `L₀`, partner exchange `L₁`, and `L(g) = L₀ + g L₁` -/

/-- Outward radial jump rate from bin `i` to `i + 1` in amount units (`2(i+1)/(2i+1)` on `Cone3D`,
`1` on `FlatMeridian`). -/
def radUp (ring : Bool) (i : Nat) : Rat :=
  if ring then ((2 * (i + 1) : Nat) : Rat) / ((2 * i + 1 : Nat) : Rat) else 1

/-- Inward radial jump rate from bin `i` to `i - 1` in amount units (`2i/(2i+1)` on `Cone3D`,
`1` on `FlatMeridian`). -/
def radDn (ring : Bool) (i : Nat) : Rat :=
  if ring then ((2 * i : Nat) : Rat) / ((2 * i + 1 : Nat) : Rat) else 1

/-- Two-site conservative jump dipole: moves `rate` out of `(s₁, i₁, j₁)` and into `(s₂, i₂, j₂)`. -/
def dipole (s₁ : Side) (i₁ j₁ : Nat) (s₂ : Side) (i₂ j₂ : Nat) (rate : Rat) : Vec :=
  addVec (scaleVec rate (unitVec s₂ i₂ j₂)) (scaleVec (-rate) (unitVec s₁ i₁ j₁))

theorem finePooled_dipole (n : Nat) (s₁ : Side) (i₁ j₁ : Nat) (s₂ : Side) (i₂ j₂ : Nat)
    (h₁ : validSite n s₁ i₁ j₁) (h₂ : validSite n s₂ i₂ j₂) (rate : Rat)
    (k : Nat) (hk : k < n) :
    finePooled n (dipole s₁ i₁ j₁ s₂ i₂ j₂ rate) k =
      rate * (((if i₂ = k then (1 / 2 : Rat) else 0) + (if j₂ = k then (1 / 2 : Rat) else 0)) -
              ((if i₁ = k then (1 / 2 : Rat) else 0) + (if j₁ = k then (1 / 2 : Rat) else 0))) := by
  unfold dipole
  rw [finePooled_add, finePooled_scale, finePooled_scale,
      finePooled_unit n s₁ i₁ j₁ h₁ k hk, finePooled_unit n s₂ i₂ j₂ h₂ k hk]
  grind

/-- Column of the sealed transport generator `L₀` at site `(s, i, j)`.
Diagonal sites (`i = j`) carry half the full cell volume, doubling out-rates per unit amount. -/
def colL0 (ring : Bool) (n : Nat) (s : Side) (i j : Nat) : Vec :=
  let dm : Rat := if i = j then 2 else 1
  match s with
  | Side.E =>
    addVec
      (addVec
        (if i + 1 < n then dipole Side.E i j Side.E (i + 1) j (dm * radUp ring i) else zeroVec)
        (if j < i then dipole Side.E i j Side.E (i - 1) j (dm * radDn ring i) else zeroVec))
      (addVec
        (if j + 1 ≤ i then dipole Side.E i j Side.E i (j + 1) dm else zeroVec)
        (if 0 < j then dipole Side.E i j Side.E i (j - 1) dm else zeroVec))
  | Side.I =>
    addVec
      (addVec
        (if i + 1 ≤ j then dipole Side.I i j Side.I (i + 1) j (dm * radUp ring i) else zeroVec)
        (if 0 < i then dipole Side.I i j Side.I (i - 1) j (dm * radDn ring i) else zeroVec))
      (addVec
        (if j + 1 < n then dipole Side.I i j Side.I i (j + 1) dm else zeroVec)
        (if i < j then dipole Side.I i j Side.I i (j - 1) dm else zeroVec))

/-- Partner-exchange rate out of `(s, i, j)` into `(flip s, j, i)` (`(i + j + 1)/(2i + 1)` off-diagonal
on `Cone3D`, `1` on the diagonal or on `FlatMeridian`). -/
def exchRate (ring : Bool) (i j : Nat) : Rat :=
  if !ring || i == j then 1
  else ((i + j + 1 : Nat) : Rat) / ((2 * i + 1 : Nat) : Rat)

/-- Column of the partner-exchange generator `L₁` at site `(s, i, j)`. -/
def colL1 (ring : Bool) (s : Side) (i j : Nat) : Vec :=
  dipole s i j s.flip j i (exchRate ring i j)

/-- Lift a basis-column family `col` to a linear operator on `Vec` by summing over valid sites. -/
def applyCols (n : Nat) (col : Side → Nat → Nat → Vec) (v : Vec) : Vec :=
  fun s' i' j' => sumSites n (fun s i j => v s i j * col s i j s' i' j')

/-- Sealed transport generator `L₀`. -/
def L0 (ring : Bool) (n : Nat) : Vec → Vec :=
  applyCols n (colL0 ring n)

/-- Partner-exchange generator `L₁`. -/
def L1 (ring : Bool) (n : Nat) : Vec → Vec :=
  applyCols n (colL1 ring)

/-- Full transport-plus-exchange generator `L(g) = L₀ + g L₁`. -/
def Lg (ring : Bool) (n : Nat) (g : Rat) (v : Vec) : Vec :=
  addVec (L0 ring n v) (scaleVec g (L1 ring n v))

theorem applyCols_add (n : Nat) (col : Side → Nat → Nat → Vec) (u v : Vec) :
    applyCols n col (addVec u v) = addVec (applyCols n col u) (applyCols n col v) := by
  funext s' i' j'
  unfold applyCols addVec
  rw [← sumSites_add]
  apply sumSites_congr; intro s i j _
  grind

theorem applyCols_scale (n : Nat) (col : Side → Nat → Nat → Vec) (c : Rat) (v : Vec) :
    applyCols n col (scaleVec c v) = scaleVec c (applyCols n col v) := by
  funext s' i' j'
  unfold applyCols scaleVec
  rw [← sumSites_mul]
  apply sumSites_congr; intro s i j _
  grind

theorem margI_applyCols (n : Nat) (col : Side → Nat → Nat → Vec) (v : Vec) (r : Nat) (hr : r < n) :
    margI n (applyCols n col v) r =
      sumSites n (fun s i j => v s i j * margI n (col s i j) r) := by
  unfold margI applyCols
  simp only [hr, ↓reduceIte]
  unfold sumSites
  apply Eq.trans (b := sumTo n (fun j' => sumTo n (fun i => sumTo n (fun j =>
      (if j ≤ i then v Side.E i j *
          ((if j' ≤ r then col Side.E i j Side.E r j' else 0) +
           (if r ≤ j' then col Side.E i j Side.I r j' else 0)) else 0) +
      (if i ≤ j then v Side.I i j *
          ((if j' ≤ r then col Side.I i j Side.E r j' else 0) +
           (if r ≤ j' then col Side.I i j Side.I r j' else 0)) else 0)))))
  · apply sumTo_congr; intro j' _
    by_cases h1 : j' ≤ r <;> by_cases h2 : r ≤ j'
    · simp only [h1, h2, ↓reduceIte, ← sumTo_add_eq]
      apply sumTo_congr; intro i _
      apply sumTo_congr; intro j _; split <;> split <;> grind
    · simp only [h1, h2, ↓reduceIte, rat_add_zero]
    · simp only [h1, h2, ↓reduceIte, rat_zero_add]
    · omega
  · rw [sumTo_comm]
    apply sumTo_congr; intro i _
    rw [sumTo_comm]
    apply sumTo_congr; intro j _
    by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
    · simp only [h1, h2, ↓reduceIte, sumTo_add_eq]
      congr 1 <;> rw [← sumTo_add_eq, ← sumTo_mul]
    · simp only [h1, h2, ↓reduceIte, rat_add_zero, ← sumTo_mul]
    · simp only [h1, h2, ↓reduceIte, rat_zero_add, ← sumTo_mul]
    · omega

theorem margJ_applyCols (n : Nat) (col : Side → Nat → Nat → Vec) (v : Vec) (c : Nat) (hc : c < n) :
    margJ n (applyCols n col v) c =
      sumSites n (fun s i j => v s i j * margJ n (col s i j) c) := by
  unfold margJ applyCols
  simp only [hc, ↓reduceIte]
  unfold sumSites
  apply Eq.trans (b := sumTo n (fun i' => sumTo n (fun i => sumTo n (fun j =>
      (if j ≤ i then v Side.E i j *
          ((if c ≤ i' then col Side.E i j Side.E i' c else 0) +
           (if i' ≤ c then col Side.E i j Side.I i' c else 0)) else 0) +
      (if i ≤ j then v Side.I i j *
          ((if c ≤ i' then col Side.I i j Side.E i' c else 0) +
           (if i' ≤ c then col Side.I i j Side.I i' c else 0)) else 0)))))
  · apply sumTo_congr; intro i' _
    by_cases h1 : c ≤ i' <;> by_cases h2 : i' ≤ c
    · simp only [h1, h2, ↓reduceIte, ← sumTo_add_eq]
      apply sumTo_congr; intro i _
      apply sumTo_congr; intro j _; split <;> split <;> grind
    · simp only [h1, h2, ↓reduceIte, rat_add_zero]
    · simp only [h1, h2, ↓reduceIte, rat_zero_add]
    · omega
  · rw [sumTo_comm]
    apply sumTo_congr; intro i _
    rw [sumTo_comm]
    apply sumTo_congr; intro j _
    by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
    · simp only [h1, h2, ↓reduceIte, sumTo_add_eq]
      congr 1 <;> rw [← sumTo_add_eq, ← sumTo_mul]
    · simp only [h1, h2, ↓reduceIte, rat_add_zero, ← sumTo_mul]
    · simp only [h1, h2, ↓reduceIte, rat_zero_add, ← sumTo_mul]
    · omega

theorem finePooled_applyCols (n : Nat) (col : Side → Nat → Nat → Vec) (v : Vec)
    (k : Nat) (hk : k < n) :
    finePooled n (applyCols n col v) k =
      sumSites n (fun s i j => v s i j * finePooled n (col s i j) k) := by
  unfold finePooled
  rw [margI_applyCols n col v k hk, margJ_applyCols n col v k hk, ← sumSites_add, ← sumSites_mul]
  apply sumSites_congr; intro s i j _
  grind

theorem validSite_flip (n : Nat) (s : Side) (i j : Nat) (h : validSite n s i j) :
    validSite n s.flip j i := by
  cases s with
  | E => exact ⟨h.1, h.2⟩
  | I => exact ⟨h.1, h.2⟩

/-- **Partner exchange invisibility (`R_fine L₁ = 0` for all `n`):** exchanging amount between
`(s, i, j)` and `(flip s, j, i)` leaves `R_fine` identically zero. -/
theorem finePooled_L1_zero (ring : Bool) (n : Nat) (v : Vec) (k : Nat) :
    finePooled n (L1 ring n v) k = 0 := by
  by_cases hk : k < n
  · unfold L1
    rw [finePooled_applyCols n _ v k hk]
    apply sumSites_zero; intro s i j hs
    unfold colL1
    rw [finePooled_dipole n s i j s.flip j i hs (validSite_flip n s i j hs) _ k hk]
    grind
  · unfold finePooled margI margJ
    simp [hk]

/-- **Strict `g`-affinity of the second-order pooled response:** since `R_fine L₁ = 0`, both
`g · R_fine L₁ L₀ v` and `g² · R_fine L₁² v` vanish identically for every `v` and every `g : Rat`. -/
theorem second_order_affine_in_g (ring : Bool) (n : Nat) (g : Rat) (v : Vec) (k : Nat) :
    finePooled n (Lg ring n g (Lg ring n g v)) k =
      finePooled n (L0 ring n (L0 ring n v)) k +
        g * finePooled n (L0 ring n (L1 ring n v)) k := by
  unfold Lg
  rw [finePooled_add, finePooled_scale, finePooled_L1_zero]
  unfold L0
  rw [applyCols_add, applyCols_scale, finePooled_add, finePooled_scale]
  grind

/-! ## 4. 1D axis generators, diagonal defect, and **Check R** (`R_fine L₀ = A_f + D_f`) -/

/-- Nearest-neighbor 1D conservative link flux across face `l ↔ l + 1`. -/
def flux1D (ring : Bool) (u : Nat → Rat) (l : Nat) : Rat :=
  radUp ring l * u l - radDn ring (l + 1) * u (l + 1)

/-- 1D conservative axis generator on `0 .. n - 1` (`ring = true` is the 3D radial ring walk `K_rad`,
`ring = false` is the flat reflecting walk `K_ax`). -/
def K1D (ring : Bool) (n : Nat) (u : Nat → Rat) (k : Nat) : Rat :=
  if k < n then
    (if 0 < k then flux1D ring u (k - 1) else 0) -
      (if k + 1 < n then flux1D ring u k else 0)
  else 0

/-- Basis column `k`-entry of `K1D ring n` at source index `c < n`. -/
def colK1D (ring : Bool) (n c k : Nat) : Rat :=
  (if c + 1 < n then radUp ring c * ((if c + 1 = k then 1 else 0) - (if c = k then 1 else 0)) else 0) +
    (if 0 < c then radDn ring c * ((if c - 1 = k then 1 else 0) - (if c = k then 1 else 0)) else 0)

theorem K1D_eq_sum_col (ring : Bool) (n : Nat) (u : Nat → Rat) (k : Nat) (hk : k < n) :
    K1D ring n u k = sumTo n (fun c => u c * colK1D ring n c k) := by
  unfold K1D flux1D colK1D
  simp only [hk, ↓reduceIte]
  have hsplit : sumTo n (fun c =>
      u c * ((if c + 1 < n then radUp ring c * ((if c + 1 = k then 1 else 0) - (if c = k then 1 else 0)) else 0) +
             (if 0 < c then radDn ring c * ((if c - 1 = k then 1 else 0) - (if c = k then 1 else 0)) else 0))) =
      sumTo n (fun c => if c + 1 < n ∧ c + 1 = k then u c * radUp ring c else 0) -
      sumTo n (fun c => if c + 1 < n ∧ c = k then u c * radUp ring c else 0) +
      sumTo n (fun c => if 0 < c ∧ c - 1 = k then u c * radDn ring c else 0) -
      sumTo n (fun c => if 0 < c ∧ c = k then u c * radDn ring c else 0) := by
    rw [← sumTo_sub_eq, ← sumTo_add_eq, ← sumTo_sub_eq]
    apply sumTo_congr; intro c _
    by_cases h1 : c + 1 < n <;> by_cases h2 : 0 < c <;>
      by_cases e1 : c + 1 = k <;> by_cases e2 : c = k <;> by_cases e3 : c - 1 = k <;>
      simp [h1, h2, e1, e2, e3] <;> grind
  rw [hsplit]
  have s1 : sumTo n (fun c => if c + 1 < n ∧ c + 1 = k then u c * radUp ring c else 0) =
      if 0 < k then u (k - 1) * radUp ring (k - 1) else 0 := by
    by_cases hk0 : 0 < k
    · rw [sumTo_single n (k - 1) _ (by omega) (fun c _ hne => by
        have : ¬ (c + 1 < n ∧ c + 1 = k) := by omega
        simp [this])]
      have hcond2 : (k - 1) + 1 = k := by omega
      simp [hk, hk0, hcond2]
    · rw [sumTo_zero n _ (fun c _ => by
        have : ¬ (c + 1 < n ∧ c + 1 = k) := by omega
        simp [this])]
      simp [hk0]
  have s2 : sumTo n (fun c => if c + 1 < n ∧ c = k then u c * radUp ring c else 0) =
      if k + 1 < n then u k * radUp ring k else 0 := by
    rw [sumTo_single n k _ hk (fun c _ hne => by simp [hne])]
    by_cases hk1 : k + 1 < n <;> simp [hk1]
  have s3 : sumTo n (fun c => if 0 < c ∧ c - 1 = k then u c * radDn ring c else 0) =
      if k + 1 < n then u (k + 1) * radDn ring (k + 1) else 0 := by
    by_cases hk1 : k + 1 < n
    · rw [sumTo_single n (k + 1) _ hk1 (fun c _ hne => by
        have : ¬ (0 < c ∧ c - 1 = k) := by omega
        simp [this])]
      have hcond : 0 < k + 1 ∧ (k + 1) - 1 = k := by omega
      simp [hk1, hcond]
    · rw [sumTo_zero n _ (fun c _ => by
        have : ¬ (0 < c ∧ c - 1 = k) := by omega
        simp [this])]
      simp [hk1]
  have s4 : sumTo n (fun c => if 0 < c ∧ c = k then u c * radDn ring c else 0) =
      if 0 < k then u k * radDn ring k else 0 := by
    rw [sumTo_single n k _ hk (fun c _ hne => by simp [hne])]
    by_cases hk0 : 0 < k <;> simp [hk0]
  rw [s1, s2, s3, s4]
  by_cases hk0 : 0 < k <;> by_cases hk1 : k + 1 < n
  · have hkm1 : (k - 1) + 1 = k := by omega
    simp [hk0, hk1, hkm1]; grind
  · have hkm1 : (k - 1) + 1 = k := by omega
    simp [hk0, hk1, hkm1]; grind
  · simp [hk0, hk1]; grind
  · simp [hk0, hk1]

/-- Telescoping of `K1D` across `[a, a + m)`: all interior links cancel, leaving only the two
boundary faces `a - 1 ↔ a` and `a + m - 1 ↔ a + m`. -/
theorem sumRange_K1D_telescope (ring : Bool) (n a m : Nat) (hm : 0 < m) (ham : a + m ≤ n)
    (u : Nat → Rat) :
    sumRange a m (K1D ring n u) =
      (if 0 < a then flux1D ring u (a - 1) else 0) -
        (if a + m < n then flux1D ring u (a + m - 1) else 0) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨m', rfl⟩
  induction m' with
  | zero =>
    unfold sumRange
    simp only [sumTo, Nat.add_zero, Nat.add_one]
    unfold K1D
    have ha : a < n := by omega
    simp [ha]
  | succ m' ih =>
    have ih' := ih (by omega) (by omega)
    unfold sumRange at ih' ⊢
    rw [sumTo, ih']
    unfold K1D
    have hlt1 : a + (m' + 1) < n := by omega
    have hpos1 : 0 < a + (m' + 1) := by omega
    have heq1 : a + (m' + 1) - 1 = a + m' := by omega
    have heq2 : a + (m' + 1 + 1) - 1 = a + (m' + 1) := by omega
    have heq3 : a + (m' + 1) + 1 = a + (m' + 1 + 1) := by omega
    simp only [hlt1, hpos1, ↓reduceIte, heq1, heq2, heq3]
    grind

/-- Free product-walk marginal operator `A_f v = ½ (K_rad (margI v) + K_ax (margJ v))`. -/
def Af (ring : Bool) (n : Nat) (v : Vec) (k : Nat) : Rat :=
  (1 / 2 : Rat) * (K1D ring n (margI n v) k + K1D false n (margJ n v) k)

/-- Diagonal membrane defect column at `(s, i, i)` (`0` off-diagonal or on `FlatMeridian`,
`± 1/(2(2i + 1))` into neighbors `i ± 1` on `Cone3D`). -/
def colDf (ring : Bool) (n : Nat) (s : Side) (i j k : Nat) : Rat :=
  if ring && i == j then
    let sgn : Rat := match s with | Side.E => 1 | Side.I => -1
    let amp : Rat := sgn / ((2 * (2 * i + 1) : Nat) : Rat)
    (if i + 1 < n then amp * ((if i + 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0) +
      (if 0 < i then amp * ((if i - 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0)
  else 0

/-- Diagonal defect operator `D_f` (`contact_balance/replay.py:check_balances`). -/
def Df (ring : Bool) (n : Nat) (v : Vec) (k : Nat) : Rat :=
  if k < n then
    sumSites n (fun s i j => v s i j * colDf ring n s i j k)
  else 0

/-- Key basis-column identity of **Check R**: for every valid site `(s, i, j)` and bin `k < n`,
`R_fine (colL0(s, i, j))_k = ½ (colK1D(ring, i)_k + colK1D(false, j)_k) + colDf(s, i, j)_k`. -/
theorem finePooled_colL0 (ring : Bool) (n : Nat) (s : Side) (i j : Nat)
    (hs : validSite n s i j) (k : Nat) (hk : k < n) :
    finePooled n (colL0 ring n s i j) k =
      (1 / 2 : Rat) * (colK1D ring n i k + colK1D false n j k) + colDf ring n s i j k := by
  have hzero : finePooled n zeroVec k = 0 := by
    unfold finePooled margI margJ zeroVec
    have hz : sumTo n (fun j => (if j ≤ k then (0 : Rat) else 0) + (if k ≤ j then (0 : Rat) else 0)) = 0 :=
      sumTo_zero n _ (fun _ _ => by split <;> split <;> simp)
    simp only [hk, ↓reduceIte, hz]
    grind
  cases s with
  | E =>
    rcases hs with ⟨hji, hi⟩
    have hj : j < n := Nat.lt_of_le_of_lt hji hi
    unfold colL0
    simp only [finePooled_add]
    by_cases hij_eq : i = j
    · subst hij_eq
      have hnot_lt : ¬ i < i := Nat.lt_irrefl i
      have hnot_le : ¬ i + 1 ≤ i := by omega
      simp only [↓reduceIte, hnot_lt, hnot_le, hzero]
      have t1 : finePooled n (if i + 1 < n then dipole Side.E i i Side.E (i + 1) i (2 * radUp ring i) else zeroVec) k =
          if i + 1 < n then radUp ring i * ((if i + 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0 := by
        by_cases h1 : i + 1 < n
        · simp only [h1, ↓reduceIte]
          rw [finePooled_dipole n Side.E i i Side.E (i + 1) i ⟨Nat.le_refl i, hi⟩ ⟨by omega, h1⟩ _ k hk]
          grind
        · simp [h1, hzero]
      have t4 : finePooled n (if 0 < i then dipole Side.E i i Side.E i (i - 1) 2 else zeroVec) k =
          if 0 < i then ((if i - 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0 := by
        by_cases h2 : 0 < i
        · simp only [h2, ↓reduceIte]
          rw [finePooled_dipole n Side.E i i Side.E i (i - 1) ⟨Nat.le_refl i, hi⟩ ⟨by omega, hi⟩ _ k hk]
          grind
        · simp [h2, hzero]
      rw [t1, t4]
      unfold colK1D colDf radUp radDn
      cases ring
      · simp
        grind
      · simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
        have hden : ((2 * i + 1 : Nat) : Rat) ≠ 0 := by
          exact_mod_cast (by omega : 2 * i + 1 ≠ 0)
        have hden2 : ((2 * (2 * i + 1) : Nat) : Rat) = 2 * ((2 * i + 1 : Nat) : Rat) := by
          push_cast; grind
        have hnum_up : ((2 * (i + 1) : Nat) : Rat) / ((2 * i + 1 : Nat) : Rat) =
            1 + 1 / ((2 * i + 1 : Nat) : Rat) := by
          have : ((2 * (i + 1) : Nat) : Rat) = ((2 * i + 1 : Nat) : Rat) + 1 := by push_cast; grind
          rw [this]; grind
        have hnum_dn : ((2 * i : Nat) : Rat) / ((2 * i + 1 : Nat) : Rat) =
            1 - 1 / ((2 * i + 1 : Nat) : Rat) := by
          have : ((2 * i : Nat) : Rat) = ((2 * i + 1 : Nat) : Rat) - 1 := by push_cast; grind
          rw [this]; grind
        rw [hden2, hnum_up, hnum_dn]
        by_cases h1 : i + 1 < n <;> by_cases h2 : 0 < i <;>
          by_cases e1 : i + 1 = k <;> by_cases e2 : i = k <;> by_cases e3 : i - 1 = k <;>
          simp [h1, h2, e1, e2, e3] <;> grind
    · have hlt : j < i := by omega
      have hle1 : j + 1 ≤ i := by omega
      have hi_pos : 0 < i := by omega
      have hj1_lt : j + 1 < n := by omega
      simp only [hij_eq, ↓reduceIte, hlt, hle1]
      have t1 : finePooled n (if i + 1 < n then dipole Side.E i j Side.E (i + 1) j (1 * radUp ring i) else zeroVec) k =
          if i + 1 < n then (1 / 2 : Rat) * (radUp ring i * ((if i + 1 = k then 1 else 0) - (if i = k then 1 else 0))) else 0 := by
        by_cases h1 : i + 1 < n
        · simp only [h1, ↓reduceIte]
          rw [finePooled_dipole n Side.E i j Side.E (i + 1) j ⟨hji, hi⟩ ⟨by omega, h1⟩ _ k hk]
          grind
        · simp [h1, hzero]
      have t2 : finePooled n (dipole Side.E i j Side.E (i - 1) j (1 * radDn ring i)) k =
          (1 / 2 : Rat) * (radDn ring i * ((if i - 1 = k then 1 else 0) - (if i = k then 1 else 0))) := by
        rw [finePooled_dipole n Side.E i j Side.E (i - 1) j ⟨hji, hi⟩ ⟨by omega, by omega⟩ _ k hk]
        grind
      have t3 : finePooled n (dipole Side.E i j Side.E i (j + 1) 1) k =
          (1 / 2 : Rat) * ((if j + 1 = k then 1 else 0) - (if j = k then 1 else 0)) := by
        rw [finePooled_dipole n Side.E i j Side.E i (j + 1) ⟨hji, hi⟩ ⟨hle1, hi⟩ _ k hk]
        grind
      have t4 : finePooled n (if 0 < j then dipole Side.E i j Side.E i (j - 1) 1 else zeroVec) k =
          if 0 < j then (1 / 2 : Rat) * ((if j - 1 = k then 1 else 0) - (if j = k then 1 else 0)) else 0 := by
        by_cases h4 : 0 < j
        · simp only [h4, ↓reduceIte]
          rw [finePooled_dipole n Side.E i j Side.E i (j - 1) ⟨hji, hi⟩ ⟨by omega, hi⟩ _ k hk]
          grind
        · simp [h4, hzero]
      rw [t1, t2, t3, t4]
      unfold colK1D colDf
      have hbeq : (i == j) = false := beq_false_of_ne hij_eq
      simp only [hbeq, Bool.and_false, ↓reduceIte, hi_pos, hj1_lt, radUp, radDn]
      grind
  | I =>
    rcases hs with ⟨hij, hj⟩
    have hi : i < n := Nat.lt_of_le_of_lt hij hj
    unfold colL0
    simp only [finePooled_add]
    by_cases hij_eq : i = j
    · subst hij_eq
      have hnot_lt : ¬ i < i := Nat.lt_irrefl i
      have hnot_le : ¬ i + 1 ≤ i := by omega
      simp only [↓reduceIte, hnot_lt, hnot_le, hzero]
      have t2 : finePooled n (if 0 < i then dipole Side.I i i Side.I (i - 1) i (2 * radDn ring i) else zeroVec) k =
          if 0 < i then radDn ring i * ((if i - 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0 := by
        by_cases h2 : 0 < i
        · simp only [h2, ↓reduceIte]
          rw [finePooled_dipole n Side.I i i Side.I (i - 1) i ⟨Nat.le_refl i, hi⟩ ⟨by omega, hi⟩ _ k hk]
          grind
        · simp [h2, hzero]
      have t3 : finePooled n (if i + 1 < n then dipole Side.I i i Side.I i (i + 1) 2 else zeroVec) k =
          if i + 1 < n then ((if i + 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0 := by
        by_cases h1 : i + 1 < n
        · simp only [h1, ↓reduceIte]
          rw [finePooled_dipole n Side.I i i Side.I i (i + 1) ⟨Nat.le_refl i, hi⟩ ⟨by omega, h1⟩ _ k hk]
          grind
        · simp [h1, hzero]
      rw [t2, t3]
      unfold colK1D colDf radUp radDn
      cases ring
      · simp
        grind
      · simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
        have hden2 : ((2 * (2 * i + 1) : Nat) : Rat) = 2 * ((2 * i + 1 : Nat) : Rat) := by
          push_cast; grind
        have hnum_up : ((2 * (i + 1) : Nat) : Rat) / ((2 * i + 1 : Nat) : Rat) =
            1 + 1 / ((2 * i + 1 : Nat) : Rat) := by
          have : ((2 * (i + 1) : Nat) : Rat) = ((2 * i + 1 : Nat) : Rat) + 1 := by push_cast; grind
          rw [this]; grind
        have hnum_dn : ((2 * i : Nat) : Rat) / ((2 * i + 1 : Nat) : Rat) =
            1 - 1 / ((2 * i + 1 : Nat) : Rat) := by
          have : ((2 * i : Nat) : Rat) = ((2 * i + 1 : Nat) : Rat) - 1 := by push_cast; grind
          rw [this]; grind
        rw [hden2, hnum_up, hnum_dn]
        by_cases h1 : i + 1 < n <;> by_cases h2 : 0 < i <;>
          by_cases e1 : i + 1 = k <;> by_cases e2 : i = k <;> by_cases e3 : i - 1 = k <;>
          simp [h1, h2, e1, e2, e3] <;> grind
    · have hlt : i < j := by omega
      have hle1 : i + 1 ≤ j := by omega
      have hi1_lt : i + 1 < n := by omega
      have hj_pos : 0 < j := by omega
      simp only [hij_eq, ↓reduceIte, hlt, hle1]
      have t1 : finePooled n (dipole Side.I i j Side.I (i + 1) j (1 * radUp ring i)) k =
          (1 / 2 : Rat) * (radUp ring i * ((if i + 1 = k then 1 else 0) - (if i = k then 1 else 0))) := by
        rw [finePooled_dipole n Side.I i j Side.I (i + 1) j ⟨hij, hj⟩ ⟨hle1, hj⟩ _ k hk]
        grind
      have t2 : finePooled n (if 0 < i then dipole Side.I i j Side.I (i - 1) j (1 * radDn ring i) else zeroVec) k =
          if 0 < i then (1 / 2 : Rat) * (radDn ring i * ((if i - 1 = k then 1 else 0) - (if i = k then 1 else 0))) else 0 := by
        by_cases h2 : 0 < i
        · simp only [h2, ↓reduceIte]
          rw [finePooled_dipole n Side.I i j Side.I (i - 1) j ⟨hij, hj⟩ ⟨by omega, hj⟩ _ k hk]
          grind
        · simp [h2, hzero]
      have t3 : finePooled n (if j + 1 < n then dipole Side.I i j Side.I i (j + 1) 1 else zeroVec) k =
          if j + 1 < n then (1 / 2 : Rat) * ((if j + 1 = k then 1 else 0) - (if j = k then 1 else 0)) else 0 := by
        by_cases h3 : j + 1 < n
        · simp only [h3, ↓reduceIte]
          rw [finePooled_dipole n Side.I i j Side.I i (j + 1) ⟨hij, hj⟩ ⟨by omega, h3⟩ _ k hk]
          grind
        · simp [h3, hzero]
      have t4 : finePooled n (dipole Side.I i j Side.I i (j - 1) 1) k =
          (1 / 2 : Rat) * ((if j - 1 = k then 1 else 0) - (if j = k then 1 else 0)) := by
        rw [finePooled_dipole n Side.I i j Side.I i (j - 1) ⟨hij, hj⟩ ⟨by omega, by omega⟩ _ k hk]
        grind
      rw [t1, t2, t3, t4]
      unfold colK1D colDf
      have hbeq : (i == j) = false := beq_false_of_ne hij_eq
      simp only [hbeq, Bool.and_false, ↓reduceIte, hi1_lt, hj_pos, radUp, radDn]
      grind

/-- **Check R (`R_fine L₀ = A_f + D_f` for all `n ≥ 1`):** exact marginal decomposition of the
sealed transport generator on both `Cone3D(n)` and `FlatMeridian(n)`. -/
theorem finePooled_L0_decomp (ring : Bool) (n : Nat) (v : Vec) (k : Nat) :
    finePooled n (L0 ring n v) k = Af ring n v k + Df ring n v k := by
  by_cases hk : k < n
  · unfold L0
    rw [finePooled_applyCols n _ v k hk]
    have hcongr : sumSites n (fun s i j => v s i j * finePooled n (colL0 ring n s i j) k) =
        (1 / 2 : Rat) * sumSites n (fun s i j => v s i j * colK1D ring n i k) +
        (1 / 2 : Rat) * sumSites n (fun s i j => v s i j * colK1D false n j k) +
        Df ring n v k := by
      unfold Df
      simp only [hk, ↓reduceIte]
      rw [← sumSites_mul, ← sumSites_mul, ← sumSites_add, ← sumSites_add]
      apply sumSites_congr; intro s i j hs
      rw [finePooled_colL0 ring n s i j hs k hk]
      grind
    rw [hcongr]
    have hI : sumSites n (fun s i j => v s i j * colK1D ring n i k) =
        K1D ring n (margI n v) k := by
      rw [K1D_eq_sum_col ring n _ k hk]
      unfold sumSites margI
      apply sumTo_congr; intro i hi
      simp only [hi, ↓reduceIte]
      apply Eq.trans (b := sumTo n (fun j => colK1D ring n i k *
          ((if j ≤ i then v Side.E i j else 0) + (if i ≤ j then v Side.I i j else 0))))
      · apply sumTo_congr; intro j _
        split <;> split <;> grind
      · rw [sumTo_mul]; grind
    have hJ : sumSites n (fun s i j => v s i j * colK1D false n j k) =
        K1D false n (margJ n v) k := by
      rw [K1D_eq_sum_col false n _ k hk]
      unfold sumSites margJ
      rw [sumTo_comm]
      apply sumTo_congr; intro j hj
      simp only [hj, ↓reduceIte]
      apply Eq.trans (b := sumTo n (fun i => colK1D false n j k *
          ((if j ≤ i then v Side.E i j else 0) + (if i ≤ j then v Side.I i j else 0))))
      · apply sumTo_congr; intro i _
        split <;> split <;> grind
      · rw [sumTo_mul]; grind
    rw [hI, hJ]
    unfold Af
    grind
  · unfold finePooled margI margJ Af K1D Df
    simp [hk]

/-! ## 5. Propositions **P3** (FlatMeridian) and **P2** (Cone3D even-carrier vanishing) -/

theorem Df_flat_zero (n : Nat) (v : Vec) (k : Nat) :
    Df false n v k = 0 := by
  unfold Df
  split
  · apply sumSites_zero; intro s i j _
    simp [colDf]
  · rfl

/-- **Proposition P3 (`RIGOR.md`, all `n ≥ 1`, all `g : Rat`):** on `FlatMeridian(n)`, the fine
pooled sensor evolves autonomously (`R_fine L_flat(g) v = K_ax (R_fine v)`). -/
theorem P3_flat_autonomous (n : Nat) (g : Rat) (v : Vec) (k : Nat) :
    finePooled n (Lg false n g v) k = K1D false n (finePooled n v) k := by
  unfold Lg
  rw [finePooled_add, finePooled_scale, finePooled_L1_zero, finePooled_L0_decomp, Df_flat_zero]
  by_cases hk : k < n
  · unfold Af
    rw [K1D_eq_sum_col false n (margI n v) k hk,
        K1D_eq_sum_col false n (margJ n v) k hk,
        K1D_eq_sum_col false n (finePooled n v) k hk]
    have h1 : (1 / 2 : Rat) *
        (sumTo n (fun c => margI n v c * colK1D false n c k) +
         sumTo n (fun c => margJ n v c * colK1D false n c k)) =
        sumTo n (fun c => finePooled n v c * colK1D false n c k) := by
      rw [← sumTo_add_eq, ← sumTo_mul]
      apply sumTo_congr; intro c _
      unfold finePooled; grind
    rw [h1]; grind
  · unfold Af K1D
    simp [hk]

theorem K1D_zero_of_zero (ring : Bool) (n : Nat) (u : Nat → Rat)
    (hu : ∀ c, c < n → u c = 0) (k : Nat) :
    K1D ring n u k = 0 := by
  by_cases hk : k < n
  · rw [K1D_eq_sum_col ring n u k hk]
    apply sumTo_zero; intro c hc
    rw [hu c hc]; grind
  · unfold K1D; simp [hk]

/-- **Proposition P3 corollary (all `n ≥ 1`, all `g : Rat`, all orders `r`):** every initial
discrepancy `v` with `R_fine v = 0` produces identically zero pooled readings at every order `r` on
`FlatMeridian(n)`. -/
theorem P3_flat_all_orders_zero (n : Nat) (g : Rat) (v : Vec)
    (hv : ∀ c, c < n → finePooled n v c = 0) (r : Nat) (k : Nat) :
    finePooled n (iterOp (Lg false n g) r v) k = 0 := by
  induction r generalizing k with
  | zero =>
    by_cases hk : k < n
    · exact hv k hk
    · unfold finePooled margI margJ; simp [hk]
  | succ r ih =>
    simp only [iterOp]
    rw [P3_flat_autonomous]
    exact K1D_zero_of_zero false n _ (fun c _ => ih c) k

/-- On `Cone3D(n)`, the opposite-sign diagonal defects on `(E, i, i)` and `(I, i, i)` cancel
identically on every mirror-even vector `evenPart w`. -/
theorem Df_evenPart_zero (ring : Bool) (n : Nat) (w : Vec) (k : Nat) :
    Df ring n (evenPart w) k = 0 := by
  unfold Df
  split
  · unfold sumSites
    apply sumTo_zero; intro i _
    apply sumTo_zero; intro j _
    by_cases hij_eq : i = j
    · subst hij_eq
      simp only [Nat.le_refl, ↓reduceIte, evenPart, Side.flip, colDf]
      cases ring <;> simp <;> grind
    · have hbeq : (i == j) = false := beq_false_of_ne hij_eq
      simp [colDf, hbeq]
  · rfl

/-- The even-to-even block `L_ee(g) w = P_+ (L(g) (P_+ w))`. -/
def Lee (n : Nat) (g : Rat) (w : Vec) : Vec :=
  evenPart (Lg true n g (evenPart w))

/-- **Proposition P2 autonomy (`RIGOR.md`, all `n ≥ 1`, all `g : Rat`):** on `Cone3D(n)`, the
mirror-even transport block `L_ee(g)` evolves `R_fine` autonomously under `½ (K_rad + K_ax)`. -/
theorem P2_cone_even_autonomous (n : Nat) (g : Rat) (w : Vec) (k : Nat) :
    finePooled n (Lee n g w) k =
      (1 / 2 : Rat) *
        (K1D true n (finePooled n (evenPart w)) k +
         K1D false n (finePooled n (evenPart w)) k) := by
  unfold Lee
  rw [finePooled_evenPart]
  unfold Lg
  rw [finePooled_add, finePooled_scale, finePooled_L1_zero, finePooled_L0_decomp, Df_evenPart_zero]
  unfold Af
  have hfe : finePooled n (evenPart w) = finePooled n w := funext (finePooled_evenPart n w)
  rw [margI_evenPart_fn, margJ_evenPart_fn, hfe]
  grind

/-! ## 6. Block preparations `u_I`, `u_II`, discrepancy `δ`, and all-`n = 4m`, all-`g` **P2** & **P1** -/

/-- Ring weight sum identity `Σ_{k = a}^{a + m - 1} (2k + 1) = m (2a + m)`. -/
theorem sumRange_odd (a m : Nat) :
    sumRange a m (fun k => ((2 * k + 1 : Nat) : Rat)) = ((m * (2 * a + m) : Nat) : Rat) := by
  unfold sumRange
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    rw [sumTo, ih]
    push_cast
    grind

/-- Radial factor `ρ(i)` of `δ = u_I − u_II` on `n = 4m` (`PREP_I = [(0,2),(1,3)]`,
`PREP_II = [(0,3),(1,2)]`). -/
def rho (ring : Bool) (m i : Nat) : Rat :=
  if 2 * m ≤ i ∧ i < 3 * m then
    if ring then ((2 * i + 1 : Nat) : Rat) / ((5 * m * m : Nat) : Rat)
    else 1 / (m : Rat)
  else if 3 * m ≤ i ∧ i < 4 * m then
    if ring then - (((2 * i + 1 : Nat) : Rat) / ((7 * m * m : Nat) : Rat))
    else - (1 / (m : Rat))
  else 0

/-- Depth factor `τ(j)` of `δ = u_I − u_II` on `n = 4m`. -/
def tau (m j : Nat) : Rat :=
  if j < m then 1 / ((2 * m : Nat) : Rat)
  else if j < 2 * m then - (1 / ((2 * m : Nat) : Rat))
  else 0

/-- Exact block-normalized preparation discrepancy `δ = u_I − u_II` on `n = 4m`. -/
def delta (ring : Bool) (m : Nat) : Vec :=
  fun s i j =>
    match s with
    | Side.E => rho ring m i * tau m j
    | Side.I => 0

/-- Block-normalized exterior preparation (`evaluate.py:prepare`) for a two-block cell list
`[(a₁, b₁), (a₂, b₂)]` on `n = 4m`, proving `delta` is literally `u_I − u_II`. -/
def seedWeight (ring : Bool) (n i : Nat) : Rat :=
  if ring then ((2 * i + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat) else 1

def blockPrep (ring : Bool) (m a b : Nat) : Vec :=
  let n := 4 * m
  let tot := sumSites n (fun s i j =>
    if s = Side.E ∧ a * m ≤ j ∧ j < (a + 1) * m ∧ b * m ≤ i ∧ i < (b + 1) * m then
      seedWeight ring n i
    else 0)
  fun s i j =>
    if s = Side.E ∧ a * m ≤ j ∧ j < (a + 1) * m ∧ b * m ≤ i ∧ i < (b + 1) * m then
      (1 / 2 : Rat) * seedWeight ring n i / tot
    else 0

def prepI (ring : Bool) (m : Nat) : Vec :=
  addVec (blockPrep ring m 0 2) (blockPrep ring m 1 3)

def prepII (ring : Bool) (m : Nat) : Vec :=
  addVec (blockPrep ring m 0 3) (blockPrep ring m 1 2)

theorem sumTo_indicator_range (n a m : Nat) (h : a + m ≤ n) (f : Nat → Rat) :
    sumTo n (fun k => if a ≤ k ∧ k < a + m then f k else 0) = sumRange a m f := by
  have hn : n = (a + m) + (n - (a + m)) := by omega
  rw [hn, sumTo_split (a + m) (n - (a + m)), sumTo_split a m]
  have s0 : sumTo a (fun k => if a ≤ k ∧ k < a + m then f k else 0) = 0 :=
    sumTo_zero a _ (fun k hk => by
      have : ¬ (a ≤ k ∧ k < a + m) := by omega
      simp [this])
  have s1 : sumRange a m (fun k => if a ≤ k ∧ k < a + m then f k else 0) = sumRange a m f :=
    sumRange_congr a m _ _ (fun k hlo hhi => by simp [hlo, hhi])
  have s2 : sumRange (a + m) (n - (a + m)) (fun k => if a ≤ k ∧ k < a + m then f k else 0) = 0 :=
    sumRange_zero (a + m) _ _ (fun k hlo _ => by
      have : ¬ (a ≤ k ∧ k < a + m) := by omega
      simp [this])
  rw [s0, s1, s2]
  grind

theorem blockPrep_eq_closed (ring : Bool) (m a b : Nat) (hm : 0 < m)
    (hab : a + 1 ≤ b) (hb4 : b + 1 ≤ 4) (s : Side) (i j : Nat) :
    blockPrep ring m a b s i j =
      if s = Side.E ∧ a * m ≤ j ∧ j < (a + 1) * m ∧ b * m ≤ i ∧ i < (b + 1) * m then
        (if ring then ((2 * i + 1 : Nat) : Rat) / (((2 * b + 1) * m * m : Nat) : Rat)
         else 1 / (m : Rat)) * (1 / ((2 * m : Nat) : Rat))
      else 0 := by
  unfold blockPrep
  have ha_le : a * m + m ≤ 4 * m := by
    have h1 : (a + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega)
    rwa [Nat.add_mul, Nat.one_mul] at h1
  have hb_le : b * m + m ≤ 4 * m := by
    have h1 : (b + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega)
    rwa [Nat.add_mul, Nat.one_mul] at h1
  have ha1 : (a + 1) * m = a * m + m := by rw [Nat.add_mul, Nat.one_mul]
  have hb1 : (b + 1) * m = b * m + m := by rw [Nat.add_mul, Nat.one_mul]
  have hab_m : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m hab
  have htot :
      sumSites (4 * m) (fun s' i' j' =>
        if s' = Side.E ∧ a * m ≤ j' ∧ j' < (a + 1) * m ∧ b * m ≤ i' ∧ i' < (b + 1) * m then
          seedWeight ring (4 * m) i'
        else 0) =
      if ring then (((2 * b + 1) * m * m * m : Nat) : Rat) / ((8 * m : Nat) : Rat)
      else ((m * m : Nat) : Rat) := by
    unfold sumSites
    have hinner : ∀ i', i' < 4 * m →
        sumTo (4 * m) (fun j' =>
          (if j' ≤ i' then
            (if Side.E = Side.E ∧ a * m ≤ j' ∧ j' < (a + 1) * m ∧ b * m ≤ i' ∧ i' < (b + 1) * m then
              seedWeight ring (4 * m) i' else 0)
           else 0) +
          (if i' ≤ j' then
            (if Side.I = Side.E ∧ a * m ≤ j' ∧ j' < (a + 1) * m ∧ b * m ≤ i' ∧ i' < (b + 1) * m then
              seedWeight ring (4 * m) i' else 0)
           else 0)) =
        if b * m ≤ i' ∧ i' < b * m + m then (m : Rat) * seedWeight ring (4 * m) i' else 0 := by
      intro i' _
      have hIE : Side.I ≠ Side.E := by decide
      by_cases hi' : b * m ≤ i' ∧ i' < b * m + m
      · rw [ite_eq_left hi']
        have hcongr : sumTo (4 * m) (fun j' =>
            (if j' ≤ i' then
              (if Side.E = Side.E ∧ a * m ≤ j' ∧ j' < (a + 1) * m ∧ b * m ≤ i' ∧ i' < (b + 1) * m then
                seedWeight ring (4 * m) i' else 0)
             else 0) +
            (if i' ≤ j' then
              (if Side.I = Side.E ∧ a * m ≤ j' ∧ j' < (a + 1) * m ∧ b * m ≤ i' ∧ i' < (b + 1) * m then
                seedWeight ring (4 * m) i' else 0)
             else 0)) =
            sumTo (4 * m) (fun j' =>
              if a * m ≤ j' ∧ j' < a * m + m then seedWeight ring (4 * m) i' else 0) := by
          apply sumTo_congr; intro j' _
          simp only [hIE, false_and, ↓reduceIte, true_and]
          by_cases hj' : a * m ≤ j' ∧ j' < a * m + m
          · have hji : j' ≤ i' := by omega
            have hj1 : j' < (a + 1) * m := by omega
            have hi1 : i' < (b + 1) * m := by omega
            simp [hj', hji, hj1, hi'.1, hi1]
          · have hnot : ¬ (a * m ≤ j' ∧ j' < (a + 1) * m ∧ b * m ≤ i' ∧ i' < (b + 1) * m) := by omega
            by_cases hji : j' ≤ i' <;> simp [hj', hji, hnot]
        rw [hcongr, sumTo_indicator_range (4 * m) (a * m) m ha_le]
        unfold sumRange
        exact sumTo_const m _ _ (fun _ _ => rfl)
      · rw [ite_eq_right hi']
        apply sumTo_zero; intro j' _
        have hnot : ¬ (b * m ≤ i' ∧ i' < (b + 1) * m) := by omega
        by_cases hji : j' ≤ i' <;> by_cases hij : i' ≤ j' <;> simp [hIE, hji, hij, hnot]
    rw [sumTo_congr (4 * m) _ _ hinner,
        sumTo_indicator_range (4 * m) (b * m) m hb_le,
        sumRange_mul]
    cases ring
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcongr : sumRange (b * m) m (seedWeight false (4 * m)) =
          sumRange (b * m) m (fun _ => (1 : Rat)) :=
        sumRange_congr _ _ _ _ (fun _ _ _ => by simp [seedWeight])
      rw [hcongr]
      unfold sumRange
      rw [sumTo_const m _ 1 (fun _ _ => rfl)]
      push_cast; grind
    · simp only [↓reduceIte]
      have hcongr : sumRange (b * m) m (seedWeight true (4 * m)) =
          sumRange (b * m) m (fun i' => (1 / ((8 * m : Nat) : Rat)) * ((2 * i' + 1 : Nat) : Rat)) :=
        sumRange_congr _ _ _ _ (fun i' _ _ => by
          unfold seedWeight
          have h8 : 2 * (4 * m) = 8 * m := by omega
          simp only [↓reduceIte, h8]; grind)
      rw [hcongr, sumRange_mul, sumRange_odd]
      have h2b1 : m * (2 * (b * m) + m) = (2 * b + 1) * m * m := by grind
      rw [h2b1]
      have h8m : ((8 * m : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 8 * m ≠ 0)
      push_cast
      grind
  rw [htot]
  split
  · cases ring
    · simp only [seedWeight]
      have hm0 : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      push_cast
      grind
    · simp only [seedWeight, ↓reduceIte]
      have h8 : 2 * (4 * m) = 8 * m := by omega
      rw [h8]
      have hm0 : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      have hb0 : ((2 * b + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * b + 1 ≠ 0)
      push_cast
      have d1 : (2 * (b : Rat) + 1) * (m : Rat) * (m : Rat) * (m : Rat) ≠ 0 := by grind
      have d2 : 8 * (m : Rat) ≠ 0 := by grind
      have hdiv : (((2 * (i : Rat) + 1) / (8 * (m : Rat))) /
          (((2 * (b : Rat) + 1) * (m : Rat) * (m : Rat) * (m : Rat)) / (8 * (m : Rat)))) =
          (2 * (i : Rat) + 1) / ((2 * (b : Rat) + 1) * (m : Rat) * (m : Rat) * (m : Rat)) := by
        have h1 : ((2 * (b : Rat) + 1) * (m : Rat) * (m : Rat) * (m : Rat) / (8 * (m : Rat))) * (8 * (m : Rat)) =
            (2 * (b : Rat) + 1) * (m : Rat) * (m : Rat) * (m : Rat) := by grind
        have h2 : ((2 * (i : Rat) + 1) / (8 * (m : Rat))) * (8 * (m : Rat)) = 2 * (i : Rat) + 1 := by grind
        grind
      have hlhs : (1 / 2 : Rat) * ((2 * (i : Rat) + 1) / (8 * (m : Rat))) /
          (((2 * (b : Rat) + 1) * (m : Rat) * (m : Rat) * (m : Rat)) / (8 * (m : Rat))) =
          (1 / 2 : Rat) * (((2 * (i : Rat) + 1) / (8 * (m : Rat))) /
          (((2 * (b : Rat) + 1) * (m : Rat) * (m : Rat) * (m : Rat)) / (8 * (m : Rat)))) := by grind
      rw [hlhs, hdiv]
      grind
  · rfl

/-- **Definitional preparation identity (`δ = u_I − u_II` for every `m ≥ 1`):**
the closed-form tensor product `delta ring m` is literally equal to the difference of the
two block-normalized arena preparations `subVec (prepI ring m) (prepII ring m)`. -/
theorem delta_eq_prepI_sub_prepII (ring : Bool) (m : Nat) (hm : 0 < m) :
    delta ring m = subVec (prepI ring m) (prepII ring m) := by
  funext s i j
  unfold subVec prepI prepII addVec
  rw [blockPrep_eq_closed ring m 0 2 hm (by decide) (by decide) s i j,
      blockPrep_eq_closed ring m 1 3 hm (by decide) (by decide) s i j,
      blockPrep_eq_closed ring m 0 3 hm (by decide) (by decide) s i j,
      blockPrep_eq_closed ring m 1 2 hm (by decide) (by decide) s i j]
  cases s with
  | I =>
    have hIE : Side.I ≠ Side.E := by decide
    simp [delta, hIE]
  | E =>
    unfold delta rho tau
    have h0m : 0 * m = 0 := Nat.zero_mul m
    have h1m : 1 * m = m := Nat.one_mul m
    have h11m : (1 + 1) * m = 2 * m := by omega
    have h21m : (2 + 1) * m = 3 * m := by omega
    have h31m : (3 + 1) * m = 4 * m := by omega
    have h221 : 2 * 2 + 1 = 5 := rfl
    have h231 : 2 * 3 + 1 = 7 := rfl
    simp only [true_and, h0m, h1m, h11m, h21m, h31m, h221, h231, Nat.zero_le]
    by_cases hj1 : j < m
    · have hj2 : j < 2 * m := by omega
      have hnj1 : ¬ (m ≤ j) := by omega
      simp only [hj1, hnj1, false_and, ↓reduceIte]
      by_cases hi2 : 2 * m ≤ i ∧ i < 3 * m
      · have hni3 : ¬ (3 * m ≤ i ∧ i < 4 * m) := by omega
        simp only [hi2, hni3, and_false, and_true, ↓reduceIte]
        cases ring <;> simp <;> grind
      · by_cases hi3 : 3 * m ≤ i ∧ i < 4 * m
        · simp only [hi2, hi3, and_false, and_true, ↓reduceIte]
          cases ring <;> simp <;> grind
        · simp only [hi2, hi3, and_false, ↓reduceIte]; grind
    · by_cases hj2 : j < 2 * m
      · have hmj : m ≤ j := by omega
        simp only [hj1, hj2, hmj, false_and, true_and, ↓reduceIte]
        by_cases hi2 : 2 * m ≤ i ∧ i < 3 * m
        · have hni3 : ¬ (3 * m ≤ i ∧ i < 4 * m) := by omega
          simp only [hi2, hni3, ↓reduceIte]
          cases ring <;> simp <;> grind
        · by_cases hi3 : 3 * m ≤ i ∧ i < 4 * m
          · simp only [hi2, hi3, ↓reduceIte]
            cases ring <;> simp <;> grind
          · simp only [hi2, hi3, ↓reduceIte]; grind
      · simp only [hj1, hj2, false_and, and_false, ↓reduceIte]; grind

theorem sumTo_rho_zero (ring : Bool) (m : Nat) (hm : 0 < m) :
    sumTo (4 * m) (rho ring m) = 0 := by
  have h4 : 4 * m = (2 * m + m) + m := by omega
  rw [h4, sumTo_split (2 * m + m) m, sumTo_split (2 * m) m]
  have s0 : sumTo (2 * m) (rho ring m) = 0 :=
    sumTo_zero _ _ (fun i hi => by
      unfold rho
      have h1 : ¬ (2 * m ≤ i ∧ i < 3 * m) := by omega
      have h2 : ¬ (3 * m ≤ i ∧ i < 4 * m) := by omega
      simp [h1, h2])
  have s2 : sumRange (2 * m) m (rho ring m) = 1 := by
    cases ring
    · have hcongr : sumRange (2 * m) m (rho false m) = sumRange (2 * m) m (fun _ => 1 / (m : Rat)) :=
        sumRange_congr _ _ _ _ (fun i hlo hhi => by
          unfold rho
          have c1 : 2 * m ≤ i ∧ i < 3 * m := by omega
          simp [c1])
      rw [hcongr]
      unfold sumRange
      rw [sumTo_const m _ (1 / (m : Rat)) (fun _ _ => rfl)]
      have hm0 : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      grind
    · have hcongr : sumRange (2 * m) m (rho true m) =
          sumRange (2 * m) m (fun i => (1 / ((5 * m * m : Nat) : Rat)) * ((2 * i + 1 : Nat) : Rat)) :=
        sumRange_congr _ _ _ _ (fun i hlo hhi => by
          unfold rho
          have c1 : 2 * m ≤ i ∧ i < 3 * m := by omega
          simp [c1]; grind)
      rw [hcongr, sumRange_mul, sumRange_odd]
      have h5 : m * (2 * (2 * m) + m) = 5 * m * m := by grind
      rw [h5]
      have hm5 : ((5 * m * m : Nat) : Rat) ≠ 0 :=
        by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) hm) hm)
      grind
  have s3 : sumRange (2 * m + m) m (rho ring m) = -1 := by
    cases ring
    · have hcongr : sumRange (2 * m + m) m (rho false m) =
          sumRange (2 * m + m) m (fun _ => - (1 / (m : Rat))) :=
        sumRange_congr _ _ _ _ (fun i hlo hhi => by
          unfold rho
          have c1 : ¬ (2 * m ≤ i ∧ i < 3 * m) := by omega
          have c2 : 3 * m ≤ i ∧ i < 4 * m := by omega
          simp [c1, c2])
      rw [hcongr]
      unfold sumRange
      rw [sumTo_const m _ (- (1 / (m : Rat))) (fun _ _ => rfl)]
      have hm0 : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      grind
    · have hcongr : sumRange (2 * m + m) m (rho true m) =
          sumRange (2 * m + m) m (fun i => (- (1 / ((7 * m * m : Nat) : Rat))) * ((2 * i + 1 : Nat) : Rat)) :=
        sumRange_congr _ _ _ _ (fun i hlo hhi => by
          unfold rho
          have c1 : ¬ (2 * m ≤ i ∧ i < 3 * m) := by omega
          have c2 : 3 * m ≤ i ∧ i < 4 * m := by omega
          simp [c1, c2]; grind)
      rw [hcongr, sumRange_mul, sumRange_odd]
      have h7 : m * (2 * (2 * m + m) + m) = 7 * m * m := by grind
      rw [h7]
      have hm7 : ((7 * m * m : Nat) : Rat) ≠ 0 :=
        by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) hm) hm)
      grind
  rw [s0, s2, s3]
  grind

theorem sumTo_tau_zero (m : Nat) :
    sumTo (4 * m) (tau m) = 0 := by
  have h4 : 4 * m = (m + m) + 2 * m := by omega
  rw [h4, sumTo_split (m + m) (2 * m), sumTo_split m m]
  have s2 : sumRange (m + m) (2 * m) (tau m) = 0 :=
    sumRange_zero _ _ _ (fun j hlo _ => by
      unfold tau
      have c1 : ¬ j < m := by omega
      have c2 : ¬ j < 2 * m := by omega
      simp [c1, c2])
  have s0 : sumTo m (tau m) + sumRange m m (tau m) = 0 := by
    unfold sumRange
    rw [← sumTo_add_eq]
    apply sumTo_zero; intro j hj
    unfold tau
    have c1 : ¬ (m + j < m) := by omega
    have c2 : m + j < 2 * m := by omega
    simp only [hj, c1, c2, ↓reduceIte]
    grind
  rw [s2, s0]
  grind

theorem sumTo_j_tau (m : Nat) (hm : 0 < m) :
    sumTo (4 * m) (fun j => (j : Rat) * tau m j) = - ((m : Rat) / 2) := by
  have h4 : 4 * m = (m + m) + 2 * m := by omega
  rw [h4, sumTo_split (m + m) (2 * m), sumTo_split m m]
  have s2 : sumRange (m + m) (2 * m) (fun j => (j : Rat) * tau m j) = 0 :=
    sumRange_zero _ _ _ (fun j hlo _ => by
      unfold tau
      have c1 : ¬ j < m := by omega
      have c2 : ¬ j < 2 * m := by omega
      simp [c1, c2])
  rw [s2]
  unfold sumRange
  rw [rat_add_zero, ← sumTo_add_eq]
  rw [sumTo_const m _ (- (1 / 2 : Rat)) (fun j hj => by
    unfold tau
    have c1 : ¬ (m + j < m) := by omega
    have c2 : m + j < 2 * m := by omega
    simp only [hj, c1, c2, ↓reduceIte]
    have h2m : ((2 * m : Nat) : Rat) = 2 * (m : Rat) := by push_cast; grind
    have hm0 : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hadd : ((m + j : Nat) : Rat) = (m : Rat) + (j : Rat) := by push_cast; grind
    rw [h2m, hadd]
    grind)]
  grind

/-- **`δ` is neither mirror-even nor mirror-odd:** for every `m ≥ 1`, both `P_+ δ ≠ 0` and
`P_− δ ≠ 0` (witnessed at `(E, 2m, 0)`, whose partner `(I, 0, 2m)` carries `0` in `δ`). -/
theorem delta_not_odd (ring : Bool) (m : Nat) (hm : 0 < m) :
    evenPart (delta ring m) Side.E (2 * m) 0 ≠ 0 ∧
      oddPart (delta ring m) Side.E (2 * m) 0 ≠ 0 := by
  have hd : delta ring m Side.E (2 * m) 0 ≠ 0 := by
    unfold delta rho tau
    have c1 : 2 * m ≤ 2 * m ∧ 2 * m < 3 * m := by omega
    simp only [c1, hm, ↓reduceIte]
    cases ring
    · have hm0 : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      have h2m : ((2 * m : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
      grind
    · have hnum : ((2 * (2 * m) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (2 * m) + 1 ≠ 0)
      have h5 : ((5 * m * m : Nat) : Rat) ≠ 0 :=
        by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) hm) hm)
      have h2m : ((2 * m : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
      grind
  have hp : delta ring m Side.I 0 (2 * m) = 0 := rfl
  constructor
  · unfold evenPart; simp [Side.flip, hp]; grind
  · unfold oddPart; simp [Side.flip, hp]; grind

theorem delta_diag_zero (ring : Bool) (m : Nat) (s : Side) (i : Nat) :
    delta ring m s i i = 0 := by
  cases s with
  | I => rfl
  | E =>
    unfold delta rho tau
    by_cases h1 : i < 2 * m
    · have c1 : ¬ (2 * m ≤ i ∧ i < 3 * m) := by omega
      have c2 : ¬ (3 * m ≤ i ∧ i < 4 * m) := by omega
      simp [c1, c2]
    · have c1 : ¬ i < m := by omega
      have c2 : ¬ i < 2 * m := by omega
      simp [c1, c2]

theorem margI_delta_zero (ring : Bool) (m : Nat) (i : Nat) :
    margI (4 * m) (delta ring m) i = 0 := by
  unfold margI
  split
  · next hi =>
    by_cases hlo : 2 * m ≤ i
    · apply Eq.trans (b := sumTo (4 * m) (fun j => rho ring m i * tau m j))
      · apply sumTo_congr; intro j _
        by_cases hji : j ≤ i
        · simp [delta, hji]
        · have hj2 : ¬ j < 2 * m := by omega
          have hj1 : ¬ j < m := by omega
          simp [delta, tau, hji, hj1, hj2]
      · rw [sumTo_mul, sumTo_tau_zero]
        grind
    · apply sumTo_zero; intro j _
      have c1 : ¬ (2 * m ≤ i ∧ i < 3 * m) := by omega
      have c2 : ¬ (3 * m ≤ i ∧ i < 4 * m) := by omega
      simp [delta, rho, c1, c2]
  · rfl

theorem margJ_delta_zero (ring : Bool) (m : Nat) (hm : 0 < m) (j : Nat) :
    margJ (4 * m) (delta ring m) j = 0 := by
  unfold margJ
  split
  · next hj =>
    by_cases hhi : j < 2 * m
    · apply Eq.trans (b := sumTo (4 * m) (fun i => tau m j * rho ring m i))
      · apply sumTo_congr; intro i _
        by_cases hji : j ≤ i
        · simp [delta, hji]; grind
        · have c1 : ¬ (2 * m ≤ i ∧ i < 3 * m) := by omega
          have c2 : ¬ (3 * m ≤ i ∧ i < 4 * m) := by omega
          simp [delta, rho, hji, c1, c2]
      · rw [sumTo_mul, sumTo_rho_zero ring m hm]
        grind
    · apply sumTo_zero; intro i _
      have c1 : ¬ j < m := by omega
      simp [delta, tau, c1, hhi]
  · rfl

/-- **Order `0` vanishes (`R_fine δ = 0` for all `m ≥ 1`).** -/
theorem finePooled_delta_zero (ring : Bool) (m : Nat) (hm : 0 < m) (k : Nat) :
    finePooled (4 * m) (delta ring m) k = 0 := by
  simp [finePooled, margI_delta_zero, margJ_delta_zero ring m hm]

theorem Df_delta_zero (ring : Bool) (m : Nat) (k : Nat) :
    Df ring (4 * m) (delta ring m) k = 0 := by
  unfold Df
  split
  · apply sumSites_zero; intro s i j _
    by_cases hij : i = j
    · subst hij; rw [delta_diag_zero]; grind
    · have hbeq : (i == j) = false := beq_false_of_ne hij
      simp [colDf, hbeq]
  · rfl

/-- **Order `1` vanishes (`R_fine L(g) δ = 0` for all `m ≥ 1` and all `g : Rat`).** -/
theorem finePooled_Lg_delta_zero (ring : Bool) (m : Nat) (hm : 0 < m) (g : Rat) (k : Nat) :
    finePooled (4 * m) (Lg ring (4 * m) g (delta ring m)) k = 0 := by
  unfold Lg
  rw [finePooled_add, finePooled_scale, finePooled_L1_zero, finePooled_L0_decomp, Df_delta_zero]
  unfold Af
  rw [K1D_zero_of_zero ring (4 * m) _ (fun c _ => margI_delta_zero ring m c),
      K1D_zero_of_zero false (4 * m) _ (fun c _ => margJ_delta_zero ring m hm c)]
  grind

/-- **Proposition P2 (`RIGOR.md`, all `n = 4m ≥ 4`, all `g : Rat`):** both second-order even-carrier
paths `R_fine L_ee(g)² δ_+ = 0` and `R_fine L_ee(g) L_eo(g) δ_− = 0` vanish identically on
`Cone3D(4m)` for every `m ≥ 1`, every `g : Rat`, and every fine bin `k`. -/
theorem P2_even_carrier_vanishes (m : Nat) (hm : 0 < m) (g : Rat) (k : Nat) :
    finePooled (4 * m) (Lee (4 * m) g (Lee (4 * m) g (evenPart (delta true m)))) k = 0 ∧
      finePooled (4 * m)
        (Lee (4 * m) g (evenPart (Lg true (4 * m) g (oddPart (delta true m))))) k = 0 := by
  have h_ev : ∀ c, c < 4 * m →
      finePooled (4 * m) (Lee (4 * m) g (evenPart (delta true m))) c = 0 := by
    intro c _
    rw [P2_cone_even_autonomous]
    have hz : ∀ r, r < 4 * m → finePooled (4 * m) (evenPart (evenPart (delta true m))) r = 0 := by
      intro r _
      rw [finePooled_evenPart, finePooled_evenPart]
      exact finePooled_delta_zero true m hm r
    rw [K1D_zero_of_zero true (4 * m) _ hz, K1D_zero_of_zero false (4 * m) _ hz]
    grind
  have h_od : ∀ c, c < 4 * m →
      finePooled (4 * m) (evenPart (Lg true (4 * m) g (oddPart (delta true m)))) c = 0 := by
    intro c hc
    rw [finePooled_evenPart]
    have hsplit : Lg true (4 * m) g (delta true m) =
        addVec (Lg true (4 * m) g (evenPart (delta true m)))
               (Lg true (4 * m) g (oddPart (delta true m))) := by
      have hsum : delta true m = addVec (evenPart (delta true m)) (oddPart (delta true m)) := by
        funext s i j; exact (even_add_odd (delta true m) s i j).symm
      conv => lhs; rw [hsum]
      unfold Lg L0 L1
      rw [applyCols_add, applyCols_add]
      funext s i j; simp [addVec, scaleVec]; grind
    have htot := finePooled_Lg_delta_zero true m hm g c
    rw [hsplit, finePooled_add] at htot
    have hev1 : finePooled (4 * m) (Lg true (4 * m) g (evenPart (delta true m))) c = 0 := by
      have := h_ev c hc
      unfold Lee at this
      rwa [finePooled_evenPart, evenPart_idem] at this
    grind
  constructor
  · rw [P2_cone_even_autonomous]
    have hz : ∀ r, r < 4 * m →
        finePooled (4 * m) (evenPart (Lee (4 * m) g (evenPart (delta true m)))) r = 0 := by
      intro r hr; rw [finePooled_evenPart]; exact h_ev r hr
    rw [K1D_zero_of_zero true (4 * m) _ hz, K1D_zero_of_zero false (4 * m) _ hz]
    grind
  · rw [P2_cone_even_autonomous]
    have hz : ∀ r, r < 4 * m →
        finePooled (4 * m)
          (evenPart (evenPart (Lg true (4 * m) g (oddPart (delta true m))))) r = 0 := by
      intro r hr; rw [finePooled_evenPart]; exact h_od r hr
    rw [K1D_zero_of_zero true (4 * m) _ hz, K1D_zero_of_zero false (4 * m) _ hz]
    grind

/-! ## 7. Proposition **P1**: closed-form `S₀ = Q₄ L₀² δ` and `r₁ = Q₄ L₀ L₁ δ` for all `n = 4m`, `g` -/

/-- Because `δ` is strictly off-diagonal (`i ≥ 2m > j`) with `margI δ = 0` and `margJ δ = 0`,
both marginals of `L₀ δ` vanish (`margI (L₀ δ) = K_rad (margI δ) = 0`, `margJ (L₀ δ) = K_ax (margJ δ) = 0`),
so `A_f (L₀ δ) = 0` identically for every `m ≥ 1`. -/
theorem margI_colL0_offDiag (ring : Bool) (n : Nat) (i j : Nat) (hji : j < i) (hi : i < n)
    (r : Nat) (hr : r < n) :
    margI n (colL0 ring n Side.E i j) r = colK1D ring n i r := by
  have hj : j < n := Nat.lt_trans hji hi
  have hneq : i ≠ j := by omega
  have hle1 : j + 1 ≤ i := by omega
  have hi_pos : 0 < i := by omega
  unfold colL0
  simp only [hneq, ↓reduceIte, hji, hle1, margI_add]
  have m_vert1 : margI n (dipole Side.E i j Side.E i (j + 1) 1) r = 0 := by
    unfold dipole margI
    simp only [hr, ↓reduceIte]
    by_cases hri : r = i
    · subst hri
      have hsplit : sumTo n (fun c =>
          (if c ≤ r then addVec (scaleVec 1 (unitVec Side.E r (j + 1))) (scaleVec (-1) (unitVec Side.E r j)) Side.E r c else 0) +
          (if r ≤ c then addVec (scaleVec 1 (unitVec Side.E r (j + 1))) (scaleVec (-1) (unitVec Side.E r j)) Side.I r c else 0)) =
          sumTo n (fun c => if c = j + 1 then (1 : Rat) else 0) -
          sumTo n (fun c => if c = j then (1 : Rat) else 0) := by
        rw [← sumTo_sub_eq]
        apply sumTo_congr; intro c _
        simp only [addVec, scaleVec, unitVec]
        by_cases hcr : c ≤ r <;> by_cases e1 : c = j + 1 <;> by_cases e2 : c = j <;>
          (try omega) <;> simp [hcr, e1, e2] <;> grind
      rw [hsplit,
          sumTo_single n (j + 1) _ (by omega) (fun c _ hne => by simp [hne]),
          sumTo_single n j _ hj (fun c _ hne => by simp [hne])]
      simp
    · apply sumTo_zero; intro c _
      simp [addVec, scaleVec, unitVec, hri]
  have m_vert2 : margI n (if 0 < j then dipole Side.E i j Side.E i (j - 1) 1 else zeroVec) r = 0 := by
    by_cases hj0 : 0 < j
    · simp only [hj0, ↓reduceIte]
      unfold dipole margI
      simp only [hr, ↓reduceIte]
      by_cases hri : r = i
      · subst hri
        have hsplit : sumTo n (fun c =>
            (if c ≤ r then addVec (scaleVec 1 (unitVec Side.E r (j - 1))) (scaleVec (-1) (unitVec Side.E r j)) Side.E r c else 0) +
            (if r ≤ c then addVec (scaleVec 1 (unitVec Side.E r (j - 1))) (scaleVec (-1) (unitVec Side.E r j)) Side.I r c else 0)) =
            sumTo n (fun c => if c = j - 1 then (1 : Rat) else 0) -
            sumTo n (fun c => if c = j then (1 : Rat) else 0) := by
          rw [← sumTo_sub_eq]
          apply sumTo_congr; intro c _
          simp only [addVec, scaleVec, unitVec]
          by_cases hcr : c ≤ r <;> by_cases e1 : c = j - 1 <;> by_cases e2 : c = j <;>
            (try omega) <;> simp [hcr, e1, e2] <;> grind
        rw [hsplit,
            sumTo_single n (j - 1) _ (by omega) (fun c _ hne => by simp [hne]),
            sumTo_single n j _ hj (fun c _ hne => by simp [hne])]
        simp
      · apply sumTo_zero; intro c _
        simp [addVec, scaleVec, unitVec, hri]
    · simp only [hj0, ↓reduceIte, margI, hr]
      apply sumTo_zero; intro c _; simp [zeroVec]
  have m_rad1 : margI n (if i + 1 < n then dipole Side.E i j Side.E (i + 1) j (1 * radUp ring i) else zeroVec) r =
      if i + 1 < n then radUp ring i * ((if i + 1 = r then 1 else 0) - (if i = r then 1 else 0)) else 0 := by
    by_cases hi1 : i + 1 < n
    · simp only [hi1, ↓reduceIte]
      unfold dipole margI
      simp only [hr, ↓reduceIte]
      rw [sumTo_single n j _ hj (fun c _ hne => by
        simp only [addVec, scaleVec, unitVec]
        have hne' : j ≠ c := fun h => hne h.symm
        simp [hne])]
      simp only [addVec, scaleVec, unitVec]
      by_cases jr : j ≤ r <;> by_cases e1 : r = i + 1 <;> by_cases e2 : r = i <;>
        (try omega) <;> simp [jr, e1, e2] <;>
        (try (have : ¬ (i + 1 = r) := by omega; have : ¬ (i = r) := by omega; simp [*])) <;> grind
    · simp only [hi1, ↓reduceIte, margI, hr]
      apply sumTo_zero; intro c _; simp [zeroVec]
  have m_rad2 : margI n (dipole Side.E i j Side.E (i - 1) j (1 * radDn ring i)) r =
      radDn ring i * ((if i - 1 = r then 1 else 0) - (if i = r then 1 else 0)) := by
    unfold dipole margI
    simp only [hr, ↓reduceIte]
    rw [sumTo_single n j _ hj (fun c _ hne => by
      simp [addVec, scaleVec, unitVec, hne])]
    simp only [addVec, scaleVec, unitVec]
    by_cases jr : j ≤ r <;> by_cases e1 : r = i - 1 <;> by_cases e2 : r = i <;>
      (try omega) <;> simp [jr, e1, e2] <;>
      (try (have : ¬ (i - 1 = r) := by omega; have : ¬ (i = r) := by omega; simp [*])) <;> grind
  rw [m_rad1, m_rad2, m_vert1, m_vert2]
  unfold colK1D
  simp only [hi_pos, ↓reduceIte]
  grind

theorem margJ_colL0_offDiag (ring : Bool) (n : Nat) (i j : Nat) (hji : j < i) (hi : i < n)
    (c : Nat) (hc : c < n) :
    margJ n (colL0 ring n Side.E i j) c = colK1D false n j c := by
  have hj : j < n := Nat.lt_trans hji hi
  have hneq : i ≠ j := by omega
  have hle1 : j + 1 ≤ i := by omega
  have hj1_lt : j + 1 < n := by omega
  unfold colL0
  simp only [hneq, ↓reduceIte, hji, hle1, margJ_add]
  have m_rad1 : margJ n (if i + 1 < n then dipole Side.E i j Side.E (i + 1) j (1 * radUp ring i) else zeroVec) c = 0 := by
    by_cases hi1 : i + 1 < n
    · simp only [hi1, ↓reduceIte]
      unfold dipole margJ
      simp only [hc, ↓reduceIte]
      by_cases hcj : c = j
      · subst hcj
        have hsplit : sumTo n (fun r =>
            (if c ≤ r then addVec (scaleVec (1 * radUp ring i) (unitVec Side.E (i + 1) c))
                                  (scaleVec (-(1 * radUp ring i)) (unitVec Side.E i c)) Side.E r c else 0) +
            (if r ≤ c then addVec (scaleVec (1 * radUp ring i) (unitVec Side.E (i + 1) c))
                                  (scaleVec (-(1 * radUp ring i)) (unitVec Side.E i c)) Side.I r c else 0)) =
            sumTo n (fun r => if r = i + 1 then radUp ring i else 0) -
            sumTo n (fun r => if r = i then radUp ring i else 0) := by
          rw [← sumTo_sub_eq]
          apply sumTo_congr; intro r _
          simp only [addVec, scaleVec, unitVec]
          by_cases hcr : c ≤ r <;> by_cases e1 : r = i + 1 <;> by_cases e2 : r = i <;>
            (try omega) <;> simp [hcr, e1, e2] <;> grind
        rw [hsplit,
            sumTo_single n (i + 1) _ hi1 (fun r _ hne => by simp [hne]),
            sumTo_single n i _ hi (fun r _ hne => by simp [hne])]
        simp
      · apply sumTo_zero; intro r _
        simp [addVec, scaleVec, unitVec, hcj]
    · simp only [hi1, ↓reduceIte, margJ, hc]
      apply sumTo_zero; intro r _; simp [zeroVec]
  have m_rad2 : margJ n (dipole Side.E i j Side.E (i - 1) j (1 * radDn ring i)) c = 0 := by
    unfold dipole margJ
    simp only [hc, ↓reduceIte]
    by_cases hcj : c = j
    · subst hcj
      have hsplit : sumTo n (fun r =>
          (if c ≤ r then addVec (scaleVec (1 * radDn ring i) (unitVec Side.E (i - 1) c))
                                (scaleVec (-(1 * radDn ring i)) (unitVec Side.E i c)) Side.E r c else 0) +
          (if r ≤ c then addVec (scaleVec (1 * radDn ring i) (unitVec Side.E (i - 1) c))
                                (scaleVec (-(1 * radDn ring i)) (unitVec Side.E i c)) Side.I r c else 0)) =
          sumTo n (fun r => if r = i - 1 then radDn ring i else 0) -
          sumTo n (fun r => if r = i then radDn ring i else 0) := by
        rw [← sumTo_sub_eq]
        apply sumTo_congr; intro r _
        simp only [addVec, scaleVec, unitVec]
        by_cases hcr : c ≤ r <;> by_cases e1 : r = i - 1 <;> by_cases e2 : r = i <;>
          (try omega) <;> simp [hcr, e1, e2] <;> grind
      rw [hsplit,
          sumTo_single n (i - 1) _ (by omega) (fun r _ hne => by simp [hne]),
          sumTo_single n i _ hi (fun r _ hne => by simp [hne])]
      simp
    · apply sumTo_zero; intro r _
      simp [addVec, scaleVec, unitVec, hcj]
  have m_vert1 : margJ n (dipole Side.E i j Side.E i (j + 1) 1) c =
      (if j + 1 = c then 1 else 0) - (if j = c then 1 else 0) := by
    unfold dipole margJ
    simp only [hc, ↓reduceIte]
    rw [sumTo_single n i _ hi (fun r _ hne => by simp [addVec, scaleVec, unitVec, hne])]
    simp only [addVec, scaleVec, unitVec]
    by_cases ci : c ≤ i <;> by_cases e1 : c = j + 1 <;> by_cases e2 : c = j <;>
      (try omega) <;> simp [ci, e1, e2] <;>
      (try (have : ¬ (j + 1 = c) := by omega; have : ¬ (j = c) := by omega; simp [*])) <;> grind
  have m_vert2 : margJ n (if 0 < j then dipole Side.E i j Side.E i (j - 1) 1 else zeroVec) c =
      if 0 < j then ((if j - 1 = c then 1 else 0) - (if j = c then 1 else 0)) else 0 := by
    by_cases hj0 : 0 < j
    · simp only [hj0, ↓reduceIte]
      unfold dipole margJ
      simp only [hc, ↓reduceIte]
      rw [sumTo_single n i _ hi (fun r _ hne => by simp [addVec, scaleVec, unitVec, hne])]
      simp only [addVec, scaleVec, unitVec]
      by_cases ci : c ≤ i <;> by_cases e1 : c = j - 1 <;> by_cases e2 : c = j <;>
        (try omega) <;> simp [ci, e1, e2] <;>
        (try (have : ¬ (j - 1 = c) := by omega; have : ¬ (j = c) := by omega; simp [*])) <;> grind
    · simp only [hj0, ↓reduceIte, margJ, hc]
      apply sumTo_zero; intro r _; simp [zeroVec]
  rw [m_rad1, m_rad2, m_vert1, m_vert2]
  unfold colK1D
  simp only [hj1_lt, ↓reduceIte, radUp, radDn]
  grind

theorem Af_L0_delta_zero (m : Nat) (hm : 0 < m) (k : Nat) :
    Af true (4 * m) (L0 true (4 * m) (delta true m)) k = 0 := by
  have hmI : ∀ r, r < 4 * m → margI (4 * m) (L0 true (4 * m) (delta true m)) r = 0 := by
    intro r hr
    unfold L0
    rw [margI_applyCols (4 * m) _ _ r hr]
    apply Eq.trans (b := sumSites (4 * m) (fun s i j => delta true m s i j * colK1D true (4 * m) i r))
    · apply sumSites_congr; intro s i j hs
      cases s with
      | I => simp [delta]
      | E =>
        by_cases hlt : j < i
        · rw [margI_colL0_offDiag true (4 * m) i j hlt hs.2 r hr]
        · have hji : j ≤ i := hs.1
          have heq : i = j := by omega
          subst heq; rw [delta_diag_zero]; grind
    · unfold sumSites
      apply Eq.trans (b := sumTo (4 * m) (fun i => margI (4 * m) (delta true m) i * colK1D true (4 * m) i r))
      · apply sumTo_congr; intro i hi
        unfold margI; simp only [hi, ↓reduceIte]
        apply Eq.trans (b := sumTo (4 * m) (fun j => colK1D true (4 * m) i r *
            ((if j ≤ i then delta true m Side.E i j else 0) + (if i ≤ j then delta true m Side.I i j else 0))))
        · apply sumTo_congr; intro j _; split <;> split <;> grind
        · rw [sumTo_mul]; grind
      · apply sumTo_zero; intro i _; rw [margI_delta_zero]; grind
  have hmJ : ∀ c, c < 4 * m → margJ (4 * m) (L0 true (4 * m) (delta true m)) c = 0 := by
    intro c hc
    unfold L0
    rw [margJ_applyCols (4 * m) _ _ c hc]
    apply Eq.trans (b := sumSites (4 * m) (fun s i j => delta true m s i j * colK1D false (4 * m) j c))
    · apply sumSites_congr; intro s i j hs
      cases s with
      | I => simp [delta]
      | E =>
        by_cases hlt : j < i
        · rw [margJ_colL0_offDiag true (4 * m) i j hlt hs.2 c hc]
        · have hji : j ≤ i := hs.1
          have heq : i = j := by omega
          subst heq; rw [delta_diag_zero]; grind
    · unfold sumSites
      rw [sumTo_comm]
      apply Eq.trans (b := sumTo (4 * m) (fun j => margJ (4 * m) (delta true m) j * colK1D false (4 * m) j c))
      · apply sumTo_congr; intro j hj
        unfold margJ; simp only [hj, ↓reduceIte]
        apply Eq.trans (b := sumTo (4 * m) (fun i => colK1D false (4 * m) j c *
            ((if j ≤ i then delta true m Side.E i j else 0) + (if i ≤ j then delta true m Side.I i j else 0))))
        · apply sumTo_congr; intro i _; split <;> split <;> grind
        · rw [sumTo_mul]; grind
      · apply sumTo_zero; intro j _; rw [margJ_delta_zero true m hm]; grind
  unfold Af
  rw [K1D_zero_of_zero true (4 * m) _ hmI, K1D_zero_of_zero false (4 * m) _ hmJ]
  grind

/-- Diagonal values of `L₀ δ` on `Cone3D(4m)`: ZERO on `I` everywhere, and on `E` nonzero ONLY at
the two mid-grid boundary sites `i = 2m − 1` (`−2/(5m²)`) and `i = 2m` (`−(4m + 1)/(10m³)`). -/
theorem L0_delta_diag (m : Nat) (hm : 0 < m) (s : Side) (k : Nat) (hk : k < 4 * m) :
    L0 true (4 * m) (delta true m) s k k =
      match s with
      | Side.I => 0
      | Side.E =>
        if k = 2 * m - 1 then - (2 / ((5 * m * m : Nat) : Rat))
        else if k = 2 * m then - (((4 * m + 1 : Nat) : Rat) / ((10 * m * m * m : Nat) : Rat))
        else 0 := by
  unfold L0 applyCols
  cases s with
  | I =>
    apply sumSites_zero; intro s₀ i j _
    cases s₀ with
    | I => simp [delta]
    | E =>
      -- colL0 on E only populates Side.E!
      have hIE : Side.I ≠ Side.E := by decide
      unfold colL0 dipole addVec scaleVec unitVec zeroVec
      dsimp only
      split <;> split <;> split <;> split <;> simp [hIE]
  | E =>
    -- Every valid site except (E, 2m, 2m - 1) contributes 0 to (E, k, k)!
    have hsingle : sumSites (4 * m) (fun s₀ i j =>
          delta true m s₀ i j * colL0 true (4 * m) s₀ i j Side.E k k) =
        delta true m Side.E (2 * m) (2 * m - 1) *
          colL0 true (4 * m) Side.E (2 * m) (2 * m - 1) Side.E k k := by
      unfold sumSites
      rw [sumTo_single (4 * m) (2 * m) _ (by omega) (fun i hi hne => by
        apply sumTo_zero; intro j hj
        simp only [delta]
        by_cases hji : j ≤ i
        · simp only [hji, ↓reduceIte]
          by_cases hsupp : 2 * m ≤ i ∧ j < 2 * m
          · have hgap : j + 2 ≤ i := by omega
            have hneq_ij : i ≠ j := by omega
            have hji_lt : j < i := by omega
            have hle1 : j + 1 ≤ i := by omega
            unfold colL0
            have n1 : ¬ (k = i + 1 ∧ k = j) := by omega
            have n2 : ¬ (k = i - 1 ∧ k = j) := by omega
            have n3 : ¬ (k = i ∧ k = j + 1) := by omega
            have n4 : ¬ (k = i ∧ k = j - 1) := by omega
            have n0 : ¬ (k = i ∧ k = j) := by omega
            simp [hneq_ij, hji_lt, hle1, addVec, dipole, scaleVec, unitVec, zeroVec, n1, n2, n3, n4, n0]
          · by_cases hi2 : 2 * m ≤ i
            · have hj2 : ¬ j < 2 * m := by omega
              have hj1 : ¬ j < m := by omega
              simp [tau, hj1, hj2]
            · have c1 : ¬ (2 * m ≤ i ∧ i < 3 * m) := by omega
              have c2 : ¬ (3 * m ≤ i ∧ i < 4 * m) := by omega
              simp [rho, c1, c2]
        · simp [hji])]
      rw [sumTo_single (4 * m) (2 * m - 1) _ (by omega) (fun j hj hne => by
        simp only [delta]
        by_cases hji : j ≤ 2 * m
        · simp only [hji, ↓reduceIte]
          by_cases hj2 : j < 2 * m
          · have hgap : j + 2 ≤ 2 * m := by omega
            have hneq_ij : 2 * m ≠ j := by omega
            have hle1 : j + 1 ≤ 2 * m := by omega
            unfold colL0
            have n1 : ¬ (k = 2 * m + 1 ∧ k = j) := by omega
            have n2 : ¬ (k = 2 * m - 1 ∧ k = j) := by omega
            have n3 : ¬ (k = 2 * m ∧ k = j + 1) := by omega
            have n4 : ¬ (k = 2 * m ∧ k = j - 1) := by omega
            have n0 : ¬ (k = 2 * m ∧ k = j) := by omega
            simp [hneq_ij, hj2, hle1, addVec, dipole, scaleVec, unitVec, zeroVec, n1, n2, n3, n4, n0]
          · have hj1 : ¬ j < m := by omega
            simp [tau, hj1, hj2]
        · simp [hji])]
      have hle : 2 * m - 1 ≤ 2 * m := by omega
      have hnle : ¬ (2 * m ≤ 2 * m - 1) := by omega
      simp [hle, hnle, delta]
    rw [hsingle]
    have hdelta_val : delta true m Side.E (2 * m) (2 * m - 1) =
        - (((4 * m + 1 : Nat) : Rat) / ((10 * m * m * m : Nat) : Rat)) := by
      unfold delta rho tau
      have c1 : 2 * m ≤ 2 * m ∧ 2 * m < 3 * m := by omega
      have c2 : ¬ (2 * m - 1 < m) := by omega
      have c3 : 2 * m - 1 < 2 * m := by omega
      simp only [c1, c2, c3, ↓reduceIte]
      have h21 : 2 * (2 * m) + 1 = 4 * m + 1 := by omega
      have hprod : ((5 * m * m : Nat) : Rat) * ((2 * m : Nat) : Rat) = ((10 * m * m * m : Nat) : Rat) := by
        push_cast; grind
      rw [h21]
      grind
    rw [hdelta_val]
    have hcol_val : colL0 true (4 * m) Side.E (2 * m) (2 * m - 1) Side.E k k =
        if k = 2 * m - 1 then ((4 * m : Nat) : Rat) / ((4 * m + 1 : Nat) : Rat)
        else if k = 2 * m then 1
        else 0 := by
      unfold colL0
      have hneq : 2 * m ≠ 2 * m - 1 := by omega
      have hlt1 : 2 * m + 1 < 4 * m := by omega
      have hlt2 : 2 * m - 1 < 2 * m := by omega
      have hle3 : (2 * m - 1) + 1 ≤ 2 * m := by omega
      have heq_p1 : (2 * m - 1) + 1 = 2 * m := by omega
      by_cases hk1 : k = 2 * m - 1
      · subst hk1
        have n1 : 2 * m - 1 ≠ 2 * m + 1 := by omega
        have n2 : 2 * m - 1 ≠ 2 * m := by omega
        have n4 : 2 * m - 1 ≠ 2 * m - 1 - 1 := by omega
        unfold radDn
        have h20 : 2 * (2 * m) = 4 * m := by omega
        simp [hneq, hlt1, hlt2, hle3, addVec, dipole, scaleVec, unitVec, zeroVec, n1, n2, n4, h20]
      · by_cases hk2 : k = 2 * m
        · subst hk2
          have n4 : 2 * m ≠ 2 * m - 1 - 1 := by omega
          simp [hneq, hlt1, hlt2, addVec, dipole, scaleVec, unitVec, zeroVec, n4, heq_p1]
        · simp [hneq, hlt1, hlt2, addVec, dipole, scaleVec, unitVec, zeroVec, hk1, hk2, heq_p1]
    rw [hcol_val]
    by_cases hk1 : k = 2 * m - 1
    · simp only [hk1, ↓reduceIte]
      have h41 : ((4 * m + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * m + 1 ≠ 0)
      have h10 : ((10 * m * m * m : Nat) : Rat) ≠ 0 :=
        by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm) hm) hm)
      have h5 : ((5 * m * m : Nat) : Rat) ≠ 0 :=
        by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) hm) hm)
      have hneg2 : - (2 / ((5 * m * m : Nat) : Rat)) = (-2 : Rat) / ((5 * m * m : Nat) : Rat) := by
        have : (2 / ((5 * m * m : Nat) : Rat)) * ((5 * m * m : Nat) : Rat) = 2 := by grind
        have : ((-2 : Rat) / ((5 * m * m : Nat) : Rat)) * ((5 * m * m : Nat) : Rat) = -2 := by grind
        grind
      rw [rat_neg_div_mul_div _ _ _ _ h10 h41, hneg2]
      apply rat_div_eq_of_mul_eq _ _ _ _ (by grind) h5
      push_cast
      grind
    · by_cases hk2 : k = 2 * m
      · subst hk2; simp [hk1]
      · simp [hk1, hk2]

/-- Exact `n`-bin fine pooled second-order sealed response `R_fine L₀² δ` for ALL `m ≥ 1`:
supported exclusively on the four central bins `{2m − 2, 2m − 1, 2m, 2m + 1}`! -/
theorem finePooled_L0_sq_delta (m : Nat) (hm : 0 < m) (k : Nat) (hk : k < 4 * m) :
    finePooled (4 * m) (L0 true (4 * m) (L0 true (4 * m) (delta true m))) k =
      (- (2 / ((5 * m * m : Nat) : Rat))) * colDf true (4 * m) Side.E (2 * m - 1) (2 * m - 1) k +
      (- (((4 * m + 1 : Nat) : Rat) / ((10 * m * m * m : Nat) : Rat))) *
        colDf true (4 * m) Side.E (2 * m) (2 * m) k := by
  rw [finePooled_L0_decomp, Af_L0_delta_zero m hm k]
  unfold Df
  simp only [hk, ↓reduceIte]
  unfold sumSites
  have hdiag : sumTo (4 * m) (fun i => sumTo (4 * m) (fun j =>
      (if j ≤ i then L0 true (4 * m) (delta true m) Side.E i j * colDf true (4 * m) Side.E i j k else 0) +
      (if i ≤ j then L0 true (4 * m) (delta true m) Side.I i j * colDf true (4 * m) Side.I i j k else 0))) =
      sumTo (4 * m) (fun i =>
        L0 true (4 * m) (delta true m) Side.E i i * colDf true (4 * m) Side.E i i k) := by
    apply sumTo_congr; intro i hi
    rw [sumTo_single (4 * m) i _ hi (fun j _ hne => by
      have hbeq : (i == j) = false := beq_false_of_ne (fun h => hne h.symm)
      simp [colDf, hbeq])]
    rw [L0_delta_diag m hm Side.I i hi]
    simp
  rw [hdiag]
  -- Split off the only two nonzero terms i = 2m - 1 and i = 2m.
  have htwo : sumTo (4 * m) (fun i =>
      L0 true (4 * m) (delta true m) Side.E i i * colDf true (4 * m) Side.E i i k) =
      sumTo (4 * m) (fun i =>
        if i = 2 * m - 1 then
          (- (2 / ((5 * m * m : Nat) : Rat))) * colDf true (4 * m) Side.E (2 * m - 1) (2 * m - 1) k
        else 0) +
      sumTo (4 * m) (fun i =>
        if i = 2 * m then
          (- (((4 * m + 1 : Nat) : Rat) / ((10 * m * m * m : Nat) : Rat))) *
            colDf true (4 * m) Side.E (2 * m) (2 * m) k
        else 0) := by
    rw [← sumTo_add_eq]
    apply sumTo_congr; intro i hi
    rw [L0_delta_diag m hm Side.E i hi]
    by_cases h1 : i = 2 * m - 1
    · subst h1
      have hne : 2 * m - 1 ≠ 2 * m := by omega
      simp [hne]
    · by_cases h2 : i = 2 * m
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [htwo,
      sumTo_single (4 * m) (2 * m - 1) _ (by omega) (fun i _ hne => by simp [hne]),
      sumTo_single (4 * m) (2 * m) _ (by omega) (fun i _ hne => by simp [hne])]
  simp

/-- **Proposition P1 (`S₀` at `m = 1`, `n = 4`):**
`Q₄ L₀² δ = (−1/15, 1/12, 1/30, −1/20)`. -/
theorem P1_S0_m1 :
    coarsePooled 1 (L0 true 4 (L0 true 4 (delta true 1))) 0 = -1 / 15 ∧
    coarsePooled 1 (L0 true 4 (L0 true 4 (delta true 1))) 1 = 1 / 12 ∧
    coarsePooled 1 (L0 true 4 (L0 true 4 (delta true 1))) 2 = 1 / 30 ∧
    coarsePooled 1 (L0 true 4 (L0 true 4 (delta true 1))) 3 = -1 / 20 := by
  have eval_k : ∀ k, k < 4 →
      coarsePooled 1 (L0 true 4 (L0 true 4 (delta true 1))) k =
        finePooled 4 (L0 true 4 (L0 true 4 (delta true 1))) k := by
    intro k hk
    unfold coarsePooled sumRange
    simp [hk, sumTo]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    rw [eval_k _ (by decide), finePooled_L0_sq_delta 1 (by decide) _ (by decide)]
    unfold colDf
    simp
    grind
  }

/-- **Proposition P1 (`S₀` for every `m ≥ 2`, `n = 4m`):**
`Q₄ L₀² δ = (0, +1/(20 m³ (4m − 1)), −1/(20 m³ (4m − 1)), 0)`. -/
theorem P1_S0_ge2 (m : Nat) (hm : 2 ≤ m) :
    let amp : Rat := 1 / ((20 * m * m * m * (4 * m - 1) : Nat) : Rat)
    coarsePooled m (L0 true (4 * m) (L0 true (4 * m) (delta true m))) 0 = 0 ∧
    coarsePooled m (L0 true (4 * m) (L0 true (4 * m) (delta true m))) 1 = amp ∧
    coarsePooled m (L0 true (4 * m) (L0 true (4 * m) (delta true m))) 2 = -amp ∧
    coarsePooled m (L0 true (4 * m) (L0 true (4 * m) (delta true m))) 3 = 0 := by
  have hm1 : 0 < m := by omega
  intro amp
  have sum_colDf : ∀ b idx : Nat, b < 4 → idx < 4 * m →
      (∀ k, b * m ≤ k → k < b * m + m → k ≠ idx ∧ k ≠ idx + 1 ∧ k ≠ idx - 1) →
      sumRange (b * m) m (colDf true (4 * m) Side.E idx idx) = 0 := by
    intro b idx _ _ hdisj
    apply sumRange_zero; intro k hlo hhi
    obtain ⟨n0, n1, n2⟩ := hdisj k hlo hhi
    unfold colDf
    simp [n0.symm, n1.symm, n2.symm]
  have expand_bin : ∀ b : Nat, b < 4 →
      coarsePooled m (L0 true (4 * m) (L0 true (4 * m) (delta true m))) b =
        (- (2 / ((5 * m * m : Nat) : Rat))) *
          sumRange (b * m) m (colDf true (4 * m) Side.E (2 * m - 1) (2 * m - 1)) +
        (- (((4 * m + 1 : Nat) : Rat) / ((10 * m * m * m : Nat) : Rat))) *
          sumRange (b * m) m (colDf true (4 * m) Side.E (2 * m) (2 * m)) := by
    intro b hb
    unfold coarsePooled
    simp only [hb, ↓reduceIte]
    have hb4 : b * m + m ≤ 4 * m := by
      have : (b + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    rw [sumRange_congr (b * m) m _ _ (fun k _ hhi =>
      finePooled_L0_sq_delta m hm1 k (by omega))]
    rw [sumRange_add, sumRange_mul, sumRange_mul]
  have hsub_4m : ((4 * m - 1 : Nat) : Rat) = 4 * (m : Rat) - 1 := by
    have : (4 * m - 1) + 1 = 4 * m := by omega
    have hcast : (((4 * m - 1) + 1 : Nat) : Rat) = ((4 * m : Nat) : Rat) := by rw [this]
    push_cast at hcast; grind
  have c41p : ((4 * m + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * m + 1 ≠ 0)
  have c41m : ((4 * m - 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * m - 1 ≠ 0)
  have cm : (m : Rat) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have c20 : ((20 * m * m * m * (4 * m - 1) : Nat) : Rat) ≠ 0 := by
    have : 0 < 20 * m * m * m * (4 * m - 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm1) hm1) hm1) (by omega)
    exact_mod_cast (Nat.ne_of_gt this)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [expand_bin 0 (by decide),
        sum_colDf 0 (2 * m - 1) (by decide) (by omega) (fun k _ hhi => ⟨by omega, by omega, by omega⟩),
        sum_colDf 0 (2 * m) (by decide) (by omega) (fun k _ hhi => ⟨by omega, by omega, by omega⟩)]
    grind
  · rw [expand_bin 1 (by decide)]
    have s_left : sumRange (1 * m) m (colDf true (4 * m) Side.E (2 * m - 1) (2 * m - 1)) =
        - (1 / ((2 * (4 * m - 1) : Nat) : Rat)) := by
      unfold sumRange
      rw [Nat.one_mul]
      have hm_split : m = (m - 2) + 1 + 1 := by omega
      conv => lhs; arg 1; rw [hm_split]
      rw [sumTo, sumTo, sumTo_zero (m - 2) _ (fun r hr => by
        unfold colDf
        have n0 : 2 * m - 1 ≠ m + r := by omega
        have n1 : (2 * m - 1) + 1 ≠ m + r := by omega
        have n2 : (2 * m - 1) - 1 ≠ m + r := by omega
        simp [n0, n1, n2])]
      unfold colDf
      have h4m1 : 2 * (2 * m - 1) + 1 = 4 * m - 1 := by omega
      have e1 : m + (m - 2) = 2 * m - 2 := by omega
      have e2 : m + ((m - 2) + 1) = 2 * m - 1 := by omega
      have lt1 : (2 * m - 1) + 1 < 4 * m := by omega
      have pos1 : 0 < 2 * m - 1 := by omega
      have ne1 : 2 * m - 1 ≠ 2 * m - 2 := by omega
      have ne2 : (2 * m - 1) + 1 ≠ 2 * m - 2 := by omega
      have eq3 : (2 * m - 1) - 1 = 2 * m - 2 := by omega
      simp [h4m1, e1, e2, lt1, pos1, ne1, ne2, eq3]
      grind
    have s_right : sumRange (1 * m) m (colDf true (4 * m) Side.E (2 * m) (2 * m)) =
        1 / ((2 * (4 * m + 1) : Nat) : Rat) := by
      unfold sumRange
      rw [Nat.one_mul]
      have hm_split : m = (m - 1) + 1 := by omega
      conv => lhs; arg 1; rw [hm_split]
      rw [sumTo, sumTo_zero (m - 1) _ (fun r hr => by
        unfold colDf
        have n0 : 2 * m ≠ m + r := by omega
        have n1 : 2 * m + 1 ≠ m + r := by omega
        have n2 : 2 * m - 1 ≠ m + r := by omega
        simp [n0, n1, n2])]
      unfold colDf
      have h4m1p : 2 * (2 * m) + 1 = 4 * m + 1 := by omega
      have e1 : m + (m - 1) = 2 * m - 1 := by omega
      have lt1 : 2 * m + 1 < 4 * m := by omega
      have pos1 : 0 < 2 * m := by omega
      have ne1 : 2 * m ≠ 2 * m - 1 := by omega
      have ne2 : 2 * m + 1 ≠ 2 * m - 1 := by omega
      simp [h4m1p, e1, lt1, pos1, ne1, ne2]
    rw [s_left, s_right]
    dsimp only [amp]
    push_cast
    rw [hsub_4m]
    have b1 : 5 * (m : Rat) * m ≠ 0 := by grind
    have d_1 : 2 * (4 * (m : Rat) - 1) ≠ 0 := by rw [← hsub_4m]; grind
    have b2 : 10 * (m : Rat) * m * m ≠ 0 := by grind
    have d_2 : 2 * (4 * (m : Rat) + 1) ≠ 0 := by
      have : 4 * (m : Rat) + 1 = ((4 * m + 1 : Nat) : Rat) := by push_cast; grind
      rw [this]; grind
    have d3 : 20 * (m : Rat) * m * m * (4 * (m : Rat) - 1) ≠ 0 := by rw [← hsub_4m]; grind
    rw [rat_neg_div_mul_neg_div 2 _ 1 _ b1 d_1,
        rat_neg_div_mul_div _ _ 1 _ b2 d_2,
        rat_add_div_eq _ _ _ _ (by grind) (by grind)]
    apply rat_div_eq_of_mul_eq _ _ _ _ (by grind) d3
    grind
  · rw [expand_bin 2 (by decide)]
    have s_left : sumRange (2 * m) m (colDf true (4 * m) Side.E (2 * m - 1) (2 * m - 1)) =
        1 / ((2 * (4 * m - 1) : Nat) : Rat) := by
      unfold sumRange
      have hm_split : m = 1 + (m - 1) := by omega
      conv => lhs; arg 1; rw [hm_split]
      rw [sumTo_split 1 (m - 1),
          sumRange_zero 1 (m - 1) _ (fun r hlo _ => by
            unfold colDf
            have n0 : 2 * m - 1 ≠ 2 * m + r := by omega
            have n1 : (2 * m - 1) + 1 ≠ 2 * m + r := by omega
            have n2 : (2 * m - 1) - 1 ≠ 2 * m + r := by omega
            simp [n0, n1, n2])]
      simp only [sumTo, Nat.add_zero]
      unfold colDf
      have h4m1 : 2 * (2 * m - 1) + 1 = 4 * m - 1 := by omega
      have lt2 : 2 * m < 4 * m := by omega
      have pos1 : 0 < 2 * m - 1 := by omega
      have eq1 : (2 * m - 1) + 1 = 2 * m := by omega
      have ne1 : 2 * m - 1 ≠ 2 * m := by omega
      have ne2 : (2 * m - 1) - 1 ≠ 2 * m := by omega
      simp [h4m1, lt2, pos1, eq1, ne1, ne2]
    have s_right : sumRange (2 * m) m (colDf true (4 * m) Side.E (2 * m) (2 * m)) =
        - (1 / ((2 * (4 * m + 1) : Nat) : Rat)) := by
      unfold sumRange
      have hm_split : m = 2 + (m - 2) := by omega
      conv => lhs; arg 1; rw [hm_split]
      rw [sumTo_split 2 (m - 2),
          sumRange_zero 2 (m - 2) _ (fun r hlo _ => by
            unfold colDf
            have r0 : r ≠ 0 := by omega
            have r1 : 1 ≠ r := by omega
            have n2 : 2 * m - 1 ≠ 2 * m + r := by omega
            simp [r0, r1, n2])]
      simp only [sumTo, Nat.add_zero]
      unfold colDf
      have h4m1p : 2 * (2 * m) + 1 = 4 * m + 1 := by omega
      have lt1 : 2 * m + 1 < 4 * m := by omega
      have pos1 : 0 < 2 * m := by omega
      have ne2 : 2 * m - 1 ≠ 2 * m := by omega
      have ne4 : 2 * m - 1 ≠ 2 * m + 1 := by omega
      simp [h4m1p, lt1, pos1, ne2, ne4]
      grind
    rw [s_left, s_right]
    dsimp only [amp]
    push_cast
    rw [hsub_4m]
    have b1 : 5 * (m : Rat) * m ≠ 0 := by grind
    have d_1 : 2 * (4 * (m : Rat) - 1) ≠ 0 := by rw [← hsub_4m]; grind
    have b2 : 10 * (m : Rat) * m * m ≠ 0 := by grind
    have d_2 : 2 * (4 * (m : Rat) + 1) ≠ 0 := by
      have : 4 * (m : Rat) + 1 = ((4 * m + 1 : Nat) : Rat) := by push_cast; grind
      rw [this]; grind
    have d3 : 20 * (m : Rat) * m * m * (4 * (m : Rat) - 1) ≠ 0 := by rw [← hsub_4m]; grind
    rw [rat_neg_div_mul_div 2 _ 1 _ b1 d_1,
        rat_neg_div_mul_neg_div _ _ 1 _ b2 d_2,
        rat_neg_one_div _ d3,
        rat_add_div_eq _ _ _ _ (by grind) (by grind)]
    apply rat_div_eq_of_mul_eq _ _ _ _ (by grind) d3
    grind
  · rw [expand_bin 3 (by decide),
        sum_colDf 3 (2 * m - 1) (by decide) (by omega) (fun k hlo _ => ⟨by omega, by omega, by omega⟩),
        sum_colDf 3 (2 * m) (by decide) (by omega) (fun k hlo _ => ⟨by omega, by omega, by omega⟩)]
    grind

/-- `L₁ δ` has zero diagonal support for all `m ≥ 1`, so `D_f (L₁ δ) = 0`. -/
theorem L1_delta_diag_zero (m : Nat) (s : Side) (k : Nat) :
    L1 true (4 * m) (delta true m) s k k = 0 := by
  unfold L1 applyCols
  apply sumSites_zero; intro s₀ i j _
  cases s₀ with
  | I => simp [delta]
  | E =>
    by_cases hij : i = j
    · subst hij; rw [delta_diag_zero]; grind
    · unfold colL1 dipole addVec scaleVec unitVec
      have n1 : ¬ (k = j ∧ k = i) := by omega
      have n2 : ¬ (k = i ∧ k = j) := by omega
      simp [Side.flip, n1, n2]

theorem Df_L1_delta_zero (m : Nat) (k : Nat) :
    Df true (4 * m) (L1 true (4 * m) (delta true m)) k = 0 := by
  unfold Df
  split
  · apply sumSites_zero; intro s i j _
    by_cases hij : i = j
    · subst hij; rw [L1_delta_diag_zero]; grind
    · have hbeq : (i == j) = false := beq_false_of_ne hij
      simp [colDf, hbeq]
  · rfl

/-- Exact marginals of `L₁ δ` on the upper half of the grid, `k ∈ [2m, 4m)`:
`margI(L₁ δ)(k) = +1/(10m)` on `[2m, 3m)`, `−1/(14m)` on `[3m, 4m)`, and
`margJ(L₁ δ)(k) = −margI(L₁ δ)(k)`. -/
theorem marg_L1_delta_upper (m : Nat) (hm : 0 < m) (k : Nat) (hlo : 2 * m ≤ k) (hhi : k < 4 * m) :
    margI (4 * m) (L1 true (4 * m) (delta true m)) k =
      (if k < 3 * m then 1 / ((10 * m : Nat) : Rat) else - (1 / ((14 * m : Nat) : Rat))) ∧
    margJ (4 * m) (L1 true (4 * m) (delta true m)) k =
      (if k < 3 * m then - (1 / ((10 * m : Nat) : Rat)) else 1 / ((14 * m : Nat) : Rat)) := by
  -- Evaluate L1(delta) explicitly at any site (s, r, c):
  -- On (E, r, c) with c ≤ r < 4m: only (E, r, c) contributes -exchRate(r, c) * delta(E, r, c).
  -- On (I, r, c) with r ≤ c < 4m: only (E, c, r) contributes +exchRate(c, r) * delta(E, c, r).
  have hL1_E : ∀ r c, c ≤ r → r < 4 * m →
      L1 true (4 * m) (delta true m) Side.E r c =
        - (exchRate true r c * delta true m Side.E r c) := by
    intro r c hcr hr
    unfold L1 applyCols
    have hcongr : sumSites (4 * m) (fun s i j =>
          delta true m s i j * colL1 true s i j Side.E r c) =
        sumSites (4 * m) (fun s i j =>
          unitVec Side.E r c s i j * (- (exchRate true r c * delta true m Side.E r c))) := by
      apply sumSites_congr; intro s i j _
      cases s with
      | I => simp [delta, unitVec]
      | E =>
        unfold colL1 dipole addVec scaleVec unitVec Side.flip
        by_cases h1 : i = r ∧ j = c
        · rcases h1 with ⟨rfl, rfl⟩; simp; grind
        · have h2 : ¬ (r = i ∧ c = j) := fun ⟨e1, e2⟩ => h1 ⟨e1.symm, e2.symm⟩
          simp [h1, h2]
    rw [hcongr, sumSites_unit (4 * m) Side.E r c ⟨hcr, hr⟩]
  have hL1_I : ∀ r c, r ≤ c → c < 4 * m →
      L1 true (4 * m) (delta true m) Side.I r c =
        exchRate true c r * delta true m Side.E c r := by
    intro r c hrc hc
    unfold L1 applyCols
    have hcongr : sumSites (4 * m) (fun s i j =>
          delta true m s i j * colL1 true s i j Side.I r c) =
        sumSites (4 * m) (fun s i j =>
          unitVec Side.E c r s i j * (exchRate true c r * delta true m Side.E c r)) := by
      apply sumSites_congr; intro s i j _
      cases s with
      | I => simp [delta, unitVec]
      | E =>
        unfold colL1 dipole addVec scaleVec unitVec Side.flip
        by_cases h1 : i = c ∧ j = r
        · rcases h1 with ⟨rfl, rfl⟩; simp; grind
        · have h2 : ¬ (r = j ∧ c = i) := fun ⟨e1, e2⟩ => h1 ⟨e2.symm, e1.symm⟩
          simp [h1, h2]
    rw [hcongr, sumSites_unit (4 * m) Side.E c r ⟨hrc, hc⟩]
  -- Now evaluate sum_{j < 4m} exchRate(k, j) * delta(E, k, j) for 2m ≤ k < 4m!
  have hsum_kj : sumTo (4 * m) (fun j => exchRate true k j * delta true m Side.E k j) =
      if k < 3 * m then - (1 / ((10 * m : Nat) : Rat)) else 1 / ((14 * m : Nat) : Rat) := by
    by_cases hk3 : k < 3 * m
    · simp only [hk3, ↓reduceIte]
      have hterm : ∀ j, j < 4 * m →
          exchRate true k j * delta true m Side.E k j =
            (1 / ((5 * m * m : Nat) : Rat)) * (((k + 1 : Nat) : Rat) * tau m j + (j : Rat) * tau m j) := by
        intro j _
        by_cases hj2 : j < 2 * m
        · have hneq : (k == j) = false := beq_false_of_ne (by omega)
          unfold exchRate delta rho
          have c1 : 2 * m ≤ k ∧ k < 3 * m := ⟨hlo, hk3⟩
          simp only [Bool.not_true, hneq, Bool.false_or, ↓reduceIte, c1]
          have h2k1 : ((2 * k + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
          have hkj : ((k + j + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + (j : Rat) := by push_cast; grind
          rw [hkj]
          grind
        · have htau0 : tau m j = 0 := by
            unfold tau
            have c1 : ¬ j < m := by omega
            simp [c1, hj2]
          simp [delta, htau0]
      rw [sumTo_congr (4 * m) _ _ hterm, sumTo_mul, sumTo_add_eq, sumTo_mul,
          sumTo_tau_zero, sumTo_j_tau m hm]
      have h5 : ((5 * m * m : Nat) : Rat) = 5 * (m : Rat) * (m : Rat) := by push_cast; grind
      have h10 : ((10 * m : Nat) : Rat) = 10 * (m : Rat) := by push_cast; grind
      have hm0 : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      rw [h5, h10]; grind
    · simp only [hk3, ↓reduceIte]
      have hterm : ∀ j, j < 4 * m →
          exchRate true k j * delta true m Side.E k j =
            (- (1 / ((7 * m * m : Nat) : Rat))) * (((k + 1 : Nat) : Rat) * tau m j + (j : Rat) * tau m j) := by
        intro j _
        by_cases hj2 : j < 2 * m
        · have hneq : (k == j) = false := beq_false_of_ne (by omega)
          unfold exchRate delta rho
          have c1 : ¬ (2 * m ≤ k ∧ k < 3 * m) := by omega
          have c2 : 3 * m ≤ k ∧ k < 4 * m := ⟨by omega, hhi⟩
          simp only [Bool.not_true, hneq, Bool.false_or, ↓reduceIte, c1, c2]
          have h2k1 : ((2 * k + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
          have hkj : ((k + j + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + (j : Rat) := by push_cast; grind
          rw [hkj]
          grind
        · have htau0 : tau m j = 0 := by
            unfold tau
            have c1 : ¬ j < m := by omega
            simp [c1, hj2]
          simp [delta, htau0]
      rw [sumTo_congr (4 * m) _ _ hterm, sumTo_mul, sumTo_add_eq, sumTo_mul,
          sumTo_tau_zero, sumTo_j_tau m hm]
      have h7 : ((7 * m * m : Nat) : Rat) = 7 * (m : Rat) * (m : Rat) := by push_cast; grind
      have h14 : ((14 * m : Nat) : Rat) = 14 * (m : Rat) := by push_cast; grind
      have hm0 : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      rw [h7, h14]; grind
  constructor
  · -- margI at k ≥ 2m: Side.I term has k ≤ j < 4m => tau(j) = 0, so ONLY Side.E contributes!
    unfold margI
    simp only [hhi, ↓reduceIte]
    apply Eq.trans (b := sumTo (4 * m) (fun j => (-1 : Rat) * (exchRate true k j * delta true m Side.E k j)))
    · apply sumTo_congr; intro j hj
      by_cases hjk : j ≤ k
      · rw [hL1_E k j hjk hhi]
        by_cases hkj : k ≤ j
        · rw [hL1_I k j hkj hj]
          have htau0 : tau m k = 0 := by
            unfold tau
            have c1 : ¬ k < m := by omega
            have c2 : ¬ k < 2 * m := by omega
            simp [c1, c2]
          simp [hjk, hkj, delta, htau0]; grind
        · simp [hjk, hkj]; grind
      · have hkj : k ≤ j := by omega
        rw [hL1_I k j hkj hj]
        have htau0E : tau m j = 0 := by
          unfold tau
          have c1 : ¬ j < m := by omega
          have c2 : ¬ j < 2 * m := by omega
          simp [c1, c2]
        have htau0I : tau m k = 0 := by
          unfold tau
          have c1 : ¬ k < m := by omega
          have c2 : ¬ k < 2 * m := by omega
          simp [c1, c2]
        simp [hjk, hkj, delta, htau0E, htau0I]
    · rw [sumTo_mul, hsum_kj]
      split <;> grind
  · -- margJ at k ≥ 2m: Side.E term has tau(k) = 0, so ONLY Side.I (i.e. +exchRate(k, i) * delta(E, k, i)) contributes!
    unfold margJ
    simp only [hhi, ↓reduceIte]
    have htau_k : tau m k = 0 := by
      unfold tau
      have c1 : ¬ k < m := by omega
      have c2 : ¬ k < 2 * m := by omega
      simp [c1, c2]
    apply Eq.trans (b := sumTo (4 * m) (fun i => exchRate true k i * delta true m Side.E k i))
    · apply sumTo_congr; intro i hi
      by_cases hik : i ≤ k
      · rw [hL1_I i k hik hhi]
        by_cases hki : k ≤ i
        · rw [hL1_E i k hki hi]
          simp [hik, hki, delta, htau_k]
        · simp [hik, hki]
      · have hki : k ≤ i := by omega
        rw [hL1_E i k hki hi]
        have htau_i : tau m i = 0 := by
          unfold tau
          have c1 : ¬ i < m := by omega
          have c2 : ¬ i < 2 * m := by omega
          simp [c1, c2]
        simp [hik, hki, delta, htau_k, htau_i]
    · exact hsum_kj

/-- **Proposition P1 (`(r₁)₃` for every `m ≥ 1`, `n = 4m`):**
`(Q₄ L₀ L₁ δ)₃ = 3(m + 1) / (35 m (36 m² − 1)) > 0`. -/
theorem P1_r1_bin3 (m : Nat) (hm : 0 < m) :
    coarsePooled m (L0 true (4 * m) (L1 true (4 * m) (delta true m))) 3 =
      ((3 * (m + 1) : Nat) : Rat) / ((35 * m * (36 * m * m - 1) : Nat) : Rat) := by
  unfold coarsePooled
  simp only [show (3 < 4) by decide, ↓reduceIte]
  have hcongr : sumRange (3 * m) m (finePooled (4 * m) (L0 true (4 * m) (L1 true (4 * m) (delta true m)))) =
      (1 / 2 : Rat) * sumRange (3 * m) m (K1D true (4 * m) (margI (4 * m) (L1 true (4 * m) (delta true m)))) +
      (1 / 2 : Rat) * sumRange (3 * m) m (K1D false (4 * m) (margJ (4 * m) (L1 true (4 * m) (delta true m)))) := by
    apply Eq.trans (b := sumRange (3 * m) m (fun k =>
        (1 / 2 : Rat) * K1D true (4 * m) (margI (4 * m) (L1 true (4 * m) (delta true m))) k +
        (1 / 2 : Rat) * K1D false (4 * m) (margJ (4 * m) (L1 true (4 * m) (delta true m))) k))
    · apply sumRange_congr; intro k _ _
      rw [finePooled_L0_decomp, Df_L1_delta_zero]
      unfold Af; grind
    · rw [sumRange_add, sumRange_mul, sumRange_mul]
  rw [hcongr,
      sumRange_K1D_telescope true (4 * m) (3 * m) m hm (by omega),
      sumRange_K1D_telescope false (4 * m) (3 * m) m hm (by omega)]
  have hpos : 0 < 3 * m := by omega
  have hnlt : ¬ (3 * m + m < 4 * m) := by omega
  simp only [hpos, hnlt, ↓reduceIte]
  unfold flux1D
  have hstep : (3 * m - 1) + 1 = 3 * m := by omega
  rw [hstep]
  have hL := marg_L1_delta_upper m hm (3 * m - 1) (by omega) (by omega)
  have hR := marg_L1_delta_upper m hm (3 * m) (by omega) (by omega)
  have cL : 3 * m - 1 < 3 * m := by omega
  have cR : ¬ (3 * m < 3 * m) := Nat.lt_irrefl _
  simp only [cL, ↓reduceIte] at hL
  simp only [cR, ↓reduceIte] at hR
  rw [hL.1, hL.2, hR.1, hR.2]
  unfold radUp radDn
  simp only [↓reduceIte, hstep]
  have h2_3m1 : 2 * (3 * m - 1) + 1 = 6 * m - 1 := by omega
  have h2_3m : 2 * (3 * m) = 6 * m := by omega
  rw [h2_3m1, h2_3m]
  have h36_pos : 0 < 36 * m * m - 1 := by
    have hm2 : 1 ≤ m * m := Nat.mul_pos hm hm
    have h36 : 36 ≤ 36 * (m * m) := Nat.le_mul_of_pos_right 36 hm2
    rw [← Nat.mul_assoc] at h36
    omega
  have cm : (m : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have c6m : 6 * (m : Rat) - 1 ≠ 0 := by
    have e6m : ((6 * m - 1 : Nat) : Rat) = 6 * (m : Rat) - 1 := by
      have : (6 * m - 1) + 1 = 6 * m := by omega
      have hcast : (((6 * m - 1) + 1 : Nat) : Rat) = ((6 * m : Nat) : Rat) := by rw [this]
      push_cast at hcast; grind
    rw [← e6m]
    exact_mod_cast (by omega : 6 * m - 1 ≠ 0)
  have c6p : 6 * (m : Rat) + 1 ≠ 0 := by
    have : 6 * (m : Rat) + 1 = ((6 * m + 1 : Nat) : Rat) := by push_cast; grind
    rw [this]
    exact_mod_cast (by omega : 6 * m + 1 ≠ 0)
  have e6m : ((6 * m - 1 : Nat) : Rat) = 6 * (m : Rat) - 1 := by
    have : (6 * m - 1) + 1 = 6 * m := by omega
    have hcast : (((6 * m - 1) + 1 : Nat) : Rat) = ((6 * m : Nat) : Rat) := by rw [this]
    push_cast at hcast; grind
  have e36 : ((35 * m * (36 * m * m - 1) : Nat) : Rat) =
      35 * (m : Rat) * (6 * (m : Rat) - 1) * (6 * (m : Rat) + 1) := by
    have hnat : (36 * m * m - 1) + 1 = 36 * m * m := by omega
    have hcast : (((36 * m * m - 1) + 1 : Nat) : Rat) = ((36 * m * m : Nat) : Rat) := by rw [hnat]
    push_cast at hcast
    push_cast
    grind
  rw [e6m, e36]
  push_cast
  -- Combine fractions via rat_add_div_eq and rat_div_eq_of_mul_eq (zero inverses in grind!):
  have d_rad1 : (6 * (m : Rat) - 1) * (10 * (m : Rat)) ≠ 0 := by grind
  have d_rad2 : (6 * (m : Rat) + 1) * (14 * (m : Rat)) ≠ 0 := by grind
  have d_ax1 : 10 * (m : Rat) ≠ 0 := by grind
  have d_ax2 : 14 * (m : Rat) ≠ 0 := by grind
  have f1 : (6 * (m : Rat)) / (6 * (m : Rat) - 1) * (1 / (10 * (m : Rat))) -
      (6 * (m : Rat)) / (6 * (m : Rat) + 1) * (- (1 / (14 * (m : Rat)))) =
      (6 * (m : Rat)) / ((6 * (m : Rat) - 1) * (10 * (m : Rat))) +
      (6 * (m : Rat)) / ((6 * (m : Rat) + 1) * (14 * (m : Rat))) := by grind
  have f2 : 1 * (- (1 / (10 * (m : Rat)))) - 1 * (1 / (14 * (m : Rat))) =
      (-1 : Rat) / (10 * (m : Rat)) + (-1 : Rat) / (14 * (m : Rat)) := by grind
  rw [f1, f2, rat_add_div_eq _ _ _ _ d_rad1 d_rad2, rat_add_div_eq _ _ _ _ d_ax1 d_ax2]
  simp only [rat_sub_zero]
  have f3 : ∀ a b c d : Rat, (1 / 2 : Rat) * (a / b) + (1 / 2 : Rat) * (c / d) =
      a / (2 * b) + c / (2 * d) := by
    intro a b c d
    by_cases hb : b = 0
    · subst hb; grind
    · by_cases hd : d = 0
      · subst hd; grind
      · have h1 : (1 / 2 : Rat) * (a / b) = a / (2 * b) := by
          have : (a / b) * b = a := by grind
          have : (a / (2 * b)) * (2 * b) = a := by grind
          grind
        have h2 : (1 / 2 : Rat) * (c / d) = c / (2 * d) := by
          have : (c / d) * d = c := by grind
          have : (c / (2 * d)) * (2 * d) = c := by grind
          grind
        rw [h1, h2]
  rw [f3, rat_add_div_eq _ _ _ _ (by grind) (by grind)]
  apply rat_div_eq_of_mul_eq _ _ _ _ (by grind) (by grind)
  grind

/-- **Proposition P1 (`r₁` on all 4 bins at `m = 1`, `n = 4`):**
`Q₄ L₀ L₁ δ = (0, −1/350, −1/490, 6/1225)`. -/
theorem P1_r1_m1 :
    coarsePooled 1 (L0 true 4 (L1 true 4 (delta true 1))) 0 = 0 ∧
    coarsePooled 1 (L0 true 4 (L1 true 4 (delta true 1))) 1 = -1 / 350 ∧
    coarsePooled 1 (L0 true 4 (L1 true 4 (delta true 1))) 2 = -1 / 490 ∧
    coarsePooled 1 (L0 true 4 (L1 true 4 (delta true 1))) 3 = 6 / 1225 := by
  have eval_k : ∀ k, k < 4 →
      coarsePooled 1 (L0 true 4 (L1 true 4 (delta true 1))) k =
        Af true 4 (L1 true 4 (delta true 1)) k := by
    intro k hk
    unfold coarsePooled sumRange
    simp only [hk, ↓reduceIte, sumTo, Nat.mul_one, Nat.add_zero, rat_zero_add]
    rw [finePooled_L0_decomp, Df_L1_delta_zero 1 k]
    grind
  have hmI0 : margI 4 (L1 true 4 (delta true 1)) 0 = 1 / 70 := by
    unfold margI L1 applyCols sumSites colL1 dipole addVec scaleVec unitVec exchRate delta rho tau
    simp [sumTo, Side.flip]; grind
  have hmI1 : margI 4 (L1 true 4 (delta true 1)) 1 = -3 / 70 := by
    unfold margI L1 applyCols sumSites colL1 dipole addVec scaleVec unitVec exchRate delta rho tau
    simp [sumTo, Side.flip]; grind
  have hmI2 : margI 4 (L1 true 4 (delta true 1)) 2 = 1 / 10 := by
    have h := (marg_L1_delta_upper 1 (by decide) 2 (by decide) (by decide)).1
    simpa using h
  have hmI3 : margI 4 (L1 true 4 (delta true 1)) 3 = -1 / 14 := by
    have h := (marg_L1_delta_upper 1 (by decide) 3 (by decide) (by decide)).1
    simp at h; grind
  have hmJ0 : margJ 4 (L1 true 4 (delta true 1)) 0 = -1 / 70 := by
    unfold margJ L1 applyCols sumSites colL1 dipole addVec scaleVec unitVec exchRate delta rho tau
    simp [sumTo, Side.flip]; grind
  have hmJ1 : margJ 4 (L1 true 4 (delta true 1)) 1 = 3 / 70 := by
    unfold margJ L1 applyCols sumSites colL1 dipole addVec scaleVec unitVec exchRate delta rho tau
    simp [sumTo, Side.flip]; grind
  have hmJ2 : margJ 4 (L1 true 4 (delta true 1)) 2 = -1 / 10 := by
    have h := (marg_L1_delta_upper 1 (by decide) 2 (by decide) (by decide)).2
    simp at h; grind
  have hmJ3 : margJ 4 (L1 true 4 (delta true 1)) 3 = 1 / 14 := by
    have h := (marg_L1_delta_upper 1 (by decide) 3 (by decide) (by decide)).2
    simpa using h
  refine ⟨?_, ?_, ?_, P1_r1_bin3 1 (by decide)⟩ <;> {
    rw [eval_k _ (by decide)]
    unfold Af K1D flux1D radUp radDn
    simp only [↓reduceIte]
    try rw [hmI0]
    try rw [hmI1]
    try rw [hmI2]
    try rw [hmI3]
    try rw [hmJ0]
    try rw [hmJ1]
    try rw [hmJ2]
    try rw [hmJ3]
    simp
    grind
  }

/-- Coarse 4-bin affinity in `g`: `Q₄ L(g)² v = Q₄ L₀² v + g · Q₄ L₀ L₁ v`. -/
theorem coarsePooled_second_order_affine (ring : Bool) (m : Nat) (g : Rat) (v : Vec) (b : Nat) :
    coarsePooled m (Lg ring (4 * m) g (Lg ring (4 * m) g v)) b =
      coarsePooled m (L0 ring (4 * m) (L0 ring (4 * m) v)) b +
        g * coarsePooled m (L0 ring (4 * m) (L1 ring (4 * m) v)) b := by
  unfold coarsePooled
  by_cases hb : b < 4
  · simp only [hb, ↓reduceIte]
    rw [sumRange_congr (b * m) m _ _ (fun k _ _ => second_order_affine_in_g ring (4 * m) g v k),
        sumRange_add, sumRange_mul]
  · simp [hb]

/-- **Proposition P1 (all `n = 4m ≥ 4`, all `g : Rat`):** at every coarse grid resolution `m ≥ 1`
and every partner-exchange strength `g : Rat` (zero, positive, or negative), the second-order
4-bin pooled response `Q₄ L(g)² δ` on `Cone3D(4m)` is strictly nonzero. -/
theorem P1_order_two_nonzero (m : Nat) (hm : 0 < m) (g : Rat) :
    ∃ b, b < 4 ∧ coarsePooled m (Lg true (4 * m) g (Lg true (4 * m) g (delta true m))) b ≠ 0 := by
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨0, by decide, ?_⟩
    rw [coarsePooled_second_order_affine, P1_S0_m1.1, P1_r1_m1.1]
    grind
  · have hm2 : 2 ≤ m := by omega
    by_cases hg0 : g = 0
    · subst hg0
      refine ⟨1, by decide, ?_⟩
      rw [coarsePooled_second_order_affine, (P1_S0_ge2 m hm2).2.1]
      have hden : ((20 * m * m * m * (4 * m - 1) : Nat) : Rat) ≠ 0 := by
        have : 0 < 20 * m * m * m * (4 * m - 1) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm) hm) hm) (by omega)
        exact_mod_cast (Nat.ne_of_gt this)
      grind
    · refine ⟨3, by decide, ?_⟩
      rw [coarsePooled_second_order_affine, (P1_S0_ge2 m hm2).2.2.2, P1_r1_bin3 m hm]
      have hnum : ((3 * (m + 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 3 * (m + 1) ≠ 0)
      have hden : ((35 * m * (36 * m * m - 1) : Nat) : Rat) ≠ 0 := by
        have hm_sq : 1 ≤ m * m := Nat.mul_pos hm hm
        have h36 : 36 ≤ 36 * (m * m) := Nat.le_mul_of_pos_right 36 hm_sq
        rw [← Nat.mul_assoc] at h36
        have : 0 < 35 * m * (36 * m * m - 1) := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast (Nat.ne_of_gt this)
      grind

/-- **Proposition P1 directly on the arena preparation difference (`prepI − prepII`):**
combining `P1_order_two_nonzero` with `delta_eq_prepI_sub_prepII`. -/
theorem P1_prep_diff_order_two_nonzero (m : Nat) (hm : 0 < m) (g : Rat) :
    ∃ b, b < 4 ∧
      coarsePooled m (Lg true (4 * m) g (Lg true (4 * m) g (subVec (prepI true m) (prepII true m)))) b ≠ 0 := by
  rw [← delta_eq_prepI_sub_prepII true m hm]
  exact P1_order_two_nonzero m hm g

end Obelisk.Readings.ProductChannel
