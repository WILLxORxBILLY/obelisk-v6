import Obelisk.Readings.ProductChannel

/-!
# Reading: general-`n` dynamic observability of `FlatMeridian`, `MatchedCylinder`, and `Cone3D`

Lean core only. Formalizes the exact rational general-`n` observability theorems of the arena
transport generator (`engine/arena/hosts.py`, `evaluate.py`, `Obelisk/Readings/ProductChannel.lean`)
under the `n`-bin fine pooled sensor `R = finePooled n`:

1. **`FlatMeridian(n)` (all `n ≥ 1`, all finite `g : Rat`):**
   * `flat_iter_autonomous`: `R L_flat(g)^k = K_ax^k R` for every `k : Nat`, every `g : Rat`.
   * `flat_blind_iff_ker_R`: the dynamic blind space equals `ker R` identically.
   * `finePooled_diagEmbed`: `R` is surjective onto `Fin n → Rat` (rank `n`, so `dim ker R = n²`).
2. **`MatchedCylinder(n)` (all `n ≥ 2`, `g = 0`):**
   * `cylR_cylL_decomp` and `cylMargI_cylL_autonomous`: `R_cyl L_cyl = K_ax R_cyl + D_cyl`,
     with `D_cyl` factoring through the autonomously evolving depth marginal `m(u)`.
   * `cylinder_blind_iff_zero_marginals` and `cylinder_rank_freezes`: a cylinder state is dark
     through order `1` iff both marginals vanish (the `(n − 1)²`-dimensional `Hidden` space), iff
     it is dynamically blind at all orders `r : Nat`.
   * `cylinder_first_rung_surjective`: `D_cyl` maps `ker R_cyl` onto the full `(n − 1)`-dimensional
     bond space, so the observability rank jumps from `n` to `2n − 1` at `k = 1` and freezes.
3. **`Cone3D(n)` first rung & parity (all `n ≥ 2`, `g = 0`):**
   * `finePooled_L0_cone_decomp`, `sumTo_coneD_zero`, `bondCoord_coneD`: `R L₀ = K_ax R + D`,
     exact bond coordinates of the grid defect `D`.
   * `cone_first_rung_odd_surjective`: mirror-odd diagonal partner differences span all `n − 1`
     bond directions inside `ker R`, giving `rank [R; R L₀] = 2n − 1`.
   * `cone_even_ker_dark_order1`: every mirror-even state in `ker R` is dark through order `1`.
4. **`Cone3D(n)` plaquette propagation (all `n ≥ 2`, `g = 0`):**
   * `extPlaq_propagates` and `intPlaq_propagates`: every same-sheet plaquette at distance `d`
     from the diagonal seal is invisible to `R L₀^r` for all `r ≤ d` and strictly visible at order
     `d + 1`.
5. **`Cone3D(n)` even order-2 full closure (all `n ≥ 2`, `g = 0`):**
   * `evenDiag_even_kerR`, `evenDiag_dark_order1`, `bondCoord_coneD_L0_evenDiag`: the `n − 1`
     mirror-even diagonal diamonds `evenDiag k` (`0 ≤ k ≤ n − 2`) lie in `ker R ∩ ker(R L₀)` and
     have an exact tridiagonal order-2 bond matrix.
   * `even_order2_full_rank`: for every `n ≥ 2`, the `n − 1` order-2 bond vectors of
     `evenDiag 0, …, evenDiag (n − 2)` are linearly independent, proving the order-2 image of the
     even part of `ker R` has exact rank `n − 1` for **every `n ≥ 2`**.
   * `evenclosure_quartic_residual`: also formalizes `evenclosure/CLOSURE.md`'s positive quartic
     boundary-elimination residual `(48m⁴ + 544m³ + 2152m² + 3416m + 1779) / … > 0` (`n = m + 5`).
-/
namespace Obelisk.Readings.Observability

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel

/-! ## 0. Shared arithmetic & bond-coordinate helpers -/

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have : (a * b) * b⁻¹ = 0 := by rw [h]; grind
  have hb1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb
  have ha0 : a = 0 := by
    calc a = a * 1 := by grind
      _ = a * (b * b⁻¹) := by rw [hb1]
      _ = (a * b) * b⁻¹ := by grind
      _ = 0 := this
  exact ha ha0

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hbne : b ≠ 0 := by grind
  have hmul : (a / b) * b = a := by
    rw [Rat.div_def]
    calc a * b⁻¹ * b = a * (b⁻¹ * b) := by grind
      _ = a * (b * b⁻¹) := by grind
      _ = a * 1 := by rw [Rat.mul_inv_cancel b hbne]
      _ = a := by grind
  by_cases h : 0 < a / b
  · exact h
  · exfalso
    have hnn : 0 ≤ (-(a / b)) * b := by
      by_cases hz : a / b = 0
      · rw [hz]; grind
      · exact Rat.le_of_lt (Rat.mul_pos (by grind) hb)
    grind

private theorem rat_div_mul_cancel (a b : Rat) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def]
  calc a * b⁻¹ * b = a * (b * b⁻¹) := by grind
    _ = a * 1 := by rw [Rat.mul_inv_cancel b hb]
    _ = a := by grind

private theorem rat_neg_div (a b : Rat) (hb : b ≠ 0) : - (a / b) = (-a) / b := by
  have h1 := rat_div_mul_cancel a b hb
  have h2 := rat_div_mul_cancel (-a) b hb
  have hdiff : (- (a / b) - (-a) / b) * b = 0 := by grind
  by_cases heq : - (a / b) = (-a) / b
  · exact heq
  · exfalso; exact rat_mul_ne_zero (by grind) hb hdiff

private theorem rat_div_div (a b c : Rat) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := rat_mul_ne_zero hb hc
  have h1 := rat_div_mul_cancel (a / b) c hc
  have h2 := rat_div_mul_cancel a b hb
  have h3 := rat_div_mul_cancel a (b * c) hbc
  have hmul : ((a / b) / c) * (b * c) = (a / (b * c)) * (b * c) := by
    calc ((a / b) / c) * (b * c) = (((a / b) / c) * c) * b := by grind
      _ = (a / b) * b := by rw [h1]
      _ = a := h2
      _ = (a / (b * c)) * (b * c) := h3.symm
  have hdiff : ((a / b) / c - a / (b * c)) * (b * c) = 0 := by grind
  by_cases heq : (a / b) / c = a / (b * c)
  · exact heq
  · exfalso; exact rat_mul_ne_zero (by grind) hbc hdiff

private theorem rat_div_mul_div (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := rat_mul_ne_zero hb hd
  have h1 := rat_div_mul_cancel a b hb
  have h2 := rat_div_mul_cancel c d hd
  have h3 := rat_div_mul_cancel (a * c) (b * d) hbd
  have hmul : ((a / b) * (c / d)) * (b * d) = ((a * c) / (b * d)) * (b * d) := by
    calc ((a / b) * (c / d)) * (b * d) = ((a / b) * b) * ((c / d) * d) := by grind
      _ = a * c := by rw [h1, h2]
      _ = ((a * c) / (b * d)) * (b * d) := h3.symm
  have hdiff : ((a / b) * (c / d) - (a * c) / (b * d)) * (b * d) = 0 := by grind
  by_cases heq : (a / b) * (c / d) = (a * c) / (b * d)
  · exact heq
  · exfalso; exact rat_mul_ne_zero (by grind) hbd hdiff

private theorem rat_neg_div_eq_of_eq (a b : Rat) (hb : b ≠ 0) :
    (-a) / b = - (a / b) := (rat_neg_div a b hb).symm

/-- Negative prefix-sum bond coordinate `c_j(f) = −Σ_{l ≤ j} f l` (`0 ≤ j < n − 1`). -/
def bondCoord (f : Nat → Rat) (j : Nat) : Rat :=
  - sumTo (j + 1) f

theorem bondCoord_congr (f g : Nat → Rat) (j : Nat) (h : ∀ k, k ≤ j → f k = g k) :
    bondCoord f j = bondCoord g j := by
  unfold bondCoord
  congr 1
  exact sumTo_congr (j + 1) f g (fun k hk => h k (by omega))

theorem bondCoord_add (f g : Nat → Rat) (j : Nat) :
    bondCoord (fun k => f k + g k) j = bondCoord f j + bondCoord g j := by
  unfold bondCoord
  rw [sumTo_add_eq]
  grind

theorem bondCoord_sub (f g : Nat → Rat) (j : Nat) :
    bondCoord (fun k => f k - g k) j = bondCoord f j - bondCoord g j := by
  unfold bondCoord
  rw [sumTo_sub_eq]
  grind

theorem bondCoord_mul (c : Rat) (f : Nat → Rat) (j : Nat) :
    bondCoord (fun k => c * f k) j = c * bondCoord f j := by
  unfold bondCoord
  rw [sumTo_mul]
  grind

theorem sumTo_eq_sumRange_zero (m : Nat) (f : Nat → Rat) :
    sumTo m f = sumRange 0 m f := by
  unfold sumRange
  apply sumTo_congr; intro k _
  rw [Nat.zero_add]

theorem sumTo_K1D_zero (ring : Bool) (n : Nat) (u : Nat → Rat) :
    sumTo n (K1D ring n u) = 0 := by
  cases n with
  | zero => rfl
  | succ n' =>
    rw [sumTo_eq_sumRange_zero,
        sumRange_K1D_telescope ring (n' + 1) 0 (n' + 1) (Nat.succ_pos n') (by omega) u]
    simp

theorem bondCoord_K1D (ring : Bool) (n : Nat) (u : Nat → Rat) (j : Nat) (hj : j + 1 < n) :
    bondCoord (K1D ring n u) j = flux1D ring u j := by
  unfold bondCoord
  rw [sumTo_eq_sumRange_zero,
      sumRange_K1D_telescope ring n 0 (j + 1) (Nat.succ_pos j) (by omega) u]
  have h1 : ¬ (0 < 0) := Nat.lt_irrefl 0
  have h2 : 0 + (j + 1) < n := by omega
  have h3 : 0 + (j + 1) - 1 = j := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  grind

/-- A mean-zero vector on `0 .. n − 1` whose `n − 1` bond coordinates vanish is identically zero. -/
theorem mean_zero_eq_zero_of_bondCoord_zero (n : Nat) (f : Nat → Rat)
    (hsum : sumTo n f = 0)
    (hb : ∀ j, j + 1 < n → bondCoord f j = 0) :
    ∀ k, k < n → f k = 0 := by
  have hpref : ∀ m, m ≤ n → sumTo m f = 0 := by
    intro m hm
    cases m with
    | zero => rfl
    | succ m' =>
      by_cases hlt : m' + 1 < n
      · have hbm := hb m' hlt
        unfold bondCoord at hbm
        grind
      · have heq : m' + 1 = n := by omega
        rw [heq]; exact hsum
  intro k hk
  have h1 := hpref (k + 1) (by omega)
  have h0 := hpref k (by omega)
  rw [sumTo] at h1
  grind

theorem exists_ne_zero_of_bondCoord_ne_zero (n : Nat) (f : Nat → Rat) (j : Nat)
    (hj : j + 1 < n) (hb : bondCoord f j ≠ 0) :
    ∃ k, k < n ∧ f k ≠ 0 := by
  by_cases hall : ∃ k, k < n ∧ f k ≠ 0
  · exact hall
  · exfalso
    apply hb
    unfold bondCoord
    have hz : sumTo (j + 1) f = 0 := sumTo_zero (j + 1) f (fun k hk => by
      by_cases hfk : f k = 0
      · exact hfk
      · exact absurd ⟨k, by omega, hfk⟩ hall)
    rw [hz]; grind

/-! ## 1. `FlatMeridian(n)` (all `n ≥ 1`, all finite `g : Rat`) -/

/-- Iterate the 1D reflecting/radial path generator `K1D ring n`. -/
def iterK1D (ring : Bool) (n : Nat) : Nat → (Nat → Rat) → (Nat → Rat)
  | 0, u => u
  | k + 1, u => K1D ring n (iterK1D ring n k u)

theorem K1D_congr (ring : Bool) (n : Nat) (u v : Nat → Rat)
    (h : ∀ c, c < n → u c = v c) (k : Nat) :
    K1D ring n u k = K1D ring n v k := by
  by_cases hk : k < n
  · rw [K1D_eq_sum_col ring n u k hk, K1D_eq_sum_col ring n v k hk]
    apply sumTo_congr; intro c hc
    rw [h c hc]
  · unfold K1D; simp [hk]

/-- **FlatMeridian iterated law (`R L_flat(g)^k = K_ax^k R` for every `n`, every `g`, every `k`).** -/
theorem flat_iter_autonomous (n : Nat) (g : Rat) (v : Vec) (k : Nat) (b : Nat) :
    finePooled n (iterOp (Lg false n g) k v) b = iterK1D false n k (finePooled n v) b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [iterOp, iterK1D]
    rw [P3_flat_autonomous]
    exact K1D_congr false n _ _ (fun c _ => ih c) b

/-- **FlatMeridian dynamic blind space = `ker R` (all `n ≥ 1`, all finite `g : Rat`).** -/
theorem flat_blind_iff_ker_R (n : Nat) (g : Rat) (v : Vec) :
    (∀ k b, b < n → finePooled n (iterOp (Lg false n g) k v) b = 0) ↔
      (∀ b, b < n → finePooled n v b = 0) := by
  constructor
  · intro h b hb
    exact h 0 b hb
  · intro h k b _
    exact P3_flat_all_orders_zero n g v h k b

/-- Embed a sensor profile `u : Nat → Rat` onto the exterior diagonal `(E, i, i)`. -/
def diagEmbed (u : Nat → Rat) : Vec :=
  fun s i j => if s = Side.E ∧ i = j then u i else 0

/-- Surjectivity of `R = finePooled n` onto `0 .. n − 1` (`rank R = n`, hence `dim ker R = n²`). -/
theorem finePooled_diagEmbed (n : Nat) (u : Nat → Rat) (k : Nat) (hk : k < n) :
    finePooled n (diagEmbed u) k = u k := by
  have hmI : margI n (diagEmbed u) k = u k := by
    unfold margI
    simp only [hk, ↓reduceIte]
    rw [sumTo_single n k _ hk (fun j _ hne => by
      have hne' : k ≠ j := fun h => hne h.symm
      have hIE : Side.I ≠ Side.E := by decide
      simp [diagEmbed, hne', hIE])]
    have hIE : Side.I ≠ Side.E := by decide
    simp [diagEmbed, hIE]
  have hmJ : margJ n (diagEmbed u) k = u k := by
    unfold margJ
    simp only [hk, ↓reduceIte]
    rw [sumTo_single n k _ hk (fun i _ hne => by
      have hIE : Side.I ≠ Side.E := by decide
      simp [diagEmbed, hne, hIE])]
    have hIE : Side.I ≠ Side.E := by decide
    simp [diagEmbed, hIE]
  unfold finePooled
  rw [hmI, hmJ]
  grind

/-! ## 2. `MatchedCylinder(n)` (all `n ≥ 2`, `g = 0`): rank freezes at `2n − 1`, blind dim `(n − 1)²` -/

/-- Amount vector on the `n × n` cylinder grid `0 ≤ i, j < n`. -/
abbrev CylGrid := Nat → Nat → Rat

def cylZero : CylGrid := fun _ _ => 0
def cylAdd (u v : CylGrid) : CylGrid := fun i j => u i j + v i j
def cylScale (c : Rat) (u : CylGrid) : CylGrid := fun i j => c * u i j
def cylUnit (i₀ j₀ : Nat) : CylGrid := fun i j => if i = i₀ ∧ j = j₀ then 1 else 0

def cylDipole (i₁ j₁ i₂ j₂ : Nat) (rate : Rat) : CylGrid :=
  cylAdd (cylScale rate (cylUnit i₂ j₂)) (cylScale (-rate) (cylUnit i₁ j₁))

/-- Depth (`i`) marginal on `MatchedCylinder(n)`. -/
def cylMargI (n : Nat) (u : CylGrid) (i : Nat) : Rat :=
  if i < n then sumTo n (fun j => u i j) else 0

/-- Radius (`j`) marginal on `MatchedCylinder(n)`. -/
def cylMargJ (n : Nat) (u : CylGrid) (j : Nat) : Rat :=
  if j < n then sumTo n (fun i => u i j) else 0

/-- Fine pooled sensor `R_cyl` on `MatchedCylinder(n)`. -/
def cylR (n : Nat) (u : CylGrid) (k : Nat) : Rat :=
  (1 / 2 : Rat) * (cylMargI n u k + cylMargJ n u k)

/-- Column of the `MatchedCylinder(n)` generator `L_cyl` (`g = 0`): radial rates `radUp/radDn true`,
vertical rate `1`, no diagonal seal or half-volumes. -/
def cylColL (n i j : Nat) : CylGrid :=
  cylAdd
    (cylAdd
      (if i + 1 < n then cylDipole i j (i + 1) j (radUp true i) else cylZero)
      (if 0 < i then cylDipole i j (i - 1) j (radDn true i) else cylZero))
    (cylAdd
      (if j + 1 < n then cylDipole i j i (j + 1) 1 else cylZero)
      (if 0 < j then cylDipole i j i (j - 1) 1 else cylZero))

/-- Transport generator `L_cyl` on `MatchedCylinder(n)`. -/
def cylL (n : Nat) (u : CylGrid) : CylGrid :=
  fun i' j' => sumTo n (fun i => sumTo n (fun j => u i j * cylColL n i j i' j'))

/-- Iterated cylinder generator `L_cyl^r`. -/
def iterCylL (n : Nat) : Nat → CylGrid → CylGrid
  | 0, u => u
  | r + 1, u => cylL n (iterCylL n r u)

/-- Cylinder defect `D_cyl u = ½ (K_rad − K_ax) (cylMargI u)`. -/
def cylD (n : Nat) (u : CylGrid) (k : Nat) : Rat :=
  (1 / 2 : Rat) * (K1D true n (cylMargI n u) k - K1D false n (cylMargI n u) k)

theorem cylMargI_add (n : Nat) (u v : CylGrid) (i : Nat) :
    cylMargI n (cylAdd u v) i = cylMargI n u i + cylMargI n v i := by
  unfold cylMargI cylAdd
  split
  · exact sumTo_add_eq n _ _
  · grind

theorem cylMargJ_add (n : Nat) (u v : CylGrid) (j : Nat) :
    cylMargJ n (cylAdd u v) j = cylMargJ n u j + cylMargJ n v j := by
  unfold cylMargJ cylAdd
  split
  · exact sumTo_add_eq n _ _
  · grind

theorem cylMargI_zero (n i : Nat) : cylMargI n cylZero i = 0 := by
  unfold cylMargI cylZero
  split
  · exact sumTo_zero n _ (fun _ _ => rfl)
  · rfl

theorem cylMargJ_zero (n j : Nat) : cylMargJ n cylZero j = 0 := by
  unfold cylMargJ cylZero
  split
  · exact sumTo_zero n _ (fun _ _ => rfl)
  · rfl

theorem cylMargI_unit (n i₀ j₀ : Nat) (hi₀ : i₀ < n) (hj₀ : j₀ < n) (r : Nat) (hr : r < n) :
    cylMargI n (cylUnit i₀ j₀) r = if i₀ = r then 1 else 0 := by
  unfold cylMargI
  simp only [hr, ↓reduceIte]
  by_cases hri : i₀ = r
  · subst hri
    rw [sumTo_single n j₀ _ hj₀ (fun j _ hne => by simp [cylUnit, hne])]
    simp [cylUnit]
  · simp only [hri, ↓reduceIte]
    apply sumTo_zero; intro j _
    have hne : r ≠ i₀ := fun h => hri h.symm
    simp [cylUnit, hne]

theorem cylMargJ_unit (n i₀ j₀ : Nat) (hi₀ : i₀ < n) (hj₀ : j₀ < n) (c : Nat) (hc : c < n) :
    cylMargJ n (cylUnit i₀ j₀) c = if j₀ = c then 1 else 0 := by
  unfold cylMargJ
  simp only [hc, ↓reduceIte]
  by_cases hcj : j₀ = c
  · subst hcj
    rw [sumTo_single n i₀ _ hi₀ (fun i _ hne => by simp [cylUnit, hne])]
    simp [cylUnit]
  · simp only [hcj, ↓reduceIte]
    apply sumTo_zero; intro i _
    have hne : c ≠ j₀ := fun h => hcj h.symm
    simp [cylUnit, hne]

theorem cylMargI_dipole (n i₁ j₁ i₂ j₂ : Nat) (hi₁ : i₁ < n) (hj₁ : j₁ < n)
    (hi₂ : i₂ < n) (hj₂ : j₂ < n) (rate : Rat) (r : Nat) (hr : r < n) :
    cylMargI n (cylDipole i₁ j₁ i₂ j₂ rate) r =
      rate * ((if i₂ = r then 1 else 0) - (if i₁ = r then 1 else 0)) := by
  unfold cylDipole
  rw [cylMargI_add]
  have hscale : ∀ c w, cylMargI n (cylScale c w) r = c * cylMargI n w r := by
    intro c w; unfold cylMargI cylScale; simp only [hr, ↓reduceIte]; exact sumTo_mul n c _
  rw [hscale, hscale, cylMargI_unit n i₂ j₂ hi₂ hj₂ r hr, cylMargI_unit n i₁ j₁ hi₁ hj₁ r hr]
  grind

theorem cylMargJ_dipole (n i₁ j₁ i₂ j₂ : Nat) (hi₁ : i₁ < n) (hj₁ : j₁ < n)
    (hi₂ : i₂ < n) (hj₂ : j₂ < n) (rate : Rat) (c : Nat) (hc : c < n) :
    cylMargJ n (cylDipole i₁ j₁ i₂ j₂ rate) c =
      rate * ((if j₂ = c then 1 else 0) - (if j₁ = c then 1 else 0)) := by
  unfold cylDipole
  rw [cylMargJ_add]
  have hscale : ∀ a w, cylMargJ n (cylScale a w) c = a * cylMargJ n w c := by
    intro a w; unfold cylMargJ cylScale; simp only [hc, ↓reduceIte]; exact sumTo_mul n a _
  rw [hscale, hscale, cylMargJ_unit n i₂ j₂ hi₂ hj₂ c hc, cylMargJ_unit n i₁ j₁ hi₁ hj₁ c hc]
  grind

theorem cylMargI_colL (n i j : Nat) (hi : i < n) (hj : j < n) (r : Nat) (hr : r < n) :
    cylMargI n (cylColL n i j) r = colK1D true n i r := by
  unfold cylColL
  simp only [cylMargI_add]
  have t1 : cylMargI n (if i + 1 < n then cylDipole i j (i + 1) j (radUp true i) else cylZero) r =
      if i + 1 < n then radUp true i * ((if i + 1 = r then 1 else 0) - (if i = r then 1 else 0)) else 0 := by
    by_cases h1 : i + 1 < n
    · simp only [h1, ↓reduceIte]
      exact cylMargI_dipole n i j (i + 1) j hi hj h1 hj _ r hr
    · simp [h1, cylMargI_zero]
  have t2 : cylMargI n (if 0 < i then cylDipole i j (i - 1) j (radDn true i) else cylZero) r =
      if 0 < i then radDn true i * ((if i - 1 = r then 1 else 0) - (if i = r then 1 else 0)) else 0 := by
    by_cases h2 : 0 < i
    · simp only [h2, ↓reduceIte]
      exact cylMargI_dipole n i j (i - 1) j hi hj (by omega) hj _ r hr
    · simp [h2, cylMargI_zero]
  have t3 : cylMargI n (if j + 1 < n then cylDipole i j i (j + 1) 1 else cylZero) r = 0 := by
    by_cases h3 : j + 1 < n
    · simp only [h3, ↓reduceIte]
      rw [cylMargI_dipole n i j i (j + 1) hi hj hi h3 _ r hr]; grind
    · simp [h3, cylMargI_zero]
  have t4 : cylMargI n (if 0 < j then cylDipole i j i (j - 1) 1 else cylZero) r = 0 := by
    by_cases h4 : 0 < j
    · simp only [h4, ↓reduceIte]
      rw [cylMargI_dipole n i j i (j - 1) hi hj hi (by omega) _ r hr]; grind
    · simp [h4, cylMargI_zero]
  rw [t1, t2, t3, t4]
  unfold colK1D
  grind

theorem cylMargJ_colL (n i j : Nat) (hi : i < n) (hj : j < n) (c : Nat) (hc : c < n) :
    cylMargJ n (cylColL n i j) c = colK1D false n j c := by
  unfold cylColL
  simp only [cylMargJ_add]
  have t1 : cylMargJ n (if i + 1 < n then cylDipole i j (i + 1) j (radUp true i) else cylZero) c = 0 := by
    by_cases h1 : i + 1 < n
    · simp only [h1, ↓reduceIte]
      rw [cylMargJ_dipole n i j (i + 1) j hi hj h1 hj _ c hc]; grind
    · simp [h1, cylMargJ_zero]
  have t2 : cylMargJ n (if 0 < i then cylDipole i j (i - 1) j (radDn true i) else cylZero) c = 0 := by
    by_cases h2 : 0 < i
    · simp only [h2, ↓reduceIte]
      rw [cylMargJ_dipole n i j (i - 1) j hi hj (by omega) hj _ c hc]; grind
    · simp [h2, cylMargJ_zero]
  have t3 : cylMargJ n (if j + 1 < n then cylDipole i j i (j + 1) 1 else cylZero) c =
      if j + 1 < n then ((if j + 1 = c then 1 else 0) - (if j = c then 1 else 0)) else 0 := by
    by_cases h3 : j + 1 < n
    · simp only [h3, ↓reduceIte]
      rw [cylMargJ_dipole n i j i (j + 1) hi hj hi h3 _ c hc]; grind
    · simp [h3, cylMargJ_zero]
  have t4 : cylMargJ n (if 0 < j then cylDipole i j i (j - 1) 1 else cylZero) c =
      if 0 < j then ((if j - 1 = c then 1 else 0) - (if j = c then 1 else 0)) else 0 := by
    by_cases h4 : 0 < j
    · simp only [h4, ↓reduceIte]
      rw [cylMargJ_dipole n i j i (j - 1) hi hj hi (by omega) _ c hc]; grind
    · simp [h4, cylMargJ_zero]
  rw [t1, t2, t3, t4]
  unfold colK1D radUp radDn
  simp only [Bool.false_eq_true, ↓reduceIte]
  grind

/-- **Cylinder depth marginal evolves autonomously (`m(L_cyl u) = K_rad m(u)`).** -/
theorem cylMargI_cylL_autonomous (n : Nat) (u : CylGrid) (r : Nat) :
    cylMargI n (cylL n u) r = K1D true n (cylMargI n u) r := by
  by_cases hr : r < n
  · unfold cylMargI cylL
    simp only [hr, ↓reduceIte]
    rw [sumTo_comm]
    have h1 : sumTo n (fun i => sumTo n (fun j' => sumTo n (fun j => u i j * cylColL n i j r j'))) =
        sumTo n (fun i => sumTo n (fun j => u i j * colK1D true n i r)) := by
      apply sumTo_congr; intro i hi
      rw [sumTo_comm]
      apply sumTo_congr; intro j hj
      rw [sumTo_mul]
      have hcol := cylMargI_colL n i j hi hj r hr
      unfold cylMargI at hcol
      simp only [hr, ↓reduceIte] at hcol
      rw [hcol]
    rw [h1, K1D_eq_sum_col true n _ r hr]
    apply sumTo_congr; intro i hi
    simp only [hi, ↓reduceIte]
    have hmul : sumTo n (fun j => u i j * colK1D true n i r) =
        sumTo n (fun j => colK1D true n i r * u i j) :=
      sumTo_congr n _ _ (fun j _ => by grind)
    rw [hmul, sumTo_mul]
    grind
  · unfold cylMargI K1D; simp [hr]

theorem cylMargJ_cylL_autonomous (n : Nat) (u : CylGrid) (c : Nat) :
    cylMargJ n (cylL n u) c = K1D false n (cylMargJ n u) c := by
  by_cases hc : c < n
  · unfold cylMargJ cylL
    simp only [hc, ↓reduceIte]
    rw [sumTo_comm]
    have h1 : sumTo n (fun i => sumTo n (fun i' => sumTo n (fun j => u i j * cylColL n i j i' c))) =
        sumTo n (fun i => sumTo n (fun j => u i j * colK1D false n j c)) := by
      apply sumTo_congr; intro i hi
      rw [sumTo_comm]
      apply sumTo_congr; intro j hj
      rw [sumTo_mul]
      have hcol := cylMargJ_colL n i j hi hj c hc
      unfold cylMargJ at hcol
      simp only [hc, ↓reduceIte] at hcol
      rw [hcol]
    rw [h1, sumTo_comm, K1D_eq_sum_col false n _ c hc]
    apply sumTo_congr; intro j hj
    simp only [hj, ↓reduceIte]
    have hmul : sumTo n (fun i => u i j * colK1D false n j c) =
        sumTo n (fun i => colK1D false n j c * u i j) :=
      sumTo_congr n _ _ (fun i _ => by grind)
    rw [hmul, sumTo_mul]
    grind
  · unfold cylMargJ K1D; simp [hc]

/-- **Cylinder sensor-defect decomposition (`R_cyl L_cyl = K_ax R_cyl + D_cyl`).** -/
theorem cylR_cylL_decomp (n : Nat) (u : CylGrid) (k : Nat) :
    cylR n (cylL n u) k = K1D false n (cylR n u) k + cylD n u k := by
  unfold cylR cylD
  rw [cylMargI_cylL_autonomous, cylMargJ_cylL_autonomous]
  by_cases hk : k < n
  · rw [K1D_eq_sum_col false n (fun c => (1 / 2 : Rat) * (cylMargI n u c + cylMargJ n u c)) k hk,
        K1D_eq_sum_col false n (cylMargI n u) k hk,
        K1D_eq_sum_col false n (cylMargJ n u) k hk]
    have hlin : sumTo n (fun c => (1 / 2 : Rat) * (cylMargI n u c + cylMargJ n u c) * colK1D false n c k) =
        (1 / 2 : Rat) * (sumTo n (fun c => cylMargI n u c * colK1D false n c k) +
                         sumTo n (fun c => cylMargJ n u c * colK1D false n c k)) := by
      rw [← sumTo_add_eq, ← sumTo_mul]
      apply sumTo_congr; intro c _; grind
    rw [hlin]; grind
  · unfold K1D; simp [hk]

/-- Exact bond coordinate of the cylinder defect `D_cyl`:
`bondCoord (cylD n u) j = m_j / (2(2j+1)) + m_{j+1} / (2(2j+3))`. -/
theorem bondCoord_cylD (n : Nat) (u : CylGrid) (j : Nat) (hj : j + 1 < n) :
    bondCoord (cylD n u) j =
      cylMargI n u j / ((2 * (2 * j + 1) : Nat) : Rat) +
        cylMargI n u (j + 1) / ((2 * (2 * j + 3) : Nat) : Rat) := by
  unfold cylD
  rw [bondCoord_mul, bondCoord_sub, bondCoord_K1D true n _ j hj, bondCoord_K1D false n _ j hj]
  unfold flux1D radUp radDn
  simp only [↓reduceIte, Bool.false_eq_true]
  have hden1 : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  have hden2 : ((2 * (j + 1) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + 1) + 1 ≠ 0)
  have heq2 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  rw [heq2] at hden2 ⊢
  have h1 : ((2 * (j + 1) : Nat) : Rat) = ((2 * j + 1 : Nat) : Rat) + 1 := by push_cast; grind
  have h2 : ((2 * (j + 1) : Nat) : Rat) = ((2 * j + 3 : Nat) : Rat) - 1 := by push_cast; grind
  have d1 : ((2 * (2 * j + 1) : Nat) : Rat) = 2 * ((2 * j + 1 : Nat) : Rat) := by push_cast; grind
  have d2 : ((2 * (2 * j + 3) : Nat) : Rat) = 2 * ((2 * j + 3 : Nat) : Rat) := by push_cast; grind
  rw [d1, d2]
  have hf1 : ((2 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat) - 1 = 1 / ((2 * j + 1 : Nat) : Rat) := by
    rw [h1]; grind
  have hf2 : 1 - ((2 * (j + 1) : Nat) : Rat) / ((2 * j + 3 : Nat) : Rat) = 1 / ((2 * j + 3 : Nat) : Rat) := by
    rw [h2]; grind
  grind

/-- Alternating sum of odd integers: `Σ_{i < n} (−1)^i (2i + 1) = (−1)^{n−1} n`. -/
theorem sumTo_alt_odd (n : Nat) :
    sumTo n (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * ((2 * i + 1 : Nat) : Rat)) =
      if n % 2 = 1 then (n : Rat) else -(n : Rat) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo, ih]
    by_cases hpar : n % 2 = 0
    · have h1 : ¬ (n % 2 = 1) := by omega
      have h2 : (n + 1) % 2 = 1 := by omega
      rw [ite_eq_left hpar, ite_eq_right h1, ite_eq_left h2]
      push_cast; grind
    · have h1 : n % 2 = 1 := by omega
      have h2 : ¬ ((n + 1) % 2 = 1) := by omega
      rw [ite_eq_right hpar, ite_eq_left h1, ite_eq_right h2]
      push_cast; grind

/-- **MatchedCylinder exact blind-space characterization (all `n ≥ 2`, `g = 0`):**
a cylinder state is invisible through order `1` iff both its depth and radius marginals vanish
(the `(n − 1)²`-dimensional `Hidden` space). -/
theorem cylinder_blind_iff_zero_marginals (n : Nat) (hn : 2 ≤ n) (u : CylGrid) :
    (∀ k, k < n → cylR n u k = 0 ∧ cylR n (cylL n u) k = 0) ↔
      (∀ i, i < n → cylMargI n u i = 0 ∧ cylMargJ n u i = 0) := by
  constructor
  · intro h
    have hR : ∀ k, k < n → cylR n u k = 0 := fun k hk => (h k hk).1
    have hD : ∀ k, k < n → cylD n u k = 0 := by
      intro k hk
      have hRL := (h k hk).2
      rw [cylR_cylL_decomp, K1D_zero_of_zero false n _ hR] at hRL
      grind
    have hrec : ∀ j, j + 1 < n →
        cylMargI n u (j + 1) / ((2 * j + 3 : Nat) : Rat) =
          - (cylMargI n u j / ((2 * j + 1 : Nat) : Rat)) := by
      intro j hj
      have hbj : bondCoord (cylD n u) j = 0 := by
        unfold bondCoord
        rw [sumTo_zero (j + 1) _ (fun k hk => hD k (by omega))]; grind
      rw [bondCoord_cylD n u j hj] at hbj
      have d1 : ((2 * (2 * j + 1) : Nat) : Rat) = 2 * ((2 * j + 1 : Nat) : Rat) := by push_cast; grind
      have d2 : ((2 * (2 * j + 3) : Nat) : Rat) = 2 * ((2 * j + 3 : Nat) : Rat) := by push_cast; grind
      rw [d1, d2] at hbj
      have hden1 : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
      have hden2 : ((2 * j + 3 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 3 ≠ 0)
      grind
    have hrho : ∀ i, i < n →
        cylMargI n u i =
          (if i % 2 = 0 then (1 : Rat) else -1) * ((2 * i + 1 : Nat) : Rat) * cylMargI n u 0 := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hstep := hrec i hi
        have hprev := ih (by omega)
        rw [hprev] at hstep
        have hden1 : ((2 * i + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * i + 1 ≠ 0)
        have hden2 : ((2 * i + 3 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * i + 3 ≠ 0)
        have heq3 : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
        rw [heq3]
        by_cases hpar : i % 2 = 0
        · have hpar' : ¬ ((i + 1) % 2 = 0) := by omega
          simp only [hpar, hpar', ↓reduceIte] at hstep ⊢
          grind
        · have hpar' : (i + 1) % 2 = 0 := by omega
          simp only [hpar, hpar', ↓reduceIte] at hstep ⊢
          grind
    -- From R u = 0 we get cylMargJ = - cylMargI, hence sumTo n (cylMargI n u) = 0.
    have hsum_eq : sumTo n (cylMargI n u) = sumTo n (cylMargJ n u) := by
      unfold cylMargI cylMargJ
      have hL : sumTo n (fun i => if i < n then sumTo n (fun j => u i j) else 0) =
          sumTo n (fun i => sumTo n (fun j => u i j)) :=
        sumTo_congr n _ _ (fun i hi => by simp [hi])
      have hR' : sumTo n (fun j => if j < n then sumTo n (fun i => u i j) else 0) =
          sumTo n (fun j => sumTo n (fun i => u i j)) :=
        sumTo_congr n _ _ (fun j hj => by simp [hj])
      rw [hL, hR', sumTo_comm]
    have hsum_add : sumTo n (cylMargI n u) + sumTo n (cylMargJ n u) = 0 := by
      rw [← sumTo_add_eq]
      apply sumTo_zero; intro k hk
      have hRk := hR k hk
      unfold cylR at hRk
      grind
    have hsumI : sumTo n (cylMargI n u) = 0 := by grind
    have hsum_rho : sumTo n (cylMargI n u) =
        cylMargI n u 0 * (if n % 2 = 1 then (n : Rat) else -(n : Rat)) := by
      rw [← sumTo_alt_odd n, ← sumTo_mul]
      apply sumTo_congr; intro i hi
      rw [hrho i hi]; grind
    rw [hsum_rho] at hsumI
    have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hm0 : cylMargI n u 0 = 0 := by
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte] at hsumI; grind
      · simp only [hodd, ↓reduceIte] at hsumI; grind
    intro i hi
    have hmi : cylMargI n u i = 0 := by rw [hrho i hi, hm0]; grind
    have hRi := hR i hi
    unfold cylR at hRi
    exact ⟨hmi, by grind⟩
  · intro hm k hk
    have hR : ∀ c, c < n → cylR n u c = 0 := fun c hc => by
      unfold cylR; rw [(hm c hc).1, (hm c hc).2]; grind
    refine ⟨hR k hk, ?_⟩
    rw [cylR_cylL_decomp, K1D_zero_of_zero false n _ hR]
    unfold cylD
    rw [K1D_zero_of_zero true n _ (fun c hc => (hm c hc).1),
        K1D_zero_of_zero false n _ (fun c hc => (hm c hc).1)]
    grind

/-- **MatchedCylinder rank freeze (all `n ≥ 2`, `g = 0`):**
the dynamic blind space equals `ker R_cyl ∩ ker (R_cyl L_cyl)` — no derivative after order `1`
ever adds a new direction. -/
theorem cylinder_rank_freezes (n : Nat) (hn : 2 ≤ n) (u : CylGrid) :
    (∀ k, k < n → cylR n u k = 0 ∧ cylR n (cylL n u) k = 0) ↔
      (∀ r k, k < n → cylR n (iterCylL n r u) k = 0) := by
  constructor
  · intro h
    have hm0 := (cylinder_blind_iff_zero_marginals n hn u).mp h
    have hiter : ∀ r i, i < n →
        cylMargI n (iterCylL n r u) i = 0 ∧ cylMargJ n (iterCylL n r u) i = 0 := by
      intro r
      induction r with
      | zero => exact hm0
      | succ r ih =>
        intro i _
        simp only [iterCylL]
        rw [cylMargI_cylL_autonomous, cylMargJ_cylL_autonomous,
            K1D_zero_of_zero true n _ (fun c hc => (ih c hc).1),
            K1D_zero_of_zero false n _ (fun c hc => (ih c hc).2)]
        exact ⟨rfl, rfl⟩
    intro r k hk
    unfold cylR
    rw [(hiter r k hk).1, (hiter r k hk).2]; grind
  · intro h k hk
    exact ⟨h 0 k hk, h 1 k hk⟩

/-- Recursive solution `m_0, …, m_{n-1}` to `m_j/(2(2j+1)) + m_{j+1}/(2(2j+3)) = β_j` starting at `m_0 = 0`. -/
def cylMargSol (β : Nat → Rat) : Nat → Rat
  | 0 => 0
  | j + 1 => ((2 * (2 * j + 3) : Nat) : Rat) *
      (β j - cylMargSol β j / ((2 * (2 * j + 1) : Nat) : Rat))

/-- Mean-zero depth profile `m` hitting any prescribed bond vector `β` on `0 .. n − 2`. -/
def cylTargetMarg (n : Nat) (β : Nat → Rat) (i : Nat) : Rat :=
  let c0 : Rat := - sumTo n (cylMargSol β) / (if n % 2 = 1 then (n : Rat) else -(n : Rat))
  cylMargSol β i + (if i % 2 = 0 then (1 : Rat) else -1) * ((2 * i + 1 : Nat) : Rat) * c0

/-- Border-matrix cylinder witness with `cylMargI = m`, `cylMargJ = -m` (hence `cylR = 0`). -/
def cylBorderWitness (m : Nat → Rat) : CylGrid :=
  fun i j =>
    if 0 < i ∧ j = 0 then m i
    else if i = 0 ∧ 0 < j then - m j
    else 0

/-- **MatchedCylinder first-rung surjectivity (all `n ≥ 2`, `g = 0`):**
for every target bond vector `β`, there is a cylinder state `u ∈ ker R_cyl` whose first-order
defect `D_cyl u` hits `β` on all `n − 1` bonds (rank jumps from `n` to `2n − 1`). -/
theorem cylinder_first_rung_surjective (n : Nat) (hn : 2 ≤ n) (β : Nat → Rat) :
    ∃ u : CylGrid,
      (∀ k, k < n → cylR n u k = 0) ∧
      (∀ j, j + 1 < n → bondCoord (cylD n u) j = β j) := by
  let m := cylTargetMarg n β
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hden_n : (if n % 2 = 1 then (n : Rat) else -(n : Rat)) ≠ 0 := by
    by_cases h : n % 2 = 1
    · simp only [h, ↓reduceIte]; exact hn0
    · simp only [h, ↓reduceIte]; grind
  have hm_sum : sumTo n m = 0 := by
    show sumTo n (fun i => cylMargSol β i +
      (if i % 2 = 0 then (1 : Rat) else -1) * ((2 * i + 1 : Nat) : Rat) *
        (- sumTo n (cylMargSol β) / (if n % 2 = 1 then (n : Rat) else -(n : Rat)))) = 0
    rw [sumTo_add_eq]
    have hmul : sumTo n (fun i =>
        (if i % 2 = 0 then (1 : Rat) else -1) * ((2 * i + 1 : Nat) : Rat) *
          (- sumTo n (cylMargSol β) / (if n % 2 = 1 then (n : Rat) else -(n : Rat)))) =
        (- sumTo n (cylMargSol β) / (if n % 2 = 1 then (n : Rat) else -(n : Rat))) *
          sumTo n (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * ((2 * i + 1 : Nat) : Rat)) := by
      rw [← sumTo_mul]
      apply sumTo_congr; intro i _; grind
    rw [hmul, sumTo_alt_odd n]
    grind
  refine ⟨cylBorderWitness m, ?_, ?_⟩
  · have hI : ∀ i, i < n → cylMargI n (cylBorderWitness m) i = m i := by
      intro i hi
      unfold cylMargI
      simp only [hi, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        have hn1 : n = 1 + (n - 1) := by omega
        have hcongr : sumTo n (fun j => cylBorderWitness m 0 j) =
            sumTo n (fun j => if j = 0 then (0 : Rat) else - m j) := by
          apply sumTo_congr; intro j _
          unfold cylBorderWitness
          by_cases hj0 : j = 0
          · subst hj0; simp
          · have hjpos : 0 < j := by omega
            simp [hj0, hjpos]
        rw [hcongr]
        have hsum_m : sumTo n (fun j => if j = 0 then (0 : Rat) else - m j) + (- m 0) =
            - sumTo n m := by
          have hshift : sumTo n (fun j => - m j) = - sumTo n m := by
            have : (fun j => - m j) = (fun j => (-1 : Rat) * m j) := by funext j; grind
            rw [this, sumTo_mul]; grind
          rw [← hshift]
          have hadd : sumTo n (fun j => (if j = 0 then (0 : Rat) else - m j) + (if j = 0 then - m 0 else 0)) =
              sumTo n (fun j => - m j) := by
            apply sumTo_congr; intro j _; split <;> grind
          have hs2 : sumTo n (fun j => if j = 0 then - m 0 else 0) = - m 0 := by
            rw [sumTo_single n 0 _ (by omega) (fun j _ hne => by simp [hne])]; simp
          rw [← hadd, sumTo_add_eq, hs2]
        rw [hm_sum] at hsum_m
        grind
      · rw [sumTo_single n 0 _ (by omega) (fun j _ hne => by
          unfold cylBorderWitness
          have h1 : ¬ (0 < i ∧ j = 0) := by omega
          simp [h1, hi0])]
        have hipos : 0 < i := by omega
        simp [cylBorderWitness, hipos]
    have hJ : ∀ j, j < n → cylMargJ n (cylBorderWitness m) j = - m j := by
      intro j hj
      unfold cylMargJ
      simp only [hj, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0
        have hcongr : sumTo n (fun i => cylBorderWitness m i 0) =
            sumTo n (fun i => if i = 0 then (0 : Rat) else m i) := by
          apply sumTo_congr; intro i _
          unfold cylBorderWitness
          by_cases hi0 : i = 0
          · subst hi0; simp
          · have hipos : 0 < i := by omega
            simp [hi0, hipos]
        rw [hcongr]
        have hsum_m : sumTo n (fun i => if i = 0 then (0 : Rat) else m i) + m 0 = sumTo n m := by
          have hadd : sumTo n (fun i => (if i = 0 then (0 : Rat) else m i) + (if i = 0 then m 0 else 0)) =
              sumTo n m := by
            apply sumTo_congr; intro i _; split <;> grind
          have hs2 : sumTo n (fun i => if i = 0 then m 0 else 0) = m 0 := by
            rw [sumTo_single n 0 _ (by omega) (fun i _ hne => by simp [hne])]; simp
          rw [← hadd, sumTo_add_eq, hs2]
        rw [hm_sum] at hsum_m
        grind
      · rw [sumTo_single n 0 _ (by omega) (fun i _ hne => by
          unfold cylBorderWitness
          have h1 : ¬ (0 < i ∧ j = 0) := by omega
          simp [h1, hne])]
        have hjpos : 0 < j := by omega
        simp [cylBorderWitness, hjpos]
    intro k hk
    unfold cylR
    rw [hI k hk, hJ k hk]
    grind
  · have hI : ∀ i, i < n → cylMargI n (cylBorderWitness m) i = m i := by
      intro i hi
      unfold cylMargI
      simp only [hi, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        have hcongr : sumTo n (fun j => cylBorderWitness m 0 j) =
            sumTo n (fun j => if j = 0 then (0 : Rat) else - m j) := by
          apply sumTo_congr; intro j _
          unfold cylBorderWitness
          by_cases hj0 : j = 0
          · subst hj0; simp
          · have hjpos : 0 < j := by omega
            simp [hj0, hjpos]
        rw [hcongr]
        have hsum_m : sumTo n (fun j => if j = 0 then (0 : Rat) else - m j) + (- m 0) =
            - sumTo n m := by
          have hshift : sumTo n (fun j => - m j) = - sumTo n m := by
            have : (fun j => - m j) = (fun j => (-1 : Rat) * m j) := by funext j; grind
            rw [this, sumTo_mul]; grind
          rw [← hshift]
          have hadd : sumTo n (fun j => (if j = 0 then (0 : Rat) else - m j) + (if j = 0 then - m 0 else 0)) =
              sumTo n (fun j => - m j) := by
            apply sumTo_congr; intro j _; split <;> grind
          have hs2 : sumTo n (fun j => if j = 0 then - m 0 else 0) = - m 0 := by
            rw [sumTo_single n 0 _ (by omega) (fun j _ hne => by simp [hne])]; simp
          rw [← hadd, sumTo_add_eq, hs2]
        rw [hm_sum] at hsum_m
        grind
      · rw [sumTo_single n 0 _ (by omega) (fun j _ hne => by
          unfold cylBorderWitness
          have h1 : ¬ (0 < i ∧ j = 0) := by omega
          simp [h1, hi0])]
        have hipos : 0 < i := by omega
        simp [cylBorderWitness, hipos]
    intro j hj
    rw [bondCoord_cylD n _ j hj, hI j (by omega), hI (j + 1) hj]
    show cylTargetMarg n β j / ((2 * (2 * j + 1) : Nat) : Rat) +
      cylTargetMarg n β (j + 1) / ((2 * (2 * j + 3) : Nat) : Rat) = β j
    unfold cylTargetMarg
    dsimp only
    simp only [cylMargSol]
    have d1 : ((2 * (2 * j + 1) : Nat) : Rat) = 2 * ((2 * j + 1 : Nat) : Rat) := by push_cast; grind
    have d2 : ((2 * (2 * j + 3) : Nat) : Rat) = 2 * ((2 * j + 3 : Nat) : Rat) := by push_cast; grind
    have hden1 : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
    have hden2 : ((2 * j + 3 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 3 ≠ 0)
    have heq3 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    rw [d1, d2, heq3]
    by_cases hpar : j % 2 = 0
    · have hpar' : ¬ ((j + 1) % 2 = 0) := by omega
      simp only [hpar, hpar', ↓reduceIte]
      grind
    · have hpar' : (j + 1) % 2 = 0 := by omega
      simp only [hpar, hpar', ↓reduceIte]
      grind

/-! ## 3. `Cone3D(n)` first rung & parity (all `n ≥ 2`, `g = 0`) -/

/-- Total first-order defect of the grid `Cone3D(n)`, `D = R L₀ − K_ax R`. -/
def coneD (n : Nat) (v : Vec) (k : Nat) : Rat :=
  finePooled n (L0 true n v) k - K1D false n (finePooled n v) k

theorem finePooled_L0_cone_decomp (n : Nat) (v : Vec) (k : Nat) :
    finePooled n (L0 true n v) k = K1D false n (finePooled n v) k + coneD n v k := by
  unfold coneD; grind

theorem coneD_eq_axis_add_Df (n : Nat) (v : Vec) (k : Nat) :
    coneD n v k =
      (1 / 2 : Rat) * (K1D true n (margI n v) k - K1D false n (margI n v) k) + Df true n v k := by
  unfold coneD
  rw [finePooled_L0_decomp]
  unfold Af
  by_cases hk : k < n
  · rw [K1D_eq_sum_col false n (finePooled n v) k hk,
        K1D_eq_sum_col false n (margI n v) k hk,
        K1D_eq_sum_col false n (margJ n v) k hk]
    have hlin : sumTo n (fun c => finePooled n v c * colK1D false n c k) =
        (1 / 2 : Rat) * (sumTo n (fun c => margI n v c * colK1D false n c k) +
                         sumTo n (fun c => margJ n v c * colK1D false n c k)) := by
      rw [← sumTo_add_eq, ← sumTo_mul]
      apply sumTo_congr; intro c _; unfold finePooled; grind
    rw [hlin]; grind
  · unfold K1D Df; simp [hk]

theorem sumTo_colDf_zero (n : Nat) (s : Side) (i j : Nat) (hs : validSite n s i j) :
    sumTo n (fun k => colDf true n s i j k) = 0 := by
  by_cases hij : i = j
  · subst hij
    have hi : i < n := by cases s <;> exact hs.2
    have hsplit : sumTo n (fun k => colDf true n s i i k) =
        (let sgn : Rat := match s with | Side.E => 1 | Side.I => -1
         let amp : Rat := sgn / ((2 * (2 * i + 1) : Nat) : Rat)
         (if i + 1 < n then sumTo n (fun k => amp * ((if i + 1 = k then 1 else 0) - (if i = k then 1 else 0))) else 0) +
         (if 0 < i then sumTo n (fun k => amp * ((if i - 1 = k then 1 else 0) - (if i = k then 1 else 0))) else 0)) := by
      dsimp only
      have hcongr : sumTo n (fun k => colDf true n s i i k) =
          sumTo n (fun k =>
            (if i + 1 < n then
              ((match s with | Side.E => (1 : Rat) | Side.I => -1) / ((2 * (2 * i + 1) : Nat) : Rat)) *
                ((if i + 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0) +
            (if 0 < i then
              ((match s with | Side.E => (1 : Rat) | Side.I => -1) / ((2 * (2 * i + 1) : Nat) : Rat)) *
                ((if i - 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0)) := by
        apply sumTo_congr; intro k _
        unfold colDf
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases s <;> rfl
      rw [hcongr, sumTo_add_eq]
      congr 1
      · by_cases h1 : i + 1 < n
        · simp [h1]
        · simp [h1, sumTo_zero]
      · by_cases h2 : 0 < i
        · simp [h2]
        · simp [h2, sumTo_zero]
    rw [hsplit]
    dsimp only
    have h1 : ∀ a b : Nat, a < n → b < n → ∀ amp : Rat,
        sumTo n (fun k => amp * ((if a = k then 1 else 0) - (if b = k then 1 else 0))) = 0 := by
      intro a b ha hb amp
      rw [sumTo_mul, sumTo_sub_eq,
          sumTo_single n a _ ha (fun k _ hne => by have : a ≠ k := fun h => hne h.symm; simp [this]),
          sumTo_single n b _ hb (fun k _ hne => by have : b ≠ k := fun h => hne h.symm; simp [this])]
      simp
    by_cases c1 : i + 1 < n <;> by_cases c2 : 0 < i <;>
      simp only [c1, c2, ↓reduceIte]
    · rw [h1 (i + 1) i c1 hi, h1 (i - 1) i (by omega) hi]; grind
    · rw [h1 (i + 1) i c1 hi]; grind
    · rw [h1 (i - 1) i (by omega) hi]; grind
    · grind
  · apply sumTo_zero; intro k _
    have hbeq : (i == j) = false := beq_false_of_ne hij
    simp [colDf, hbeq]

theorem sumTo_Df_zero (n : Nat) (v : Vec) :
    sumTo n (Df true n v) = 0 := by
  have hcongr : sumTo n (Df true n v) =
      sumTo n (fun k => sumSites n (fun s i j => v s i j * colDf true n s i j k)) :=
    sumTo_congr n _ _ (fun k hk => by unfold Df; simp [hk])
  rw [hcongr]
  unfold sumSites
  rw [sumTo_comm]
  apply sumTo_zero; intro i hi
  rw [sumTo_comm]
  apply sumTo_zero; intro j hj
  rw [sumTo_add_eq]
  have hE : sumTo n (fun k => if j ≤ i then v Side.E i j * colDf true n Side.E i j k else 0) = 0 := by
    by_cases hji : j ≤ i
    · simp only [hji, ↓reduceIte]
      rw [sumTo_mul, sumTo_colDf_zero n Side.E i j ⟨hji, hi⟩]; grind
    · simp [hji, sumTo_zero]
  have hI : sumTo n (fun k => if i ≤ j then v Side.I i j * colDf true n Side.I i j k else 0) = 0 := by
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]
      rw [sumTo_mul, sumTo_colDf_zero n Side.I i j ⟨hij, hj⟩]; grind
    · simp [hij, sumTo_zero]
  rw [hE, hI]; grind

/-- Every grid defect vector `coneD n v` is mean-zero (lies in the `(n − 1)`-dim bond space). -/
theorem sumTo_coneD_zero (n : Nat) (v : Vec) :
    sumTo n (coneD n v) = 0 := by
  have hcongr : sumTo n (coneD n v) =
      sumTo n (fun k => (1 / 2 : Rat) * (K1D true n (margI n v) k - K1D false n (margI n v) k) +
        Df true n v k) := sumTo_congr n _ _ (fun k _ => coneD_eq_axis_add_Df n v k)
  rw [hcongr, sumTo_add_eq, sumTo_mul, sumTo_sub_eq, sumTo_K1D_zero, sumTo_K1D_zero, sumTo_Df_zero]
  grind

theorem bondCoord_colDf (n : Nat) (s : Side) (i j : Nat) (r : Nat) (hr : r + 1 < n) :
    bondCoord (colDf true n s i j) r =
      let sgn : Rat := match s with | Side.E => 1 | Side.I => -1
      if i = j then
        if i = r then sgn / ((2 * (2 * r + 1) : Nat) : Rat)
        else if i = r + 1 then - (sgn / ((2 * (2 * r + 3) : Nat) : Rat))
        else 0
      else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    unfold bondCoord
    have hsplit : sumTo (r + 1) (colDf true n s i i) =
        let sgn : Rat := match s with | Side.E => 1 | Side.I => -1
        let amp : Rat := sgn / ((2 * (2 * i + 1) : Nat) : Rat)
        (if i + 1 < n then amp * ((if i + 1 ≤ r then (1 : Rat) else 0) - (if i ≤ r then 1 else 0)) else 0) +
        (if 0 < i then amp * ((if i - 1 ≤ r then (1 : Rat) else 0) - (if i ≤ r then 1 else 0)) else 0) := by
      dsimp only
      have hcongr : sumTo (r + 1) (colDf true n s i i) =
          sumTo (r + 1) (fun k =>
            (if i + 1 < n then
              ((match s with | Side.E => (1 : Rat) | Side.I => -1) / ((2 * (2 * i + 1) : Nat) : Rat)) *
                ((if i + 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0) +
            (if 0 < i then
              ((match s with | Side.E => (1 : Rat) | Side.I => -1) / ((2 * (2 * i + 1) : Nat) : Rat)) *
                ((if i - 1 = k then 1 else 0) - (if i = k then 1 else 0)) else 0)) := by
        apply sumTo_congr; intro k _
        unfold colDf
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases s <;> rfl
      rw [hcongr, sumTo_add_eq]
      have hind : ∀ a : Nat, sumTo (r + 1) (fun k => if a = k then (1 : Rat) else 0) =
          if a ≤ r then 1 else 0 := by
        intro a
        by_cases ha : a ≤ r
        · rw [sumTo_single (r + 1) a _ (by omega) (fun k _ hne => by have : a ≠ k := fun h => hne h.symm; simp [this])]
          simp [ha]
        · rw [sumTo_zero (r + 1) _ (fun k hk => by
              have : ¬ (a = k) := by omega
              rw [ite_eq_right this]),
              ite_eq_right ha]
      congr 1
      · by_cases h1 : i + 1 < n
        · simp only [h1, ↓reduceIte]
          rw [sumTo_mul, sumTo_sub_eq, hind (i + 1), hind i]
        · simp [h1, sumTo_zero]
      · by_cases h2 : 0 < i
        · simp only [h2, ↓reduceIte]
          rw [sumTo_mul, sumTo_sub_eq, hind (i - 1), hind i]
        · simp [h2, sumTo_zero]
    rw [hsplit]
    dsimp only
    by_cases h1 : i = r
    · subst h1
      have hne1 : ¬ (i + 1 ≤ i) := by omega
      have hle0 : i ≤ i := Nat.le_refl i
      by_cases hi0 : 0 < i
      · have hle2 : i - 1 ≤ i := by omega
        simp only [hr, hi0, hne1, hle0, hle2, ↓reduceIte]; grind
      · simp only [hr, hi0, hne1, hle0, ↓reduceIte]; grind
    · by_cases h2 : i = r + 1
      · subst h2
        have hpos : 0 < r + 1 := Nat.succ_pos r
        have hle1 : ¬ (r + 1 + 1 ≤ r) := by omega
        have hle0 : ¬ (r + 1 ≤ r) := by omega
        have hle2 : (r + 1) - 1 ≤ r := by omega
        have heq3 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
        simp only [h1, hpos, hle1, hle0, hle2, heq3, ↓reduceIte]
        by_cases hlt : r + 1 + 1 < n <;> simp [hlt] <;> grind
      · by_cases hlt : i < r
        · have hle1 : i + 1 ≤ r := by omega
          have hle0 : i ≤ r := by omega
          have hle2 : i - 1 ≤ r := by omega
          simp only [h1, h2, hle1, hle0, hle2, ↓reduceIte]
          by_cases c1 : i + 1 < n <;> by_cases c2 : 0 < i <;> simp [c1, c2] <;> grind
        · have hgt : r + 2 ≤ i := by omega
          have hle1 : ¬ (i + 1 ≤ r) := by omega
          have hle0 : ¬ (i ≤ r) := by omega
          have hle2 : ¬ (i - 1 ≤ r) := by omega
          simp only [h1, h2, hle1, hle0, hle2, ↓reduceIte]
          by_cases c1 : i + 1 < n <;> by_cases c2 : 0 < i <;> simp [c1, c2] <;> grind
  · simp only [hij, ↓reduceIte]
    unfold bondCoord
    rw [sumTo_zero (r + 1) _ (fun k _ => by
      have hbeq : (i == j) = false := beq_false_of_ne hij
      simp [colDf, hbeq])]
    grind

theorem bondCoord_Df (n : Nat) (v : Vec) (j : Nat) (hj : j + 1 < n) :
    bondCoord (Df true n v) j =
      (v Side.E j j - v Side.I j j) / ((2 * (2 * j + 1) : Nat) : Rat) +
        (v Side.I (j + 1) (j + 1) - v Side.E (j + 1) (j + 1)) / ((2 * (2 * j + 3) : Nat) : Rat) := by
  have hswap : bondCoord (Df true n v) j =
      sumSites n (fun s a b => v s a b * bondCoord (colDf true n s a b) j) := by
    unfold bondCoord
    have hcongr : sumTo (j + 1) (Df true n v) =
        sumTo (j + 1) (fun k => sumSites n (fun s a b => v s a b * colDf true n s a b k)) :=
      sumTo_congr (j + 1) _ _ (fun k hk => by unfold Df; rw [ite_eq_left (by omega : k < n)])
    rw [hcongr]
    unfold sumSites
    rw [sumTo_comm]
    have hneg : - sumTo n (fun a => sumTo (j + 1) (fun k => sumTo n (fun b =>
        (if b ≤ a then v Side.E a b * colDf true n Side.E a b k else 0) +
        (if a ≤ b then v Side.I a b * colDf true n Side.I a b k else 0)))) =
        sumTo n (fun a => sumTo n (fun b =>
          (if b ≤ a then v Side.E a b * (- sumTo (j + 1) (colDf true n Side.E a b)) else 0) +
          (if a ≤ b then v Side.I a b * (- sumTo (j + 1) (colDf true n Side.I a b)) else 0))) := by
      have hpull : ∀ f : Nat → Rat, - sumTo n f = sumTo n (fun a => - f a) := by
        intro f; have : (fun a => - f a) = (fun a => (-1 : Rat) * f a) := by funext a; grind
        rw [this, sumTo_mul]; grind
      rw [hpull]
      apply sumTo_congr; intro a _
      rw [sumTo_comm, hpull]
      apply sumTo_congr; intro b _
      rw [sumTo_add_eq]
      have hE : - sumTo (j + 1) (fun k => if b ≤ a then v Side.E a b * colDf true n Side.E a b k else 0) =
          if b ≤ a then v Side.E a b * (- sumTo (j + 1) (colDf true n Side.E a b)) else 0 := by
        by_cases hba : b ≤ a
        · simp only [hba, ↓reduceIte]; rw [sumTo_mul]; grind
        · simp [hba, sumTo_zero]
      have hI : - sumTo (j + 1) (fun k => if a ≤ b then v Side.I a b * colDf true n Side.I a b k else 0) =
          if a ≤ b then v Side.I a b * (- sumTo (j + 1) (colDf true n Side.I a b)) else 0 := by
        by_cases hab : a ≤ b
        · simp only [hab, ↓reduceIte]; rw [sumTo_mul]; grind
        · simp [hab, sumTo_zero]
      grind
    exact hneg
  rw [hswap]
  have hdiag : sumSites n (fun s a b => v s a b * bondCoord (colDf true n s a b) j) =
      sumTo n (fun a =>
        v Side.E a a * bondCoord (colDf true n Side.E a a) j +
        v Side.I a a * bondCoord (colDf true n Side.I a a) j) := by
    unfold sumSites
    apply sumTo_congr; intro a ha
    rw [sumTo_single n a _ ha (fun b _ hne => by
      dsimp only
      have hne' : a ≠ b := fun h => hne h.symm
      rw [bondCoord_colDf n Side.E a b j hj, bondCoord_colDf n Side.I a b j hj]
      simp [hne'])]
    simp
  rw [hdiag]
  have htwo : sumTo n (fun a =>
        v Side.E a a * bondCoord (colDf true n Side.E a a) j +
        v Side.I a a * bondCoord (colDf true n Side.I a a) j) =
      sumTo n (fun a =>
        if a = j then (v Side.E j j - v Side.I j j) / ((2 * (2 * j + 1) : Nat) : Rat) else 0) +
      sumTo n (fun a =>
        if a = j + 1 then (v Side.I (j + 1) (j + 1) - v Side.E (j + 1) (j + 1)) / ((2 * (2 * j + 3) : Nat) : Rat) else 0) := by
    rw [← sumTo_add_eq]
    apply sumTo_congr; intro a _
    rw [bondCoord_colDf n Side.E a a j hj, bondCoord_colDf n Side.I a a j hj]
    by_cases h1 : a = j
    · subst h1
      have hne : a ≠ a + 1 := by omega
      simp only [hne, ↓reduceIte]; grind
    · by_cases h2 : a = j + 1
      · subst h2
        simp only [h1, ↓reduceIte]; grind
      · simp only [h1, h2, ↓reduceIte]; grind
  rw [htwo,
      sumTo_single n j _ (by omega) (fun a _ hne => by simp [hne]),
      sumTo_single n (j + 1) _ hj (fun a _ hne => by simp [hne])]
  simp

/-- **Exact bond coordinate of the `Cone3D(n)` defect `D = R L₀ − K_ax R` (all `n ≥ 2`):**
for `0 ≤ j < n − 1`,
`bondCoord (coneD n v) j = (margI v j + v(E,j,j) − v(I,j,j)) / (2(2j+1)) + (margI v (j+1) − v(E,j+1,j+1) + v(I,j+1,j+1)) / (2(2j+3))`. -/
theorem bondCoord_coneD (n : Nat) (v : Vec) (j : Nat) (hj : j + 1 < n) :
    bondCoord (coneD n v) j =
      (margI n v j + v Side.E j j - v Side.I j j) / ((2 * (2 * j + 1) : Nat) : Rat) +
        (margI n v (j + 1) - v Side.E (j + 1) (j + 1) + v Side.I (j + 1) (j + 1)) /
          ((2 * (2 * j + 3) : Nat) : Rat) := by
  rw [bondCoord_congr (coneD n v) _ j (fun k _ => coneD_eq_axis_add_Df n v k),
      bondCoord_add, bondCoord_mul, bondCoord_sub,
      bondCoord_K1D true n _ j hj, bondCoord_K1D false n _ j hj,
      bondCoord_Df n v j hj]
  unfold flux1D radUp radDn
  simp only [↓reduceIte, Bool.false_eq_true]
  have heq3 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  rw [heq3]
  have hden1 : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  have hden2 : ((2 * j + 3 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 3 ≠ 0)
  have h1 : ((2 * (j + 1) : Nat) : Rat) = ((2 * j + 1 : Nat) : Rat) + 1 := by push_cast; grind
  have h2 : ((2 * (j + 1) : Nat) : Rat) = ((2 * j + 3 : Nat) : Rat) - 1 := by push_cast; grind
  have d1 : ((2 * (2 * j + 1) : Nat) : Rat) = 2 * ((2 * j + 1 : Nat) : Rat) := by push_cast; grind
  have d2 : ((2 * (2 * j + 3) : Nat) : Rat) = 2 * ((2 * j + 3 : Nat) : Rat) := by push_cast; grind
  rw [d1, d2]
  have hf1 : ((2 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat) - 1 = 1 / ((2 * j + 1 : Nat) : Rat) := by
    rw [h1]; grind
  have hf2 : 1 - ((2 * (j + 1) : Nat) : Rat) / ((2 * j + 3 : Nat) : Rat) = 1 / ((2 * j + 3 : Nat) : Rat) := by
    rw [h2]; grind
  grind

/-- Mirror-odd diagonal combination hitting any target bond vector `β` on `0 .. n − 2`. -/
def oddDiagWitness (n : Nat) (β : Nat → Rat) : Vec :=
  fun s i j =>
    if i = j ∧ i + 1 < n then
      let c : Rat := ((2 * i + 1 : Nat) : Rat) * sumRange i (n - 1 - i) β
      match s with
      | Side.E => c
      | Side.I => -c
    else 0

/-- **`Cone3D(n)` first-rung surjectivity via odd diagonal differences (all `n ≥ 2`, `g = 0`):**
for every target bond vector `β`, `oddDiagWitness n β` is mirror-odd, lies in `ker R`, and its
defect `coneD` hits `β` on every bond `0 ≤ j < n − 1` (hence `rank [R; R L₀] = 2n − 1`). -/
theorem cone_first_rung_odd_surjective (n : Nat) (hn : 2 ≤ n) (β : Nat → Rat) :
    let v := oddDiagWitness n β
    partnerVec v = scaleVec (-1) v ∧
    (∀ k, k < n → finePooled n v k = 0) ∧
    (∀ j, j + 1 < n → bondCoord (coneD n v) j = β j) := by
  intro v
  have hodd : partnerVec v = scaleVec (-1) v := by
    funext s i j
    simp only [v, partnerVec, scaleVec, oddDiagWitness]
    by_cases h : i = j
    · subst h; cases s <;> simp [Side.flip] <;> grind
    · have h' : j ≠ i := fun e => h e.symm
      simp [h, h']
  have hmI : ∀ k, k < n → margI n v k = 0 := by
    intro k hk
    unfold margI
    simp only [hk, ↓reduceIte]
    rw [sumTo_single n k _ hk (fun j _ hne => by
      have hne' : k ≠ j := fun h => hne h.symm
      simp [v, oddDiagWitness, hne'])]
    simp [v, oddDiagWitness]; split <;> grind
  have hmJ : ∀ k, k < n → margJ n v k = 0 := by
    intro k hk
    unfold margJ
    simp only [hk, ↓reduceIte]
    rw [sumTo_single n k _ hk (fun i _ hne => by
      simp [v, oddDiagWitness, hne])]
    simp [v, oddDiagWitness]; split <;> grind
  refine ⟨hodd, fun k hk => by unfold finePooled; rw [hmI k hk, hmJ k hk]; grind, ?_⟩
  intro j hj
  rw [bondCoord_coneD n v j hj, hmI j (by omega), hmI (j + 1) hj]
  have hden1 : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  have hden2 : ((2 * j + 3 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 3 ≠ 0)
  have d1 : ((2 * (2 * j + 1) : Nat) : Rat) = 2 * ((2 * j + 1 : Nat) : Rat) := by push_cast; grind
  have d2 : ((2 * (2 * j + 3) : Nat) : Rat) = 2 * ((2 * j + 3 : Nat) : Rat) := by push_cast; grind
  have hshift : sumRange j (n - 1 - j) β = β j + sumRange (j + 1) (n - 1 - (j + 1)) β := by
    unfold sumRange
    have hlen : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
    rw [hlen, sumTo_shift (n - 1 - (j + 1)) (fun r => β (j + r))]
    simp only [Nat.add_zero]
    congr 1
    apply sumTo_congr; intro r _
    have : j + (r + 1) = (j + 1) + r := by omega
    rw [this]
  by_cases hj2 : j + 2 < n
  · simp only [v, oddDiagWitness, hj, hj2, ↓reduceIte]
    have heq3 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    rw [heq3, d1, d2, hshift]
    grind
  · have htop : n - 1 - j = 1 := by omega
    have hnot : ¬ ((j + 1) + 1 < n) := by omega
    simp only [v, oddDiagWitness, hj, hnot, ↓reduceIte, htop]
    unfold sumRange
    simp only [sumTo, Nat.add_zero]
    rw [d1]
    grind

/-- **Parity at order `1` (`PARITY.md`, all `n ≥ 2`, `g = 0`):**
every mirror-even state in `ker R` is dark through order `1` (`R L₀ v = 0`). -/
theorem cone_even_ker_dark_order1 (n : Nat) (v : Vec)
    (heven : partnerVec v = v)
    (hker : ∀ k, k < n → finePooled n v k = 0) :
    ∀ k, k < n → finePooled n (L0 true n v) k = 0 := by
  have hev_eq : evenPart v = v := by
    funext s i j
    have h := congrFun (congrFun (congrFun heven s) i) j
    unfold partnerVec at h
    unfold evenPart
    rw [h]; grind
  intro k _
  rw [← hev_eq, finePooled_L0_decomp, Df_evenPart_zero]
  unfold Af
  rw [margI_evenPart_fn, margJ_evenPart_fn,
      K1D_zero_of_zero true n _ hker, K1D_zero_of_zero false n _ hker]
  grind

/-! ## 4. `Cone3D(n)` plaquette propagation (all `n ≥ 2`, `g = 0`) -/

/-- Off-diagonal column marginal identities on `Side.I` (mirroring `margI/J_colL0_offDiag` on `Side.E`). -/
theorem margI_colL0_offDiag_I (ring : Bool) (n i j : Nat) (hij : i < j) (hj : j < n)
    (r : Nat) (hr : r < n) :
    margI n (colL0 ring n Side.I i j) r = colK1D ring n i r := by
  have hi : i < n := Nat.lt_trans hij hj
  have hneq : i ≠ j := by omega
  have hle1 : i + 1 ≤ j := by omega
  have hi1 : i + 1 < n := by omega
  unfold colL0
  simp only [hneq, ↓reduceIte, hij, hle1, margI_add]
  have m_vert1 : margI n (if j + 1 < n then dipole Side.I i j Side.I i (j + 1) 1 else zeroVec) r = 0 := by
    by_cases hj1 : j + 1 < n
    · simp only [hj1, ↓reduceIte]
      unfold dipole margI
      simp only [hr, ↓reduceIte]
      by_cases hri : r = i
      · subst hri
        have hsplit : sumTo n (fun c =>
            (if c ≤ r then addVec (scaleVec 1 (unitVec Side.I r (j + 1))) (scaleVec (-1) (unitVec Side.I r j)) Side.E r c else 0) +
            (if r ≤ c then addVec (scaleVec 1 (unitVec Side.I r (j + 1))) (scaleVec (-1) (unitVec Side.I r j)) Side.I r c else 0)) =
            sumTo n (fun c => if c = j + 1 then (1 : Rat) else 0) -
            sumTo n (fun c => if c = j then (1 : Rat) else 0) := by
          rw [← sumTo_sub_eq]
          apply sumTo_congr; intro c _
          simp only [addVec, scaleVec, unitVec]
          by_cases hrc : r ≤ c <;> by_cases e1 : c = j + 1 <;> by_cases e2 : c = j <;>
            (try omega) <;> simp [hrc, e1, e2] <;> grind
        rw [hsplit,
            sumTo_single n (j + 1) _ hj1 (fun c _ hne => by simp [hne]),
            sumTo_single n j _ hj (fun c _ hne => by simp [hne])]
        simp
      · apply sumTo_zero; intro c _; simp [addVec, scaleVec, unitVec, hri]
    · simp only [hj1, ↓reduceIte, margI, hr]
      apply sumTo_zero; intro c _; simp [zeroVec]
  have m_vert2 : margI n (dipole Side.I i j Side.I i (j - 1) 1) r = 0 := by
    unfold dipole margI
    simp only [hr, ↓reduceIte]
    by_cases hri : r = i
    · subst hri
      have hsplit : sumTo n (fun c =>
          (if c ≤ r then addVec (scaleVec 1 (unitVec Side.I r (j - 1))) (scaleVec (-1) (unitVec Side.I r j)) Side.E r c else 0) +
          (if r ≤ c then addVec (scaleVec 1 (unitVec Side.I r (j - 1))) (scaleVec (-1) (unitVec Side.I r j)) Side.I r c else 0)) =
          sumTo n (fun c => if c = j - 1 then (1 : Rat) else 0) -
          sumTo n (fun c => if c = j then (1 : Rat) else 0) := by
        rw [← sumTo_sub_eq]
        apply sumTo_congr; intro c _
        simp only [addVec, scaleVec, unitVec]
        by_cases hrc : r ≤ c <;> by_cases e1 : c = j - 1 <;> by_cases e2 : c = j <;>
          (try omega) <;> simp [hrc, e1, e2] <;> grind
      rw [hsplit,
          sumTo_single n (j - 1) _ (by omega) (fun c _ hne => by simp [hne]),
          sumTo_single n j _ hj (fun c _ hne => by simp [hne])]
      simp
    · apply sumTo_zero; intro c _; simp [addVec, scaleVec, unitVec, hri]
  have m_rad1 : margI n (dipole Side.I i j Side.I (i + 1) j (1 * radUp ring i)) r =
      radUp ring i * ((if i + 1 = r then 1 else 0) - (if i = r then 1 else 0)) := by
    unfold dipole margI
    simp only [hr, ↓reduceIte]
    rw [sumTo_single n j _ hj (fun c _ hne => by simp [addVec, scaleVec, unitVec, hne])]
    simp only [addVec, scaleVec, unitVec]
    by_cases rj : r ≤ j <;> by_cases e1 : r = i + 1 <;> by_cases e2 : r = i <;>
      (try omega) <;> simp [rj, e1, e2] <;>
      (try (have : ¬ (i + 1 = r) := by omega; have : ¬ (i = r) := by omega; simp [*])) <;> grind
  have m_rad2 : margI n (if 0 < i then dipole Side.I i j Side.I (i - 1) j (1 * radDn ring i) else zeroVec) r =
      if 0 < i then radDn ring i * ((if i - 1 = r then 1 else 0) - (if i = r then 1 else 0)) else 0 := by
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte]
      unfold dipole margI
      simp only [hr, ↓reduceIte]
      rw [sumTo_single n j _ hj (fun c _ hne => by simp [addVec, scaleVec, unitVec, hne])]
      simp only [addVec, scaleVec, unitVec]
      by_cases rj : r ≤ j <;> by_cases e1 : r = i - 1 <;> by_cases e2 : r = i <;>
        (try omega) <;> simp [rj, e1, e2] <;>
        (try (have : ¬ (i - 1 = r) := by omega; have : ¬ (i = r) := by omega; simp [*])) <;> grind
    · simp only [hi0, ↓reduceIte, margI, hr]
      apply sumTo_zero; intro c _; simp [zeroVec]
  rw [m_rad1, m_rad2, m_vert1, m_vert2]
  unfold colK1D
  simp only [hi1, ↓reduceIte]
  grind

theorem margJ_colL0_offDiag_I (ring : Bool) (n i j : Nat) (hij : i < j) (hj : j < n)
    (c : Nat) (hc : c < n) :
    margJ n (colL0 ring n Side.I i j) c = colK1D false n j c := by
  have hi : i < n := Nat.lt_trans hij hj
  have hneq : i ≠ j := by omega
  have hle1 : i + 1 ≤ j := by omega
  have hj0 : 0 < j := by omega
  unfold colL0
  simp only [hneq, ↓reduceIte, hij, hle1, margJ_add]
  have m_rad1 : margJ n (dipole Side.I i j Side.I (i + 1) j (1 * radUp ring i)) c = 0 := by
    unfold dipole margJ
    simp only [hc, ↓reduceIte]
    by_cases hcj : c = j
    · subst hcj
      have hsplit : sumTo n (fun r =>
          (if c ≤ r then addVec (scaleVec (1 * radUp ring i) (unitVec Side.I (i + 1) c))
                                (scaleVec (-(1 * radUp ring i)) (unitVec Side.I i c)) Side.E r c else 0) +
          (if r ≤ c then addVec (scaleVec (1 * radUp ring i) (unitVec Side.I (i + 1) c))
                                (scaleVec (-(1 * radUp ring i)) (unitVec Side.I i c)) Side.I r c else 0)) =
          sumTo n (fun r => if r = i + 1 then radUp ring i else 0) -
          sumTo n (fun r => if r = i then radUp ring i else 0) := by
        rw [← sumTo_sub_eq]
        apply sumTo_congr; intro r _
        simp only [addVec, scaleVec, unitVec]
        by_cases hrc : r ≤ c <;> by_cases e1 : r = i + 1 <;> by_cases e2 : r = i <;>
          (try omega) <;> simp [hrc, e1, e2] <;> grind
      rw [hsplit,
          sumTo_single n (i + 1) _ (by omega) (fun r _ hne => by simp [hne]),
          sumTo_single n i _ hi (fun r _ hne => by simp [hne])]
      simp
    · apply sumTo_zero; intro r _; simp [addVec, scaleVec, unitVec, hcj]
  have m_rad2 : margJ n (if 0 < i then dipole Side.I i j Side.I (i - 1) j (1 * radDn ring i) else zeroVec) c = 0 := by
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte]
      unfold dipole margJ
      simp only [hc, ↓reduceIte]
      by_cases hcj : c = j
      · subst hcj
        have hsplit : sumTo n (fun r =>
            (if c ≤ r then addVec (scaleVec (1 * radDn ring i) (unitVec Side.I (i - 1) c))
                                  (scaleVec (-(1 * radDn ring i)) (unitVec Side.I i c)) Side.E r c else 0) +
            (if r ≤ c then addVec (scaleVec (1 * radDn ring i) (unitVec Side.I (i - 1) c))
                                  (scaleVec (-(1 * radDn ring i)) (unitVec Side.I i c)) Side.I r c else 0)) =
            sumTo n (fun r => if r = i - 1 then radDn ring i else 0) -
            sumTo n (fun r => if r = i then radDn ring i else 0) := by
          rw [← sumTo_sub_eq]
          apply sumTo_congr; intro r _
          simp only [addVec, scaleVec, unitVec]
          by_cases hrc : r ≤ c <;> by_cases e1 : r = i - 1 <;> by_cases e2 : r = i <;>
            (try omega) <;> simp [hrc, e1, e2] <;> grind
        rw [hsplit,
            sumTo_single n (i - 1) _ (by omega) (fun r _ hne => by simp [hne]),
            sumTo_single n i _ hi (fun r _ hne => by simp [hne])]
        simp
      · apply sumTo_zero; intro r _; simp [addVec, scaleVec, unitVec, hcj]
    · simp only [hi0, ↓reduceIte, margJ, hc]
      apply sumTo_zero; intro r _; simp [zeroVec]
  have m_vert1 : margJ n (if j + 1 < n then dipole Side.I i j Side.I i (j + 1) 1 else zeroVec) c =
      if j + 1 < n then ((if j + 1 = c then 1 else 0) - (if j = c then 1 else 0)) else 0 := by
    by_cases hj1 : j + 1 < n
    · simp only [hj1, ↓reduceIte]
      unfold dipole margJ
      simp only [hc, ↓reduceIte]
      rw [sumTo_single n i _ hi (fun r _ hne => by simp [addVec, scaleVec, unitVec, hne])]
      simp only [addVec, scaleVec, unitVec]
      by_cases ic : i ≤ c <;> by_cases e1 : c = j + 1 <;> by_cases e2 : c = j <;>
        (try omega) <;> simp [ic, e1, e2] <;>
        (try (have : ¬ (j + 1 = c) := by omega; have : ¬ (j = c) := by omega; simp [*])) <;> grind
    · simp only [hj1, ↓reduceIte, margJ, hc]
      apply sumTo_zero; intro r _; simp [zeroVec]
  have m_vert2 : margJ n (dipole Side.I i j Side.I i (j - 1) 1) c =
      ((if j - 1 = c then 1 else 0) - (if j = c then 1 else 0)) := by
    unfold dipole margJ
    simp only [hc, ↓reduceIte]
    rw [sumTo_single n i _ hi (fun r _ hne => by simp [addVec, scaleVec, unitVec, hne])]
    simp only [addVec, scaleVec, unitVec]
    by_cases ic : i ≤ c <;> by_cases e1 : c = j - 1 <;> by_cases e2 : c = j <;>
      (try omega) <;> simp [ic, e1, e2] <;>
      (try (have : ¬ (j - 1 = c) := by omega; have : ¬ (j = c) := by omega; simp [*])) <;> grind
  rw [m_rad1, m_rad2, m_vert1, m_vert2]
  unfold colK1D radUp radDn
  simp only [hj0, Bool.false_eq_true, ↓reduceIte]
  grind

/-- Off-diagonal states with zero marginals preserve zero marginals under one step of `L₀`. -/
theorem offDiag_preserves_zero_marginals (n : Nat) (v : Vec)
    (hdiag : ∀ s k, k < n → v s k k = 0)
    (hmI : ∀ r, r < n → margI n v r = 0)
    (hmJ : ∀ c, c < n → margJ n v c = 0) :
    (∀ r, r < n → margI n (L0 true n v) r = 0) ∧
    (∀ c, c < n → margJ n (L0 true n v) c = 0) := by
  constructor
  · intro r hr
    unfold L0
    rw [margI_applyCols n _ v r hr]
    have hcongr : sumSites n (fun s i j => v s i j * margI n (colL0 true n s i j) r) =
        sumSites n (fun s i j => v s i j * colK1D true n i r) := by
      apply sumSites_congr; intro s i j hs
      cases s with
      | E =>
        by_cases hlt : j < i
        · rw [margI_colL0_offDiag true n i j hlt hs.2 r hr]
        · have heq : i = j := by have := hs.1; omega
          subst heq; rw [hdiag Side.E i hs.2]; grind
      | I =>
        by_cases hlt : i < j
        · rw [margI_colL0_offDiag_I true n i j hlt hs.2 r hr]
        · have heq : i = j := by have := hs.1; omega
          subst heq; rw [hdiag Side.I i hs.2]; grind
    rw [hcongr]
    unfold sumSites
    have hpull : sumTo n (fun i => sumTo n (fun j =>
        (if j ≤ i then v Side.E i j * colK1D true n i r else 0) +
        (if i ≤ j then v Side.I i j * colK1D true n i r else 0))) =
        sumTo n (fun i => margI n v i * colK1D true n i r) := by
      apply sumTo_congr; intro i hi
      unfold margI; simp only [hi, ↓reduceIte]
      have : sumTo n (fun j =>
          (if j ≤ i then v Side.E i j * colK1D true n i r else 0) +
          (if i ≤ j then v Side.I i j * colK1D true n i r else 0)) =
          sumTo n (fun j => colK1D true n i r *
            ((if j ≤ i then v Side.E i j else 0) + (if i ≤ j then v Side.I i j else 0))) := by
        apply sumTo_congr; intro j _; split <;> split <;> grind
      rw [this, sumTo_mul]; grind
    rw [hpull]
    apply sumTo_zero; intro i hi; rw [hmI i hi]; grind
  · intro c hc
    unfold L0
    rw [margJ_applyCols n _ v c hc]
    have hcongr : sumSites n (fun s i j => v s i j * margJ n (colL0 true n s i j) c) =
        sumSites n (fun s i j => v s i j * colK1D false n j c) := by
      apply sumSites_congr; intro s i j hs
      cases s with
      | E =>
        by_cases hlt : j < i
        · rw [margJ_colL0_offDiag true n i j hlt hs.2 c hc]
        · have heq : i = j := by have := hs.1; omega
          subst heq; rw [hdiag Side.E i hs.2]; grind
      | I =>
        by_cases hlt : i < j
        · rw [margJ_colL0_offDiag_I true n i j hlt hs.2 c hc]
        · have heq : i = j := by have := hs.1; omega
          subst heq; rw [hdiag Side.I i hs.2]; grind
    rw [hcongr]
    unfold sumSites
    rw [sumTo_comm]
    have hpull : sumTo n (fun j => sumTo n (fun i =>
        (if j ≤ i then v Side.E i j * colK1D false n j c else 0) +
        (if i ≤ j then v Side.I i j * colK1D false n j c else 0))) =
        sumTo n (fun j => margJ n v j * colK1D false n j c) := by
      apply sumTo_congr; intro j hj
      unfold margJ; simp only [hj, ↓reduceIte]
      have : sumTo n (fun i =>
          (if j ≤ i then v Side.E i j * colK1D false n j c else 0) +
          (if i ≤ j then v Side.I i j * colK1D false n j c else 0)) =
          sumTo n (fun i => colK1D false n j c *
            ((if j ≤ i then v Side.E i j else 0) + (if i ≤ j then v Side.I i j else 0))) := by
        apply sumTo_congr; intro i _; split <;> split <;> grind
      rw [this, sumTo_mul]; grind
    rw [hpull]
    apply sumTo_zero; intro j hj; rw [hmJ j hj]; grind

/-- Same-sheet exterior plaquette `(E,i,j) − (E,i,j+1) − (E,i+1,j) + (E,i+1,j+1)`. -/
def extPlaq (i j : Nat) : Vec :=
  addVec
    (subVec (unitVec Side.E i j) (unitVec Side.E i (j + 1)))
    (subVec (unitVec Side.E (i + 1) (j + 1)) (unitVec Side.E (i + 1) j))

/-- Same-sheet interior plaquette `(I,i,j) − (I,i,j+1) − (I,i+1,j) + (I,i+1,j+1)`. -/
def intPlaq (i j : Nat) : Vec :=
  addVec
    (subVec (unitVec Side.I i j) (unitVec Side.I i (j + 1)))
    (subVec (unitVec Side.I (i + 1) (j + 1)) (unitVec Side.I (i + 1) j))

/-- `colL0` on `Side.E` never populates `Side.I`, and only reaches `(E, a', b')` with
`|a' - a| + |b' - b| ≤ 1` (in particular `a' - b' ≥ (a - b) - 1` and `a' ≤ a + 1`). -/
private theorem colL0_E_zero_I (ring : Bool) (n a b a' b' : Nat) :
    colL0 ring n Side.E a b Side.I a' b' = 0 := by
  have hIE : Side.I ≠ Side.E := by decide
  unfold colL0 dipole addVec scaleVec unitVec zeroVec
  dsimp only
  split <;> split <;> split <;> split <;> simp [hIE]

private theorem colL0_I_zero_E (ring : Bool) (n a b a' b' : Nat) :
    colL0 ring n Side.I a b Side.E a' b' = 0 := by
  have hEI : Side.E ≠ Side.I := by decide
  unfold colL0 dipole addVec scaleVec unitVec zeroVec
  dsimp only
  split <;> split <;> split <;> split <;> simp [hEI]

private theorem colL0_E_support (ring : Bool) (n a b a' b' : Nat)
    (h : colL0 ring n Side.E a b Side.E a' b' ≠ 0) :
    (a' = a ∧ b' = b) ∨ (a' = a + 1 ∧ b' = b) ∨ (b < a ∧ a' = a - 1 ∧ b' = b) ∨
    (b + 1 ≤ a ∧ a' = a ∧ b' = b + 1) ∨ (0 < b ∧ a' = a ∧ b' = b - 1) := by
  exact Classical.byContradiction fun hnone => h <| by
    have h0 : ¬ (a' = a ∧ b' = b) := fun x => hnone (Or.inl x)
    have h1 : ¬ (a' = a + 1 ∧ b' = b) := fun x => hnone (Or.inr (Or.inl x))
    have h2 : ¬ (b < a ∧ a' = a - 1 ∧ b' = b) := fun x => hnone (Or.inr (Or.inr (Or.inl x)))
    have h3 : ¬ (b + 1 ≤ a ∧ a' = a ∧ b' = b + 1) := fun x => hnone (Or.inr (Or.inr (Or.inr (Or.inl x))))
    have h4 : ¬ (0 < b ∧ a' = a ∧ b' = b - 1) := fun x => hnone (Or.inr (Or.inr (Or.inr (Or.inr x))))
    unfold colL0 dipole addVec scaleVec unitVec zeroVec
    dsimp only
    by_cases c1 : a + 1 < n <;> by_cases c2 : b < a <;> by_cases c3 : b + 1 ≤ a <;> by_cases c4 : 0 < b
    all_goals
      simp only [c1, c2, c3, c4, ↓reduceIte, true_and, h0, h1]
      try (have : ¬ (a' = a - 1 ∧ b' = b) := fun x => h2 ⟨c2, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (a' = a ∧ b' = b + 1) := fun x => h3 ⟨c3, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (a' = a ∧ b' = b - 1) := fun x => h4 ⟨c4, x⟩; simp only [this, ↓reduceIte])
      grind

private theorem colL0_I_support (ring : Bool) (n a b a' b' : Nat)
    (h : colL0 ring n Side.I a b Side.I a' b' ≠ 0) :
    (a' = a ∧ b' = b) ∨ (a + 1 ≤ b ∧ a' = a + 1 ∧ b' = b) ∨ (0 < a ∧ a' = a - 1 ∧ b' = b) ∨
    (a' = a ∧ b' = b + 1) ∨ (a < b ∧ a' = a ∧ b' = b - 1) := by
  exact Classical.byContradiction fun hnone => h <| by
    have h0 : ¬ (a' = a ∧ b' = b) := fun x => hnone (Or.inl x)
    have h1 : ¬ (a + 1 ≤ b ∧ a' = a + 1 ∧ b' = b) := fun x => hnone (Or.inr (Or.inl x))
    have h2 : ¬ (0 < a ∧ a' = a - 1 ∧ b' = b) := fun x => hnone (Or.inr (Or.inr (Or.inl x)))
    have h3 : ¬ (a' = a ∧ b' = b + 1) := fun x => hnone (Or.inr (Or.inr (Or.inr (Or.inl x))))
    have h4 : ¬ (a < b ∧ a' = a ∧ b' = b - 1) := fun x => hnone (Or.inr (Or.inr (Or.inr (Or.inr x))))
    unfold colL0 dipole addVec scaleVec unitVec zeroVec
    dsimp only
    by_cases c1 : a + 1 ≤ b <;> by_cases c2 : 0 < a <;> by_cases c3 : b + 1 < n <;> by_cases c4 : a < b
    all_goals
      simp only [c1, c2, c3, c4, ↓reduceIte, true_and, h0, h3]
      try (have : ¬ (a' = a + 1 ∧ b' = b) := fun x => h1 ⟨c1, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (a' = a - 1 ∧ b' = b) := fun x => h2 ⟨c2, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (a' = a ∧ b' = b - 1) := fun x => h4 ⟨c4, x⟩; simp only [this, ↓reduceIte])
      grind

private theorem colL0_E_vert_up (ring : Bool) (n a b : Nat) (hba : b + 1 ≤ a) :
    colL0 ring n Side.E a b Side.E a (b + 1) = 1 := by
  have hne : a ≠ b := by omega
  unfold colL0 dipole addVec scaleVec unitVec zeroVec
  dsimp only
  have n0 : ¬ (a = a ∧ b + 1 = b) := by omega
  have n1 : ¬ (a = a + 1 ∧ b + 1 = b) := by omega
  have n2 : ¬ (a = a - 1 ∧ b + 1 = b) := by omega
  have n4 : ¬ (a = a ∧ b + 1 = b - 1) := by omega
  simp only [hne, hba, ↓reduceIte, true_and, n0, n1, n2, n4]
  by_cases c1 : a + 1 < n <;> by_cases c2 : b < a <;> by_cases c4 : 0 < b <;>
    simp [c1, c2, c4] <;> grind

private theorem colL0_I_vert_dn (ring : Bool) (n a b : Nat) (hab : a < b) :
    colL0 ring n Side.I a b Side.I a (b - 1) = 1 := by
  have hne : a ≠ b := by omega
  unfold colL0 dipole addVec scaleVec unitVec zeroVec
  dsimp only
  have n0 : ¬ (a = a ∧ b - 1 = b) := by omega
  have n1 : ¬ (a = a + 1 ∧ b - 1 = b) := by omega
  have n2 : ¬ (a = a - 1 ∧ b - 1 = b) := by omega
  have n3 : ¬ (a = a ∧ b - 1 = b + 1) := by omega
  simp only [hne, hab, ↓reduceIte, true_and, n0, n1, n2, n3]
  by_cases c1 : a + 1 ≤ b <;> by_cases c2 : 0 < a <;> by_cases c3 : b + 1 < n <;>
    simp [c1, c2, c3] <;> grind

private theorem iterOp_L0_succ (cone : Bool) (n r : Nat) (v : Vec)
    (s' : Side) (i' j' : Nat) :
    iterOp (L0 cone n) (r + 1) v s' i' j' =
    sumSites n (fun s i j => iterOp (L0 cone n) r v s i j * colL0 cone n s i j s' i' j') := rfl

/-- **Exterior plaquette propagation (`PROPAGATION.md`, all `n ≥ 2`, `g = 0`):**
a same-sheet exterior plaquette at distance `d = i − (j + 1)` from the seal is invisible through
order `d` (`R L₀^r = 0` for all `r ≤ d`) and strictly visible at order `d + 1`. -/
theorem extPlaq_propagates (n i j : Nat) (hji : j + 1 ≤ i) (hi : i + 1 < n) :
    let d := i - (j + 1)
    (∀ r, r ≤ d → ∀ k, k < n → finePooled n (iterOp (L0 true n) r (extPlaq i j)) k = 0) ∧
    bondCoord (coneD n (iterOp (L0 true n) d (extPlaq i j))) i =
      - (1 / ((2 * (2 * i + 1) : Nat) : Rat)) ∧
    (∃ k, k < n ∧ finePooled n (iterOp (L0 true n) (d + 1) (extPlaq i j)) k ≠ 0) := by
  intro d
  -- Main invariant for 0 ≤ r ≤ d:
  -- 1. Side.I = 0 everywhere;
  -- 2. Side.E a b = 0 whenever a < b + (d - r);
  -- 3. Side.E a b = 0 whenever a = b + (d - r) and i < a;
  -- 4. Side.E i (j + 1 + r) = -1;
  -- 5. margI = 0 and margJ = 0.
  have hinv : ∀ r, r ≤ d →
      let u := iterOp (L0 true n) r (extPlaq i j)
      (∀ a b, u Side.I a b = 0) ∧
      (∀ a b, b ≤ a → a < n → a < b + (d - r) → u Side.E a b = 0) ∧
      (∀ a b, b ≤ a → a < n → a = b + (d - r) → i < a → u Side.E a b = 0) ∧
      u Side.E i (j + 1 + r) = -1 ∧
      (∀ k, k < n → margI n u k = 0) ∧
      (∀ k, k < n → margJ n u k = 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [iterOp, Nat.sub_zero, Nat.add_zero]
      have hIE : Side.I ≠ Side.E := by decide
      refine ⟨fun a b => by simp [extPlaq, addVec, subVec, unitVec, hIE], ?_, ?_, ?_, ?_, ?_⟩
      · intro a b _ _ hlt
        unfold extPlaq addVec subVec unitVec
        have n1 : ¬ (a = i ∧ b = j) := by omega
        have n2 : ¬ (a = i ∧ b = j + 1) := by omega
        have n3 : ¬ (a = i + 1 ∧ b = j + 1) := by omega
        have n4 : ¬ (a = i + 1 ∧ b = j) := by omega
        simp [n1, n2, n3, n4]
      · intro a b _ _ heq hia
        unfold extPlaq addVec subVec unitVec
        have n1 : ¬ (a = i ∧ b = j) := by omega
        have n2 : ¬ (a = i ∧ b = j + 1) := by omega
        have n3 : ¬ (a = i + 1 ∧ b = j + 1) := by omega
        have n4 : ¬ (a = i + 1 ∧ b = j) := by omega
        simp [n1, n2, n3, n4]
      · unfold extPlaq addVec subVec unitVec
        have n1 : ¬ (i = i ∧ j + 1 = j) := by omega
        have n3 : ¬ (i = i + 1 ∧ j + 1 = j + 1) := by omega
        have n4 : ¬ (i = i + 1 ∧ j + 1 = j) := by omega
        simp [n1, n3, n4]; grind
      · intro k hk
        unfold margI
        simp only [hk, ↓reduceIte]
        by_cases hk1 : k = i
        · subst hk1
          have hcongr : sumTo n (fun b =>
              (if b ≤ k then extPlaq k j Side.E k b else 0) +
              (if k ≤ b then extPlaq k j Side.I k b else 0)) =
              sumTo n (fun b => (if b = j then (1 : Rat) else 0) - (if b = j + 1 then 1 else 0)) := by
            apply sumTo_congr; intro b _
            unfold extPlaq addVec subVec unitVec
            simp only [hIE, false_and, ↓reduceIte]
            by_cases e1 : b = j <;> by_cases e2 : b = j + 1 <;> (try omega) <;>
              by_cases hbk : b ≤ k <;> (try omega) <;> simp [e1, e2, hbk, show k ≠ k + 1 by omega] <;> grind
          rw [hcongr, sumTo_sub_eq,
              sumTo_single n j _ (by omega) (fun b _ hne => by simp [hne]),
              sumTo_single n (j + 1) _ (by omega) (fun b _ hne => by simp [hne])]
          simp
        · by_cases hk2 : k = i + 1
          · subst hk2
            have hcongr : sumTo n (fun b =>
                (if b ≤ i + 1 then extPlaq i j Side.E (i + 1) b else 0) +
                (if i + 1 ≤ b then extPlaq i j Side.I (i + 1) b else 0)) =
                sumTo n (fun b => (if b = j + 1 then (1 : Rat) else 0) - (if b = j then 1 else 0)) := by
              apply sumTo_congr; intro b _
              unfold extPlaq addVec subVec unitVec
              simp only [hIE, false_and, ↓reduceIte]
              by_cases e1 : b = j <;> by_cases e2 : b = j + 1 <;> (try omega) <;>
                by_cases hbk : b ≤ i + 1 <;> (try omega) <;> simp [e1, e2, hbk, show i + 1 ≠ i by omega] <;> grind
            rw [hcongr, sumTo_sub_eq,
                sumTo_single n (j + 1) _ (by omega) (fun b _ hne => by simp [hne]),
                sumTo_single n j _ (by omega) (fun b _ hne => by simp [hne])]
            simp
          · apply sumTo_zero; intro b _
            unfold extPlaq addVec subVec unitVec
            simp [hIE, hk1, hk2]
      · intro k hk
        unfold margJ
        simp only [hk, ↓reduceIte]
        by_cases hk1 : k = j
        · subst hk1
          have hcongr : sumTo n (fun a =>
              (if k ≤ a then extPlaq i k Side.E a k else 0) +
              (if a ≤ k then extPlaq i k Side.I a k else 0)) =
              sumTo n (fun a => (if a = i then (1 : Rat) else 0) - (if a = i + 1 then 1 else 0)) := by
            apply sumTo_congr; intro a _
            unfold extPlaq addVec subVec unitVec
            simp only [hIE, false_and, ↓reduceIte]
            by_cases e1 : a = i <;> by_cases e2 : a = i + 1 <;> (try omega) <;>
              by_cases hka : k ≤ a <;> (try omega) <;> simp [e1, e2, hka, show k ≠ k + 1 by omega] <;> grind
          rw [hcongr, sumTo_sub_eq,
              sumTo_single n i _ (by omega) (fun a _ hne => by simp [hne]),
              sumTo_single n (i + 1) _ hi (fun a _ hne => by simp [hne])]
          simp
        · by_cases hk2 : k = j + 1
          · subst hk2
            have hcongr : sumTo n (fun a =>
                (if j + 1 ≤ a then extPlaq i j Side.E a (j + 1) else 0) +
                (if a ≤ j + 1 then extPlaq i j Side.I a (j + 1) else 0)) =
                sumTo n (fun a => (if a = i + 1 then (1 : Rat) else 0) - (if a = i then 1 else 0)) := by
              apply sumTo_congr; intro a _
              unfold extPlaq addVec subVec unitVec
              simp only [hIE, false_and, ↓reduceIte]
              by_cases e1 : a = i <;> by_cases e2 : a = i + 1 <;> (try omega) <;>
                by_cases hka : j + 1 ≤ a <;> (try omega) <;> simp [e1, e2, hka, show j + 1 ≠ j by omega] <;> grind
            rw [hcongr, sumTo_sub_eq,
                sumTo_single n (i + 1) _ hi (fun a _ hne => by simp [hne]),
                sumTo_single n i _ (by omega) (fun a _ hne => by simp [hne])]
            simp
          · apply sumTo_zero; intro a _
            unfold extPlaq addVec subVec unitVec
            simp [hIE, hk1, hk2]
    | succ r ih =>
      intro hr
      obtain ⟨hI, hdist, hhigh, hcorner, hmI, hmJ⟩ := ih (by omega)
      have hdiag_u : ∀ s k, k < n → iterOp (L0 true n) r (extPlaq i j) s k k = 0 := by
        intro s k hk
        cases s with
        | I => exact hI k k
        | E => exact hdist k k (Nat.le_refl k) hk (by omega)
      have hmarg := offDiag_preserves_zero_marginals n (iterOp (L0 true n) r (extPlaq i j)) hdiag_u hmI hmJ
      refine ⟨?_, ?_, ?_, ?_, hmarg.1, hmarg.2⟩
      · intro a' b'
        rw [iterOp_L0_succ]
        apply sumSites_zero; intro s a b _
        cases s with
        | I => rw [hI a b]; grind
        | E => rw [colL0_E_zero_I]; grind
      · intro a' b' _ _ hlt
        rw [iterOp_L0_succ]
        apply sumSites_zero; intro s a b hs
        cases s with
        | I => rw [hI a b]; grind
        | E =>
          by_cases hcol : colL0 true n Side.E a b Side.E a' b' = 0
          · rw [hcol]; grind
          · rcases colL0_E_support true n a b a' b' hcol with
              ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨_, ha', hb'⟩ | ⟨_, ha', hb'⟩ | ⟨_, ha', hb'⟩
            all_goals (rw [hdist a b hs.1 hs.2 (by omega)]; grind)
      · intro a' b' _ _ heq hia'
        rw [iterOp_L0_succ]
        apply sumSites_zero; intro s a b hs
        cases s with
        | I => rw [hI a b]; grind
        | E =>
          by_cases hcol : colL0 true n Side.E a b Side.E a' b' = 0
          · rw [hcol]; grind
          · rcases colL0_E_support true n a b a' b' hcol with
              ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨_, ha', hb'⟩ | ⟨_, ha', hb'⟩ | ⟨_, ha', hb'⟩
            · rw [hdist a b hs.1 hs.2 (by omega)]; grind
            · rw [hdist a b hs.1 hs.2 (by omega)]; grind
            · rw [hhigh a b hs.1 hs.2 (by omega) (by omega)]; grind
            · rw [hhigh a b hs.1 hs.2 (by omega) (by omega)]; grind
            · rw [hdist a b hs.1 hs.2 (by omega)]; grind
      · rw [iterOp_L0_succ]
        have hsingle : sumSites n (fun s a b =>
              iterOp (L0 true n) r (extPlaq i j) s a b * colL0 true n s a b Side.E i (j + 1 + (r + 1))) =
            sumSites n (fun s a b =>
              unitVec Side.E i (j + 1 + r) s a b * (-1 : Rat)) := by
          apply sumSites_congr; intro s a b hs
          cases s with
          | I => rw [hI a b]; simp [unitVec]
          | E =>
            by_cases hhit : a = i ∧ b = j + 1 + r
            · rcases hhit with ⟨ha_eq, hb_eq⟩
              rw [ha_eq, hb_eq]
              have heq_p : j + 1 + (r + 1) = (j + 1 + r) + 1 := by omega
              rw [heq_p, hcorner, colL0_E_vert_up true n i (j + 1 + r) (by omega)]
              simp [unitVec]
            · simp only [unitVec, hhit, ↓reduceIte, and_false]
              by_cases hcol : colL0 true n Side.E a b Side.E i (j + 1 + (r + 1)) = 0
              · rw [hcol]; grind
              · rcases colL0_E_support true n a b i (j + 1 + (r + 1)) hcol with
                  ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
                · rw [hdist a b hs.1 hs.2 (by omega)]; grind
                · rw [hdist a b hs.1 hs.2 (by omega)]; grind
                · rw [hhigh a b hs.1 hs.2 (by omega) (by omega)]; grind
                · exfalso; exact hhit ⟨h1.symm, by omega⟩
                · rw [hdist a b hs.1 hs.2 (by omega)]; grind
        rw [hsingle, sumSites_unit n Side.E i (j + 1 + r) ⟨by omega, by omega⟩]
  obtain ⟨hI, _, hhigh, hcorner, hmI, hmJ⟩ := hinv d (Nat.le_refl d)
  have hinv_all : ∀ r, r ≤ d → ∀ k, k < n →
      finePooled n (iterOp (L0 true n) r (extPlaq i j)) k = 0 := by
    intro r hr k hk
    obtain ⟨_, _, _, _, h1, h2⟩ := hinv r hr
    unfold finePooled; rw [h1 k hk, h2 k hk]; grind
  have hbond : bondCoord (coneD n (iterOp (L0 true n) d (extPlaq i j))) i =
      - (1 / ((2 * (2 * i + 1) : Nat) : Rat)) := by
    rw [bondCoord_coneD n _ i hi, hmI i (by omega), hmI (i + 1) hi,
        hI i i, hI (i + 1) (i + 1),
        hhigh (i + 1) (i + 1) (Nat.le_refl _) hi (by omega) (by omega)]
    have heq_i : j + 1 + d = i := by omega
    rw [heq_i] at hcorner
    rw [hcorner]
    grind
  refine ⟨hinv_all, hbond, ?_⟩
  have hden : ((2 * (2 * i + 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (2 * i + 1) ≠ 0)
  have hne : bondCoord (coneD n (iterOp (L0 true n) d (extPlaq i j))) i ≠ 0 := by
    rw [hbond]; grind
  obtain ⟨k, hk, hfk⟩ := exists_ne_zero_of_bondCoord_ne_zero n _ i hi hne
  refine ⟨k, hk, ?_⟩
  simp only [iterOp]
  rw [finePooled_L0_cone_decomp, K1D_zero_of_zero false n _ (hinv_all d (Nat.le_refl d))]
  grind

/-- **Interior plaquette propagation (`PROPAGATION.md`, all `n ≥ 2`, `g = 0`):**
a same-sheet interior plaquette at distance `d = j − (i + 1)` from the seal is invisible through
order `d` (`R L₀^r = 0` for all `r ≤ d`) and strictly visible at order `d + 1`. -/
theorem intPlaq_propagates (n i j : Nat) (hij : i + 1 ≤ j) (hj : j + 1 < n) :
    let d := j - (i + 1)
    (∀ r, r ≤ d → ∀ k, k < n → finePooled n (iterOp (L0 true n) r (intPlaq i j)) k = 0) ∧
    bondCoord (coneD n (iterOp (L0 true n) d (intPlaq i j))) i =
      - (1 / ((2 * (2 * i + 3) : Nat) : Rat)) ∧
    (∃ k, k < n ∧ finePooled n (iterOp (L0 true n) (d + 1) (intPlaq i j)) k ≠ 0) := by
  intro d
  have hinv : ∀ r, r ≤ d →
      let u := iterOp (L0 true n) r (intPlaq i j)
      (∀ a b, u Side.E a b = 0) ∧
      (∀ a b, a ≤ b → b < n → b < a + (d - r) → u Side.I a b = 0) ∧
      (∀ a b, a ≤ b → b < n → b = a + (d - r) → a < i + 1 → u Side.I a b = 0) ∧
      u Side.I (i + 1) (j - r) = -1 ∧
      (∀ k, k < n → margI n u k = 0) ∧
      (∀ k, k < n → margJ n u k = 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [iterOp, Nat.sub_zero]
      have hEI : Side.E ≠ Side.I := by decide
      refine ⟨fun a b => by simp [intPlaq, addVec, subVec, unitVec, hEI], ?_, ?_, ?_, ?_, ?_⟩
      · intro a b _ _ hlt
        unfold intPlaq addVec subVec unitVec
        have n1 : ¬ (a = i ∧ b = j) := by omega
        have n2 : ¬ (a = i ∧ b = j + 1) := by omega
        have n3 : ¬ (a = i + 1 ∧ b = j + 1) := by omega
        have n4 : ¬ (a = i + 1 ∧ b = j) := by omega
        simp [n1, n2, n3, n4]
      · intro a b _ _ heq hlt
        unfold intPlaq addVec subVec unitVec
        have n1 : ¬ (a = i ∧ b = j) := by omega
        have n2 : ¬ (a = i ∧ b = j + 1) := by omega
        have n3 : ¬ (a = i + 1 ∧ b = j + 1) := by omega
        have n4 : ¬ (a = i + 1 ∧ b = j) := by omega
        simp [n1, n2, n3, n4]
      · unfold intPlaq addVec subVec unitVec
        have n1 : ¬ (i + 1 = i ∧ j = j) := by omega
        have n2 : ¬ (i + 1 = i ∧ j = j + 1) := by omega
        have n3 : ¬ (i + 1 = i + 1 ∧ j = j + 1) := by omega
        simp [n1, n2, n3]; grind
      · intro k hk
        unfold margI
        simp only [hk, ↓reduceIte]
        by_cases hk1 : k = i
        · subst hk1
          have hcongr : sumTo n (fun b =>
              (if b ≤ k then intPlaq k j Side.E k b else 0) +
              (if k ≤ b then intPlaq k j Side.I k b else 0)) =
              sumTo n (fun b => (if b = j then (1 : Rat) else 0) - (if b = j + 1 then 1 else 0)) := by
            apply sumTo_congr; intro b _
            unfold intPlaq addVec subVec unitVec
            simp only [hEI, false_and, ↓reduceIte]
            by_cases e1 : b = j <;> by_cases e2 : b = j + 1 <;> (try omega) <;>
              by_cases hkb : k ≤ b <;> (try omega) <;> simp [e1, e2, hkb, show k ≠ k + 1 by omega] <;> grind
          rw [hcongr, sumTo_sub_eq,
              sumTo_single n j _ (by omega) (fun b _ hne => by simp [hne]),
              sumTo_single n (j + 1) _ hj (fun b _ hne => by simp [hne])]
          simp
        · by_cases hk2 : k = i + 1
          · subst hk2
            have hcongr : sumTo n (fun b =>
                (if b ≤ i + 1 then intPlaq i j Side.E (i + 1) b else 0) +
                (if i + 1 ≤ b then intPlaq i j Side.I (i + 1) b else 0)) =
                sumTo n (fun b => (if b = j + 1 then (1 : Rat) else 0) - (if b = j then 1 else 0)) := by
              apply sumTo_congr; intro b _
              unfold intPlaq addVec subVec unitVec
              simp only [hEI, false_and, ↓reduceIte]
              by_cases e1 : b = j <;> by_cases e2 : b = j + 1 <;> (try omega) <;>
                by_cases hkb : i + 1 ≤ b <;> (try omega) <;> simp [e1, e2, hkb, show i + 1 ≠ i by omega] <;> grind
            rw [hcongr, sumTo_sub_eq,
                sumTo_single n (j + 1) _ hj (fun b _ hne => by simp [hne]),
                sumTo_single n j _ (by omega) (fun b _ hne => by simp [hne])]
            simp
          · apply sumTo_zero; intro b _
            unfold intPlaq addVec subVec unitVec
            simp [hEI, hk1, hk2]
      · intro k hk
        unfold margJ
        simp only [hk, ↓reduceIte]
        by_cases hk1 : k = j
        · subst hk1
          have hcongr : sumTo n (fun a =>
              (if k ≤ a then intPlaq i k Side.E a k else 0) +
              (if a ≤ k then intPlaq i k Side.I a k else 0)) =
              sumTo n (fun a => (if a = i then (1 : Rat) else 0) - (if a = i + 1 then 1 else 0)) := by
            apply sumTo_congr; intro a _
            unfold intPlaq addVec subVec unitVec
            simp only [hEI, false_and, ↓reduceIte]
            by_cases e1 : a = i <;> by_cases e2 : a = i + 1 <;> (try omega) <;>
              by_cases hak : a ≤ k <;> (try omega) <;> simp [e1, e2, hak, show k ≠ k + 1 by omega] <;> grind
          rw [hcongr, sumTo_sub_eq,
              sumTo_single n i _ (by omega) (fun a _ hne => by simp [hne]),
              sumTo_single n (i + 1) _ (by omega) (fun a _ hne => by simp [hne])]
          simp
        · by_cases hk2 : k = j + 1
          · subst hk2
            have hcongr : sumTo n (fun a =>
                (if j + 1 ≤ a then intPlaq i j Side.E a (j + 1) else 0) +
                (if a ≤ j + 1 then intPlaq i j Side.I a (j + 1) else 0)) =
                sumTo n (fun a => (if a = i + 1 then (1 : Rat) else 0) - (if a = i then 1 else 0)) := by
              apply sumTo_congr; intro a _
              unfold intPlaq addVec subVec unitVec
              simp only [hEI, false_and, ↓reduceIte]
              by_cases e1 : a = i <;> by_cases e2 : a = i + 1 <;> (try omega) <;>
                by_cases hak : a ≤ j + 1 <;> (try omega) <;> simp [e1, e2, hak, show j + 1 ≠ j by omega] <;> grind
            rw [hcongr, sumTo_sub_eq,
                sumTo_single n (i + 1) _ (by omega) (fun a _ hne => by simp [hne]),
                sumTo_single n i _ (by omega) (fun a _ hne => by simp [hne])]
            simp
          · apply sumTo_zero; intro a _
            unfold intPlaq addVec subVec unitVec
            simp [hEI, hk1, hk2]
    | succ r ih =>
      intro hr
      obtain ⟨hE, hdist, hlow, hcorner, hmI, hmJ⟩ := ih (by omega)
      have hdiag_u : ∀ s k, k < n → iterOp (L0 true n) r (intPlaq i j) s k k = 0 := by
        intro s k hk
        cases s with
        | E => exact hE k k
        | I => exact hdist k k (Nat.le_refl k) hk (by omega)
      have hmarg := offDiag_preserves_zero_marginals n (iterOp (L0 true n) r (intPlaq i j)) hdiag_u hmI hmJ
      refine ⟨?_, ?_, ?_, ?_, hmarg.1, hmarg.2⟩
      · intro a' b'
        rw [iterOp_L0_succ]
        apply sumSites_zero; intro s a b _
        cases s with
        | E => rw [hE a b]; grind
        | I => rw [colL0_I_zero_E]; grind
      · intro a' b' _ _ hlt
        rw [iterOp_L0_succ]
        apply sumSites_zero; intro s a b hs
        cases s with
        | E => rw [hE a b]; grind
        | I =>
          by_cases hcol : colL0 true n Side.I a b Side.I a' b' = 0
          · rw [hcol]; grind
          · rcases colL0_I_support true n a b a' b' hcol with
              ⟨ha', hb'⟩ | ⟨_, ha', hb'⟩ | ⟨_, ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨_, ha', hb'⟩
            all_goals (rw [hdist a b hs.1 hs.2 (by omega)]; grind)
      · intro a' b' _ _ heq hlt
        rw [iterOp_L0_succ]
        apply sumSites_zero; intro s a b hs
        cases s with
        | E => rw [hE a b]; grind
        | I =>
          by_cases hcol : colL0 true n Side.I a b Side.I a' b' = 0
          · rw [hcol]; grind
          · rcases colL0_I_support true n a b a' b' hcol with
              ⟨ha', hb'⟩ | ⟨_, ha', hb'⟩ | ⟨_, ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨_, ha', hb'⟩
            · rw [hdist a b hs.1 hs.2 (by omega)]; grind
            · rw [hlow a b hs.1 hs.2 (by omega) (by omega)]; grind
            · rw [hdist a b hs.1 hs.2 (by omega)]; grind
            · rw [hdist a b hs.1 hs.2 (by omega)]; grind
            · rw [hlow a b hs.1 hs.2 (by omega) (by omega)]; grind
      · rw [iterOp_L0_succ]
        have hsingle : sumSites n (fun s a b =>
              iterOp (L0 true n) r (intPlaq i j) s a b * colL0 true n s a b Side.I (i + 1) (j - (r + 1))) =
            sumSites n (fun s a b =>
              unitVec Side.I (i + 1) (j - r) s a b * (-1 : Rat)) := by
          apply sumSites_congr; intro s a b hs
          cases s with
          | E => rw [hE a b]; simp [unitVec]
          | I =>
            by_cases hhit : a = i + 1 ∧ b = j - r
            · rcases hhit with ⟨ha_eq, hb_eq⟩
              rw [ha_eq, hb_eq]
              have heq_m : j - (r + 1) = (j - r) - 1 := by omega
              rw [heq_m, hcorner, colL0_I_vert_dn true n (i + 1) (j - r) (by omega)]
              simp [unitVec]
            · simp only [unitVec, hhit, ↓reduceIte, and_false]
              by_cases hcol : colL0 true n Side.I a b Side.I (i + 1) (j - (r + 1)) = 0
              · rw [hcol]; grind
              · rcases colL0_I_support true n a b (i + 1) (j - (r + 1)) hcol with
                  ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1, h2⟩
                · rw [hdist a b hs.1 hs.2 (by omega)]; grind
                · rw [hlow a b hs.1 hs.2 (by omega) (by omega)]; grind
                · rw [hdist a b hs.1 hs.2 (by omega)]; grind
                · rw [hdist a b hs.1 hs.2 (by omega)]; grind
                · exfalso; exact hhit ⟨h1.symm, by omega⟩
        rw [hsingle, sumSites_unit n Side.I (i + 1) (j - r) ⟨by omega, by omega⟩]
  obtain ⟨hE, _, hlow, hcorner, hmI, hmJ⟩ := hinv d (Nat.le_refl d)
  have hinv_all : ∀ r, r ≤ d → ∀ k, k < n →
      finePooled n (iterOp (L0 true n) r (intPlaq i j)) k = 0 := by
    intro r hr k hk
    obtain ⟨_, _, _, _, h1, h2⟩ := hinv r hr
    unfold finePooled; rw [h1 k hk, h2 k hk]; grind
  have hi_lt : i + 1 < n := by omega
  have hbond : bondCoord (coneD n (iterOp (L0 true n) d (intPlaq i j))) i =
      - (1 / ((2 * (2 * i + 3) : Nat) : Rat)) := by
    rw [bondCoord_coneD n _ i hi_lt, hmI i (by omega), hmI (i + 1) hi_lt,
        hE i i, hE (i + 1) (i + 1),
        hlow i i (Nat.le_refl _) (by omega) (by omega) (by omega)]
    have heq_j : j - d = i + 1 := by omega
    rw [heq_j] at hcorner
    rw [hcorner]
    grind
  refine ⟨hinv_all, hbond, ?_⟩
  have hden : ((2 * (2 * i + 3) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (2 * i + 3) ≠ 0)
  have hne : bondCoord (coneD n (iterOp (L0 true n) d (intPlaq i j))) i ≠ 0 := by
    rw [hbond]; grind
  obtain ⟨k, hk, hfk⟩ := exists_ne_zero_of_bondCoord_ne_zero n _ i hi_lt hne
  refine ⟨k, hk, ?_⟩
  simp only [iterOp]
  rw [finePooled_L0_cone_decomp, K1D_zero_of_zero false n _ (hinv_all d (Nat.le_refl d))]
  grind

/-! ## 5. `Cone3D(n)` even order-2 full closure (all `n ≥ 2`, `g = 0`) -/

/-- Mirror-even diagonal diamond at position `k` (`0 ≤ k ≤ n − 2`):
`(E,k,k) + (I,k,k) + (E,k+1,k+1) + (I,k+1,k+1) − 2(E,k+1,k) − 2(I,k,k+1)`.
At `k = 0` this is the even apex of `evenclosure/CLOSURE.md`. -/
def evenDiag (k : Nat) : Vec :=
  addVec
    (addVec
      (addVec (unitVec Side.E k k) (unitVec Side.I k k))
      (addVec (unitVec Side.E (k + 1) (k + 1)) (unitVec Side.I (k + 1) (k + 1))))
    (addVec
      (scaleVec (-2) (unitVec Side.E (k + 1) k))
      (scaleVec (-2) (unitVec Side.I k (k + 1))))

theorem evenDiag_even_kerR (n k : Nat) (hk : k + 1 < n) :
    partnerVec (evenDiag k) = evenDiag k ∧
    (∀ b, b < n → margI n (evenDiag k) b = 0) ∧
    (∀ b, b < n → finePooled n (evenDiag k) b = 0) := by
  have hev : partnerVec (evenDiag k) = evenDiag k := by
    funext s a b
    cases s with
    | E =>
      unfold partnerVec evenDiag addVec scaleVec unitVec Side.flip
      by_cases e1 : a = k ∧ b = k <;> by_cases e2 : a = k + 1 ∧ b = k + 1 <;>
        by_cases e3 : a = k + 1 ∧ b = k <;> by_cases e4 : b = k ∧ a = k <;>
        by_cases e5 : b = k + 1 ∧ a = k + 1 <;> by_cases e6 : b = k ∧ a = k + 1 <;>
        (try omega) <;> simp [e1, e2, e3, e4, e5, e6] <;> grind
    | I =>
      unfold partnerVec evenDiag addVec scaleVec unitVec Side.flip
      by_cases e1 : a = k ∧ b = k <;> by_cases e2 : a = k + 1 ∧ b = k + 1 <;>
        by_cases e3 : a = k ∧ b = k + 1 <;> by_cases e4 : b = k ∧ a = k <;>
        by_cases e5 : b = k + 1 ∧ a = k + 1 <;> by_cases e6 : b = k + 1 ∧ a = k <;>
        (try omega) <;> simp [e1, e2, e3, e4, e5, e6] <;> grind
  have hmI : ∀ b, b < n → margI n (evenDiag k) b = 0 := by
    intro b hb
    unfold margI
    simp only [hb, ↓reduceIte]
    by_cases hb1 : b = k
    · subst hb1
      have hcongr : sumTo n (fun j =>
          (if j ≤ b then evenDiag b Side.E b j else 0) +
          (if b ≤ j then evenDiag b Side.I b j else 0)) =
          sumTo n (fun j => (if j = b then (2 : Rat) else 0) - (if j = b + 1 then 2 else 0)) := by
        apply sumTo_congr; intro j _
        unfold evenDiag addVec scaleVec unitVec
        by_cases e1 : j = b <;> by_cases e2 : j = b + 1 <;> (try omega) <;>
          simp [e1, e2, show b ≠ b + 1 by omega] <;> grind
      rw [hcongr, sumTo_sub_eq,
          sumTo_single n b _ hb (fun j _ hne => by simp [hne]),
          sumTo_single n (b + 1) _ hk (fun j _ hne => by simp [hne])]
      simp
    · by_cases hb2 : b = k + 1
      · subst hb2
        have hcongr : sumTo n (fun j =>
            (if j ≤ k + 1 then evenDiag k Side.E (k + 1) j else 0) +
            (if k + 1 ≤ j then evenDiag k Side.I (k + 1) j else 0)) =
            sumTo n (fun j => (if j = k + 1 then (2 : Rat) else 0) - (if j = k then 2 else 0)) := by
          apply sumTo_congr; intro j _
          unfold evenDiag addVec scaleVec unitVec
          by_cases e1 : j = k + 1 <;> by_cases e2 : j = k <;> (try omega) <;>
            simp [e1, e2, show k + 1 ≠ k by omega, show k ≤ k + 1 by omega] <;> grind
        rw [hcongr, sumTo_sub_eq,
            sumTo_single n (k + 1) _ hk (fun j _ hne => by simp [hne]),
            sumTo_single n k _ (by omega) (fun j _ hne => by simp [hne])]
        simp
      · apply sumTo_zero; intro j _
        unfold evenDiag addVec scaleVec unitVec
        simp [hb1, hb2]
  have hR : ∀ b, b < n → finePooled n (evenDiag k) b = 0 := by
    intro b hb
    have hmJ : margJ n (evenDiag k) b = 0 := by
      rw [← margI_partner, hev]; exact hmI b hb
    unfold finePooled; rw [hmI b hb, hmJ]; grind
  exact ⟨hev, hmI, hR⟩

theorem evenDiag_dark_order1 (n k : Nat) (hk : k + 1 < n) :
    ∀ b, b < n → finePooled n (L0 true n (evenDiag k)) b = 0 := by
  obtain ⟨hev, _, hR⟩ := evenDiag_even_kerR n k hk
  exact cone_even_ker_dark_order1 n (evenDiag k) hev hR

/-- Diagonal column marginals sum cleanly on `E` and `I`:
`margI (colL0 E i i) + margI (colL0 I i i) = 2 * colK1D true n i`. -/
private theorem margI_colL0_diag_sum (n i : Nat) (hi : i < n) (r : Nat) (hr : r < n) :
    margI n (colL0 true n Side.E i i) r + margI n (colL0 true n Side.I i i) r =
      2 * colK1D true n i r := by
  have hE : margI n (colL0 true n Side.E i i) r =
      if i + 1 < n then 2 * radUp true i * ((if i + 1 = r then 1 else 0) - (if i = r then 1 else 0)) else 0 := by
    unfold colL0
    have hnot1 : ¬ i < i := Nat.lt_irrefl i
    have hnot2 : ¬ i + 1 ≤ i := by omega
    simp only [↓reduceIte, hnot1, hnot2, margI_add]
    have hz : margI n zeroVec r = 0 := by
      unfold margI; simp only [hr, ↓reduceIte]; apply sumTo_zero; intro _ _; simp [zeroVec]
    have hvert : margI n (if 0 < i then dipole Side.E i i Side.E i (i - 1) 2 else zeroVec) r = 0 := by
      by_cases hi0 : 0 < i
      · simp only [hi0, ↓reduceIte]
        unfold dipole margI
        simp only [hr, ↓reduceIte]
        by_cases hri : r = i
        · subst hri
          have hsplit : sumTo n (fun c =>
              (if c ≤ r then addVec (scaleVec 2 (unitVec Side.E r (r - 1))) (scaleVec (-2) (unitVec Side.E r r)) Side.E r c else 0) +
              (if r ≤ c then addVec (scaleVec 2 (unitVec Side.E r (r - 1))) (scaleVec (-2) (unitVec Side.E r r)) Side.I r c else 0)) =
              sumTo n (fun c => if c = r - 1 then (2 : Rat) else 0) -
              sumTo n (fun c => if c = r then 2 else 0) := by
            rw [← sumTo_sub_eq]
            apply sumTo_congr; intro c _
            simp only [addVec, scaleVec, unitVec]
            by_cases hcr : c ≤ r <;> by_cases e1 : c = r - 1 <;> by_cases e2 : c = r <;>
              (try omega) <;> simp [hcr, e1, e2] <;> grind
          rw [hsplit,
              sumTo_single n (r - 1) _ (by omega) (fun c _ hne => by simp [hne]),
              sumTo_single n r _ hr (fun c _ hne => by simp [hne])]
          simp
        · apply sumTo_zero; intro c _; simp [addVec, scaleVec, unitVec, hri]
      · simp [hi0, hz]
    have hrad : margI n (if i + 1 < n then dipole Side.E i i Side.E (i + 1) i (2 * radUp true i) else zeroVec) r =
        if i + 1 < n then 2 * radUp true i * ((if i + 1 = r then 1 else 0) - (if i = r then 1 else 0)) else 0 := by
      by_cases hi1 : i + 1 < n
      · simp only [hi1, ↓reduceIte]
        unfold dipole margI
        simp only [hr, ↓reduceIte]
        rw [sumTo_single n i _ hi (fun c _ hne => by simp [addVec, scaleVec, unitVec, hne])]
        simp only [addVec, scaleVec, unitVec]
        by_cases ir : i ≤ r <;> by_cases e1 : r = i + 1 <;> by_cases e2 : r = i <;>
          (try omega) <;> simp [ir, e1, e2] <;>
          (try (have : ¬ (i + 1 = r) := by omega; have : ¬ (i = r) := by omega; simp [*])) <;> grind
      · simp [hi1, hz]
    rw [hz, hvert, hrad]; grind
  have hI : margI n (colL0 true n Side.I i i) r =
      if 0 < i then 2 * radDn true i * ((if i - 1 = r then 1 else 0) - (if i = r then 1 else 0)) else 0 := by
    unfold colL0
    have hnot1 : ¬ i < i := Nat.lt_irrefl i
    have hnot2 : ¬ i + 1 ≤ i := by omega
    simp only [↓reduceIte, hnot1, hnot2, margI_add]
    have hz : margI n zeroVec r = 0 := by
      unfold margI; simp only [hr, ↓reduceIte]; apply sumTo_zero; intro _ _; simp [zeroVec]
    have hvert : margI n (if i + 1 < n then dipole Side.I i i Side.I i (i + 1) 2 else zeroVec) r = 0 := by
      by_cases hi1 : i + 1 < n
      · simp only [hi1, ↓reduceIte]
        unfold dipole margI
        simp only [hr, ↓reduceIte]
        by_cases hri : r = i
        · subst hri
          have hsplit : sumTo n (fun c =>
              (if c ≤ r then addVec (scaleVec 2 (unitVec Side.I r (r + 1))) (scaleVec (-2) (unitVec Side.I r r)) Side.E r c else 0) +
              (if r ≤ c then addVec (scaleVec 2 (unitVec Side.I r (r + 1))) (scaleVec (-2) (unitVec Side.I r r)) Side.I r c else 0)) =
              sumTo n (fun c => if c = r + 1 then (2 : Rat) else 0) -
              sumTo n (fun c => if c = r then 2 else 0) := by
            rw [← sumTo_sub_eq]
            apply sumTo_congr; intro c _
            simp only [addVec, scaleVec, unitVec]
            by_cases hrc : r ≤ c <;> by_cases e1 : c = r + 1 <;> by_cases e2 : c = r <;>
              (try omega) <;> simp [hrc, e1, e2] <;> grind
          rw [hsplit,
              sumTo_single n (r + 1) _ hi1 (fun c _ hne => by simp [hne]),
              sumTo_single n r _ hr (fun c _ hne => by simp [hne])]
          simp
        · apply sumTo_zero; intro c _; simp [addVec, scaleVec, unitVec, hri]
      · simp [hi1, hz]
    have hrad : margI n (if 0 < i then dipole Side.I i i Side.I (i - 1) i (2 * radDn true i) else zeroVec) r =
        if 0 < i then 2 * radDn true i * ((if i - 1 = r then 1 else 0) - (if i = r then 1 else 0)) else 0 := by
      by_cases hi0 : 0 < i
      · simp only [hi0, ↓reduceIte]
        unfold dipole margI
        simp only [hr, ↓reduceIte]
        rw [sumTo_single n i _ hi (fun c _ hne => by simp [addVec, scaleVec, unitVec, hne])]
        simp only [addVec, scaleVec, unitVec]
        by_cases ri : r ≤ i <;> by_cases e1 : r = i - 1 <;> by_cases e2 : r = i <;>
          (try omega) <;> simp [ri, e1, e2] <;>
          (try (have : ¬ (i - 1 = r) := by omega; have : ¬ (i = r) := by omega; simp [*])) <;> grind
      · simp [hi0, hz]
    rw [hz, hvert, hrad]; grind
  rw [hE, hI]
  unfold colK1D
  grind

/-- Every mirror-even state in `ker R` has `margI (L₀ v) = 0`. -/
theorem margI_L0_even_kerR_zero (n : Nat) (v : Vec)
    (heven : partnerVec v = v)
    (hmI : ∀ r, r < n → margI n v r = 0)
    (r : Nat) (hr : r < n) :
    margI n (L0 true n v) r = 0 := by
  unfold L0
  rw [margI_applyCols n _ v r hr]
  have hdiag_eq : ∀ i, v Side.I i i = v Side.E i i := by
    intro i
    have h := congrFun (congrFun (congrFun heven Side.I) i) i
    simpa [partnerVec, Side.flip] using h.symm
  unfold sumSites
  have hcongr : sumTo n (fun i => sumTo n (fun j =>
      (if j ≤ i then v Side.E i j * margI n (colL0 true n Side.E i j) r else 0) +
      (if i ≤ j then v Side.I i j * margI n (colL0 true n Side.I i j) r else 0))) =
      sumTo n (fun i => margI n v i * colK1D true n i r) := by
    apply sumTo_congr; intro i hi
    unfold margI; simp only [hi, ↓reduceIte]
    have hinner : sumTo n (fun j =>
        (if j ≤ i then v Side.E i j * margI n (colL0 true n Side.E i j) r else 0) +
        (if i ≤ j then v Side.I i j * margI n (colL0 true n Side.I i j) r else 0)) =
        sumTo n (fun j => colK1D true n i r *
          ((if j ≤ i then v Side.E i j else 0) + (if i ≤ j then v Side.I i j else 0))) := by
      apply sumTo_congr; intro j hj
      by_cases hij : i = j
      · subst hij
        simp only [Nat.le_refl, ↓reduceIte, hdiag_eq i]
        have hd := margI_colL0_diag_sum n i hi r hr
        grind
      · by_cases hji : j ≤ i
        · have hlt : j < i := by omega
          have hnot : ¬ (i ≤ j) := by omega
          simp only [hji, hnot, ↓reduceIte, margI_colL0_offDiag true n i j hlt hi r hr]; grind
        · have hlt : i < j := by omega
          have hij' : i ≤ j := by omega
          simp only [hji, hij', ↓reduceIte, margI_colL0_offDiag_I true n i j hlt hj r hr]; grind
    have hgoal : sumTo n (fun j =>
        (if j ≤ i then v Side.E i j * margI n (colL0 true n Side.E i j) r else 0) +
        (if i ≤ j then v Side.I i j * margI n (colL0 true n Side.I i j) r else 0)) =
        sumTo n (fun j => (if j ≤ i then v Side.E i j else 0) + (if i ≤ j then v Side.I i j else 0)) *
          colK1D true n i r := by
      rw [hinner, sumTo_mul]; grind
    exact hgoal
  rw [hcongr]
  apply sumTo_zero; intro i hi
  rw [hmI i hi]; grind

/-- Exact diagonal difference `(L₀ (evenDiag k))(E, a, a) − (L₀ (evenDiag k))(I, a, a)`:
supported exclusively at `a = k` and `a = k + 1`! -/
theorem L0_evenDiag_diagDiff (n k a : Nat) (hk : k + 1 < n) (ha : a < n) :
    L0 true n (evenDiag k) Side.E a a - L0 true n (evenDiag k) Side.I a a =
      if a = k then
        if k = 0 then -(4 / 3 : Rat)
        else - (((2 * (2 * k + 5) : Nat) : Rat) / (((2 * k + 1) * (2 * k + 3) : Nat) : Rat))
      else if a = k + 1 then
        if k + 2 = n then (4 : Rat) / (((2 * k + 1) * (2 * k + 3) : Nat) : Rat)
        else - (((2 * (2 * k - 1) : Int) : Rat) / (((2 * k + 1) * (2 * k + 3) : Nat) : Rat))
      else 0 := by
  -- Evaluate L0 on evenDiag k explicitly via its 6 basis sites!
  have heval : ∀ s : Side, L0 true n (evenDiag k) s a a =
      colL0 true n Side.E k k s a a + colL0 true n Side.I k k s a a +
      colL0 true n Side.E (k + 1) (k + 1) s a a + colL0 true n Side.I (k + 1) (k + 1) s a a +
      (-2) * colL0 true n Side.E (k + 1) k s a a + (-2) * colL0 true n Side.I k (k + 1) s a a := by
    intro s
    unfold L0
    simp only [evenDiag, applyCols_add, applyCols_scale, addVec, scaleVec]
    have hunit : ∀ s₀ i₀ j₀, validSite n s₀ i₀ j₀ →
        applyCols n (colL0 true n) (unitVec s₀ i₀ j₀) s a a = colL0 true n s₀ i₀ j₀ s a a := by
      intro s₀ i₀ j₀ hs₀
      unfold applyCols
      exact sumSites_unit n s₀ i₀ j₀ hs₀ (fun s' i' j' => colL0 true n s' i' j' s a a)
    rw [hunit Side.E k k ⟨Nat.le_refl k, by omega⟩,
        hunit Side.I k k ⟨Nat.le_refl k, by omega⟩,
        hunit Side.E (k + 1) (k + 1) ⟨Nat.le_refl _, hk⟩,
        hunit Side.I (k + 1) (k + 1) ⟨Nat.le_refl _, hk⟩,
        hunit Side.E (k + 1) k ⟨by omega, hk⟩,
        hunit Side.I k (k + 1) ⟨by omega, hk⟩]
    grind
  rw [heval Side.E, heval Side.I]
  rw [colL0_I_zero_E, colL0_I_zero_E, colL0_I_zero_E,
      colL0_E_zero_I, colL0_E_zero_I, colL0_E_zero_I]
  have d1 : ((2 * k + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have d2 : ((2 * k + 3 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  have heq3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  by_cases ha1 : a = k
  · subst ha1
    simp only [↓reduceIte]
    have hE1 : colL0 true n Side.E a a Side.E a a =
        - (2 * radUp true a) - (if 0 < a then (2 : Rat) else 0) := by
      unfold colL0 dipole addVec scaleVec unitVec zeroVec
      dsimp only
      have n1 : ¬ (a = a + 1 ∧ a = a) := by omega
      have n2 : ¬ (a < a) := Nat.lt_irrefl a
      have n3 : ¬ (a + 1 ≤ a) := by omega
      simp only [hk, n1, n2, n3, ↓reduceIte, true_and]
      by_cases ha0 : 0 < a
      · have n4 : ¬ (a = a ∧ a = a - 1) := by omega
        simp [ha0, n4]; grind
      · simp [ha0]
    have hE2 : colL0 true n Side.E (a + 1) (a + 1) Side.E a a = 0 := by
      unfold colL0 dipole addVec scaleVec unitVec zeroVec
      dsimp only
      have n0 : ¬ (a = a + 1 ∧ a = a + 1) := by omega
      have n1 : ¬ (a = a + 1 + 1 ∧ a = a + 1) := by omega
      have n2 : ¬ (a + 1 < a + 1) := Nat.lt_irrefl _
      have n3 : ¬ (a + 1 + 1 ≤ a + 1) := by omega
      have n4 : ¬ (a = a + 1 ∧ a = a + 1 - 1) := by omega
      simp only [n0, n1, n2, n3, n4, ↓reduceIte, true_and]
      by_cases c1 : a + 1 + 1 < n <;> simp [c1]
    have hE3 : colL0 true n Side.E (a + 1) a Side.E a a = radDn true (a + 1) := by
      unfold colL0 dipole addVec scaleVec unitVec zeroVec
      dsimp only
      have hne : a + 1 ≠ a := by omega
      have hlt : a < a + 1 := by omega
      have hle : a + 1 ≤ a + 1 := Nat.le_refl _
      have n0 : ¬ (a = a + 1 ∧ a = a) := by omega
      have n1 : ¬ (a = a + 1 + 1 ∧ a = a) := by omega
      have n3 : ¬ (a = a + 1 ∧ a = a + 1) := by omega
      have n4 : ¬ (a = a + 1 ∧ a = a - 1) := by omega
      have heq_m : (a + 1) - 1 = a := by omega
      simp only [hne, hlt, hle, n0, n1, n3, n4, heq_m, ↓reduceIte, true_and]
      by_cases c1 : a + 1 + 1 < n <;> by_cases c4 : 0 < a <;> simp [c1, c4] <;> grind
    have hI1 : colL0 true n Side.I a a Side.I a a =
        - (if 0 < a then 2 * radDn true a else 0) - 2 := by
      unfold colL0 dipole addVec scaleVec unitVec zeroVec
      dsimp only
      have n1 : ¬ (a + 1 ≤ a) := by omega
      have n3 : ¬ (a = a ∧ a = a + 1) := by omega
      have n4 : ¬ (a < a) := Nat.lt_irrefl a
      simp only [hk, n1, n3, n4, ↓reduceIte, true_and]
      by_cases ha0 : 0 < a
      · have n2 : ¬ (a = a - 1 ∧ a = a) := by omega
        simp [ha0, n2]; grind
      · simp [ha0]; grind
    have hI2 : colL0 true n Side.I (a + 1) (a + 1) Side.I a a = 0 := by
      unfold colL0 dipole addVec scaleVec unitVec zeroVec
      dsimp only
      have n0 : ¬ (a = a + 1 ∧ a = a + 1) := by omega
      have n1 : ¬ (a + 1 + 1 ≤ a + 1) := by omega
      have n2 : ¬ (a = a + 1 - 1 ∧ a = a + 1) := by omega
      have n3 : ¬ (a = a + 1 ∧ a = a + 1 + 1) := by omega
      have n4 : ¬ (a + 1 < a + 1) := Nat.lt_irrefl _
      simp only [n0, n1, n2, n3, n4, ↓reduceIte, true_and]
      by_cases c3 : a + 1 + 1 < n <;> simp [c3]
    have hI3 : colL0 true n Side.I a (a + 1) Side.I a a = 1 := by
      unfold colL0 dipole addVec scaleVec unitVec zeroVec
      dsimp only
      have hne : a ≠ a + 1 := by omega
      have hlt : a < a + 1 := by omega
      have hle : a + 1 ≤ a + 1 := Nat.le_refl _
      have n0 : ¬ (a = a ∧ a = a + 1) := by omega
      have n1 : ¬ (a = a + 1 ∧ a = a + 1) := by omega
      have n2 : ¬ (a = a - 1 ∧ a = a + 1) := by omega
      have n3 : ¬ (a = a ∧ a = a + 1 + 1) := by omega
      have heq_m : (a + 1) - 1 = a := by omega
      simp only [hne, hlt, hle, n0, n1, n2, n3, heq_m, ↓reduceIte, true_and]
      by_cases c2 : 0 < a <;> by_cases c3 : a + 1 + 1 < n <;> simp [c2, c3] <;> grind
    rw [hE1, hE2, hE3, hI1, hI2, hI3]
    unfold radUp radDn
    simp only [↓reduceIte, heq3]
    by_cases ha0 : a = 0
    · subst ha0; simp; grind
    · have hapos : 0 < a := by omega
      simp only [ha0, hapos, ↓reduceIte]
      have h21 : (2 * (a : Rat) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * a + 1 ≠ 0)
      have h23 : (2 * (a : Rat) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * a + 3 ≠ 0)
      push_cast
      have hstep :
          (- (2 * ((2 * ((a : Rat) + 1)) / (2 * (a : Rat) + 1))) - 2 + 0 + 0 + 0 +
            (-2) * ((2 * ((a : Rat) + 1)) / (2 * (a : Rat) + 3)) + (-2) * 0) -
          (0 + (- (2 * ((2 * (a : Rat)) / (2 * (a : Rat) + 1))) - 2) + 0 + 0 + (-2) * 0 + (-2) * 1) =
          (-4 : Rat) / (2 * (a : Rat) + 1) + (2 * (2 * (a : Rat) + 3) - 4 * ((a : Rat) + 1)) / (2 * (a : Rat) + 3) := by
        grind
      rw [hstep, rat_add_div_eq _ _ _ _ h21 h23, rat_neg_div _ _ (rat_mul_ne_zero h21 h23)]
      apply rat_div_eq_of_mul_eq _ _ _ _ (rat_mul_ne_zero h21 h23) (rat_mul_ne_zero h21 h23)
      grind
  · by_cases ha2 : a = k + 1
    · subst ha2
      simp only [ha1, ↓reduceIte]
      have hE1 : colL0 true n Side.E k k Side.E (k + 1) (k + 1) = 0 := by
        unfold colL0 dipole addVec scaleVec unitVec zeroVec
        dsimp only
        have n0 : ¬ (k + 1 = k ∧ k + 1 = k) := by omega
        have n1 : ¬ (k + 1 = k + 1 ∧ k + 1 = k) := by omega
        have n2 : ¬ (k < k) := Nat.lt_irrefl k
        have n3 : ¬ (k + 1 ≤ k) := by omega
        have n4 : ¬ (k + 1 = k ∧ k + 1 = k - 1) := by omega
        simp only [hk, n0, n1, n2, n3, n4, ↓reduceIte, true_and]
        by_cases c4 : 0 < k <;> simp [c4]
      have hE2 : colL0 true n Side.E (k + 1) (k + 1) Side.E (k + 1) (k + 1) =
          - (if k + 2 < n then 2 * radUp true (k + 1) else 0) - 2 := by
        unfold colL0 dipole addVec scaleVec unitVec zeroVec
        dsimp only
        have hpos : 0 < k + 1 := Nat.succ_pos k
        have n1 : ¬ (k + 1 = k + 1 + 1 ∧ k + 1 = k + 1) := by omega
        have n2 : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
        have n3 : ¬ (k + 1 + 1 ≤ k + 1) := by omega
        have n4 : ¬ (k + 1 = k + 1 ∧ k + 1 = k + 1 - 1) := by omega
        simp only [hpos, n1, n2, n3, n4, ↓reduceIte, true_and]
        by_cases c1 : k + 1 + 1 < n
        · have c1' : k + 2 < n := by omega
          simp only [c1, c1', ↓reduceIte]; grind
        · have c1' : ¬ (k + 2 < n) := by omega
          simp only [c1, c1', ↓reduceIte]; grind
      have hE3 : colL0 true n Side.E (k + 1) k Side.E (k + 1) (k + 1) = 1 := by
        unfold colL0 dipole addVec scaleVec unitVec zeroVec
        dsimp only
        have hne : k + 1 ≠ k := by omega
        have hlt : k < k + 1 := by omega
        have hle : k + 1 ≤ k + 1 := Nat.le_refl _
        have n0 : ¬ (k + 1 = k + 1 ∧ k + 1 = k) := by omega
        have n1 : ¬ (k + 1 = k + 1 + 1 ∧ k + 1 = k) := by omega
        have n2 : ¬ (k + 1 = k + 1 - 1 ∧ k + 1 = k) := by omega
        have n4 : ¬ (k + 1 = k + 1 ∧ k + 1 = k - 1) := by omega
        simp only [hne, hlt, hle, n0, n1, n2, n4, ↓reduceIte, true_and]
        by_cases c1 : k + 1 + 1 < n <;> by_cases c4 : 0 < k <;> simp [c1, c4] <;> grind
      have hI1 : colL0 true n Side.I k k Side.I (k + 1) (k + 1) = 0 := by
        unfold colL0 dipole addVec scaleVec unitVec zeroVec
        dsimp only
        have n0 : ¬ (k + 1 = k ∧ k + 1 = k) := by omega
        have n1 : ¬ (k + 1 ≤ k) := by omega
        have n2 : ¬ (k + 1 = k - 1 ∧ k + 1 = k) := by omega
        have n3 : ¬ (k + 1 = k ∧ k + 1 = k + 1) := by omega
        have n4 : ¬ (k < k) := Nat.lt_irrefl k
        simp only [hk, n0, n1, n2, n3, n4, ↓reduceIte, true_and]
        by_cases c2 : 0 < k <;> simp [c2]
      have hI2 : colL0 true n Side.I (k + 1) (k + 1) Side.I (k + 1) (k + 1) =
          - (2 * radDn true (k + 1)) - (if k + 2 < n then (2 : Rat) else 0) := by
        unfold colL0 dipole addVec scaleVec unitVec zeroVec
        dsimp only
        have hpos : 0 < k + 1 := Nat.succ_pos k
        have n1 : ¬ (k + 1 + 1 ≤ k + 1) := by omega
        have n2 : ¬ (k + 1 = k + 1 - 1 ∧ k + 1 = k + 1) := by omega
        have n3 : ¬ (k + 1 = k + 1 ∧ k + 1 = k + 1 + 1) := by omega
        have n4 : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
        simp only [hpos, n1, n2, n3, n4, ↓reduceIte, true_and]
        by_cases c3 : k + 1 + 1 < n
        · have c3' : k + 2 < n := by omega
          simp only [c3, c3', ↓reduceIte]; grind
        · have c3' : ¬ (k + 2 < n) := by omega
          simp only [c3, c3', ↓reduceIte]; grind
      have hI3 : colL0 true n Side.I k (k + 1) Side.I (k + 1) (k + 1) = radUp true k := by
        unfold colL0 dipole addVec scaleVec unitVec zeroVec
        dsimp only
        have hne : k ≠ k + 1 := by omega
        have hlt : k < k + 1 := by omega
        have hle : k + 1 ≤ k + 1 := Nat.le_refl _
        have n0 : ¬ (k + 1 = k ∧ k + 1 = k + 1) := by omega
        have n2 : ¬ (k + 1 = k - 1 ∧ k + 1 = k + 1) := by omega
        have n3 : ¬ (k + 1 = k ∧ k + 1 = k + 1 + 1) := by omega
        have n4 : ¬ (k + 1 = k ∧ k + 1 = k + 1 - 1) := by omega
        simp only [hne, hlt, hle, n0, n2, n3, n4, ↓reduceIte, true_and]
        by_cases c2 : 0 < k <;> by_cases c3 : k + 1 + 1 < n <;> simp [c2, c3] <;> grind
      rw [hE1, hE2, hE3, hI1, hI2, hI3]
      unfold radUp radDn
      simp only [↓reduceIte, heq3]
      have h21 : (2 * (k : Rat) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
      have h23 : (2 * (k : Rat) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
      by_cases htop : k + 2 = n
      · have hnot : ¬ (k + 2 < n) := by omega
        simp only [hnot, ↓reduceIte]
        simp only [htop, ↓reduceIte]
        push_cast
        have hstep : (0 + 0 + (-0 - 2) + 0 + (-2) * 1 + (-2) * 0) -
            (0 + 0 + 0 + (- (2 * ((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 3))) - 0) +
             (-2) * 0 + (-2) * ((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 1))) =
            (4 * ((k : Rat) + 1)) / (2 * (k : Rat) + 3) +
              (4 * ((k : Rat) + 1) - 4 * (2 * (k : Rat) + 1)) / (2 * (k : Rat) + 1) := by
          grind
        rw [hstep, rat_add_div_eq _ _ _ _ h23 h21]
        apply rat_div_eq_of_mul_eq _ _ _ _ (rat_mul_ne_zero h23 h21) (rat_mul_ne_zero h21 h23)
        grind
      · have hlt2 : k + 2 < n := by omega
        simp only [htop, hlt2, ↓reduceIte]
        push_cast
        have hstep : (0 + 0 + (- (2 * ((2 * ((k : Rat) + 1 + 1)) / (2 * (k : Rat) + 3))) - 2) + 0 + (-2) * 1 + (-2) * 0) -
            (0 + 0 + 0 + (- (2 * ((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 3))) - 2) +
             (-2) * 0 + (-2) * ((2 * ((k : Rat) + 1)) / (2 * (k : Rat) + 1))) =
            (-4 : Rat) / (2 * (k : Rat) + 3) +
              (4 * ((k : Rat) + 1) - 2 * (2 * (k : Rat) + 1)) / (2 * (k : Rat) + 1) := by
          grind
        rw [hstep, rat_add_div_eq _ _ _ _ h23 h21, rat_neg_div _ _ (rat_mul_ne_zero h21 h23)]
        apply rat_div_eq_of_mul_eq _ _ _ _ (rat_mul_ne_zero h23 h21) (rat_mul_ne_zero h21 h23)
        grind
    · simp only [ha1, ha2, ↓reduceIte]
      have zE : ∀ x y, (x = k ∧ y = k ∨ x = k + 1 ∧ y = k + 1 ∨ x = k + 1 ∧ y = k) →
          colL0 true n Side.E x y Side.E a a = 0 := by
        intro x y hxy
        exact Classical.byContradiction fun hnz => by
          rcases colL0_E_support true n x y a a hnz with h | h | h | h | h
          all_goals rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have zI : ∀ x y, (x = k ∧ y = k ∨ x = k + 1 ∧ y = k + 1 ∨ x = k ∧ y = k + 1) →
          colL0 true n Side.I x y Side.I a a = 0 := by
        intro x y hxy
        exact Classical.byContradiction fun hnz => by
          rcases colL0_I_support true n x y a a hnz with h | h | h | h | h
          all_goals rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [zE k k (Or.inl ⟨rfl, rfl⟩),
          zE (k + 1) (k + 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
          zE (k + 1) k (Or.inr (Or.inr ⟨rfl, rfl⟩)),
          zI k k (Or.inl ⟨rfl, rfl⟩),
          zI (k + 1) (k + 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
          zI k (k + 1) (Or.inr (Or.inr ⟨rfl, rfl⟩))]
      grind

/-- Exact tridiagonal order-2 bond matrix `M[k, j]` of the `n − 1` even diagonal diamonds
`evenDiag k` (`0 ≤ k ≤ n − 2`, `0 ≤ j ≤ n − 2`). -/
def evenDiagBond (n k j : Nat) : Rat :=
  if j + 1 = k then
    ((2 * k + 5 : Nat) : Rat) / (((2 * k + 1) * (2 * k + 1) * (2 * k + 3) : Nat) : Rat)
  else if j = k then
    if k = 0 ∧ k + 2 = n then -(8 / 9 : Rat)
    else if k = 0 then -(7 / 9 : Rat)
    else if k + 2 = n then
      - (((4 * k * k + 20 * k + 17 : Nat) : Rat) /
         (((2 * k + 1) * (2 * k + 1) * (2 * k + 3) * (2 * k + 3) : Nat) : Rat))
    else
      - (((16 * (k + 1) : Nat) : Rat) /
         (((2 * k + 1) * (2 * k + 1) * (2 * k + 3) * (2 * k + 3) : Nat) : Rat))
  else if j = k + 1 then
    if k + 2 = n then 0
    else - (((2 * k - 1 : Int) : Rat) /
            (((2 * k + 1) * (2 * k + 3) * (2 * k + 3) : Nat) : Rat))
  else 0

/-- **Exact tridiagonal order-2 bond formula for `evenDiag k` (all `n ≥ 2`, all `k, j < n − 1`).** -/
theorem bondCoord_coneD_L0_evenDiag (n k j : Nat) (hk : k + 1 < n) (hj : j + 1 < n) :
    bondCoord (coneD n (L0 true n (evenDiag k))) j = evenDiagBond n k j := by
  obtain ⟨hev, hmI, _⟩ := evenDiag_even_kerR n k hk
  rw [bondCoord_coneD n _ j hj,
      margI_L0_even_kerR_zero n _ hev hmI j (by omega),
      margI_L0_even_kerR_zero n _ hev hmI (j + 1) hj]
  have hdiff_j := L0_evenDiag_diagDiff n k j hk (by omega)
  have hdiff_j1 := L0_evenDiag_diagDiff n k (j + 1) hk hj
  have hsub : (0 + L0 true n (evenDiag k) Side.E j j - L0 true n (evenDiag k) Side.I j j) /
        ((2 * (2 * j + 1) : Nat) : Rat) +
      (0 - L0 true n (evenDiag k) Side.E (j + 1) (j + 1) + L0 true n (evenDiag k) Side.I (j + 1) (j + 1)) /
        ((2 * (2 * j + 3) : Nat) : Rat) =
      (L0 true n (evenDiag k) Side.E j j - L0 true n (evenDiag k) Side.I j j) /
        ((2 * (2 * j + 1) : Nat) : Rat) -
      (L0 true n (evenDiag k) Side.E (j + 1) (j + 1) - L0 true n (evenDiag k) Side.I (j + 1) (j + 1)) /
        ((2 * (2 * j + 3) : Nat) : Rat) := by
    have d1 : ((2 * (2 * j + 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (2 * j + 1) ≠ 0)
    have d2 : ((2 * (2 * j + 3) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (2 * j + 3) ≠ 0)
    grind
  rw [hsub, hdiff_j, hdiff_j1]
  unfold evenDiagBond
  have c21 : (2 * (k : Rat) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have c23 : (2 * (k : Rat) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  by_cases h1 : j + 1 = k
  · have hjk : j ≠ k := by omega
    have hjk1 : j ≠ k + 1 := by omega
    have hk0 : k ≠ 0 := by omega
    have heq2j3 : 2 * j + 3 = 2 * k + 1 := by omega
    simp only [h1, hjk, hjk1, hk0, ↓reduceIte, heq2j3]
    push_cast
    have hd1 : (2 * (k : Rat) + 1) * (2 * (k : Rat) + 3) ≠ 0 := rat_mul_ne_zero c21 c23
    have hd2 : 2 * (2 * (k : Rat) + 1) ≠ 0 := rat_mul_ne_zero (by decide) c21
    rw [rat_neg_div _ _ hd1, rat_div_div _ _ _ hd1 hd2]
    have hlhs : 0 / (2 * (2 * (j : Rat) + 1)) -
        (-(2 * (2 * (k : Rat) + 5))) / (((2 * (k : Rat) + 1) * (2 * (k : Rat) + 3)) * (2 * (2 * (k : Rat) + 1))) =
        (2 * (2 * (k : Rat) + 5)) / (((2 * (k : Rat) + 1) * (2 * (k : Rat) + 3)) * (2 * (2 * (k : Rat) + 1))) := by
      rw [← rat_neg_div _ _ (rat_mul_ne_zero hd1 hd2)]; grind
    rw [hlhs]
    apply rat_div_eq_of_mul_eq _ _ _ _ (rat_mul_ne_zero hd1 hd2) (rat_mul_ne_zero (rat_mul_ne_zero c21 c21) c23)
    grind
  · by_cases h2 : j = k
    · subst h2
      have hn1 : j + 1 ≠ j := by omega
      simp only [hn1, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0
        by_cases hn2 : 0 + 2 = n <;> simp [hn2] <;> grind
      · by_cases htop : j + 2 = n
        · simp only [hj0, htop, false_and, ↓reduceIte]
          push_cast
          have hd12 : (2 * (j : Rat) + 1) * (2 * (j : Rat) + 3) ≠ 0 := rat_mul_ne_zero c21 c23
          have hdA : 2 * (2 * (j : Rat) + 1) ≠ 0 := rat_mul_ne_zero (by decide) c21
          have hdB : 2 * (2 * (j : Rat) + 3) ≠ 0 := rat_mul_ne_zero (by decide) c23
          have dA : ((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 1)) ≠ 0 := rat_mul_ne_zero hd12 hdA
          have dB : ((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 3)) ≠ 0 := rat_mul_ne_zero hd12 hdB
          have dC : (2 * (j : Rat) + 1) * (2 * (j : Rat) + 1) * (2 * (j : Rat) + 3) * (2 * (j : Rat) + 3) ≠ 0 :=
            rat_mul_ne_zero (rat_mul_ne_zero (rat_mul_ne_zero c21 c21) c23) c23
          rw [rat_neg_div _ _ hd12, rat_div_div _ _ _ hd12 hdA, rat_div_div _ _ _ hd12 hdB,
              show (-(2 * (2 * (j : Rat) + 5))) / (((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 1))) -
                   4 / (((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 3))) =
                   (-(2 * (2 * (j : Rat) + 5))) / (((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 1))) +
                   (-4 : Rat) / (((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 3))) by
                rw [← rat_neg_div 4 _ dB]; grind,
              rat_add_div_eq _ _ _ _ dA dB, rat_neg_div _ _ dC]
          apply rat_div_eq_of_mul_eq _ _ _ _ (rat_mul_ne_zero dA dB) dC
          grind
        · simp only [hj0, htop, false_and, ↓reduceIte]
          push_cast
          have hd12 : (2 * (j : Rat) + 1) * (2 * (j : Rat) + 3) ≠ 0 := rat_mul_ne_zero c21 c23
          have hdA : 2 * (2 * (j : Rat) + 1) ≠ 0 := rat_mul_ne_zero (by decide) c21
          have hdB : 2 * (2 * (j : Rat) + 3) ≠ 0 := rat_mul_ne_zero (by decide) c23
          have dA : ((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 1)) ≠ 0 := rat_mul_ne_zero hd12 hdA
          have dB : ((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 3)) ≠ 0 := rat_mul_ne_zero hd12 hdB
          have dC : (2 * (j : Rat) + 1) * (2 * (j : Rat) + 1) * (2 * (j : Rat) + 3) * (2 * (j : Rat) + 3) ≠ 0 :=
            rat_mul_ne_zero (rat_mul_ne_zero (rat_mul_ne_zero c21 c21) c23) c23
          rw [rat_neg_div _ _ hd12, rat_neg_div _ _ hd12, rat_div_div _ _ _ hd12 hdA, rat_div_div _ _ _ hd12 hdB,
              show (-(2 * (2 * (j : Rat) + 5))) / (((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 1))) -
                   (-(2 * (2 * (j : Rat) - 1))) / (((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 3))) =
                   (-(2 * (2 * (j : Rat) + 5))) / (((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 1))) +
                   (2 * (2 * (j : Rat) - 1)) / (((2 * (j : Rat) + 1) * (2 * (j : Rat) + 3)) * (2 * (2 * (j : Rat) + 3))) by
                rw [← rat_neg_div _ _ dB]; grind,
              rat_add_div_eq _ _ _ _ dA dB, rat_neg_div _ _ dC]
          apply rat_div_eq_of_mul_eq _ _ _ _ (rat_mul_ne_zero dA dB) dC
          grind
    · by_cases h3 : j = k + 1
      · subst h3
        have hnot_top : ¬ (k + 2 = n) := by omega
        have hn1 : k + 1 + 1 ≠ k := by omega
        have hn2 : k + 1 + 1 ≠ k + 1 := by omega
        have heq23 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        simp only [h1, h2, hnot_top, hn1, hn2, ↓reduceIte, heq23]
        push_cast
        have hd12 : (2 * (k : Rat) + 1) * (2 * (k : Rat) + 3) ≠ 0 := rat_mul_ne_zero c21 c23
        have hdB : 2 * (2 * (k : Rat) + 3) ≠ 0 := rat_mul_ne_zero (by decide) c23
        have dB : ((2 * (k : Rat) + 1) * (2 * (k : Rat) + 3)) * (2 * (2 * (k : Rat) + 3)) ≠ 0 := rat_mul_ne_zero hd12 hdB
        have dC : (2 * (k : Rat) + 1) * (2 * (k : Rat) + 3) * (2 * (k : Rat) + 3) ≠ 0 :=
          rat_mul_ne_zero (rat_mul_ne_zero c21 c23) c23
        rw [rat_neg_div _ _ hd12, rat_div_div _ _ _ hd12 hdB, rat_neg_div _ _ dC]
        have hz : (0 : Rat) / (2 * (2 * ((k : Rat) + 1) + 3)) = 0 := by grind
        rw [hz]
        have hsub0 : (-(2 * (2 * (k : Rat) - 1))) / (((2 * (k : Rat) + 1) * (2 * (k : Rat) + 3)) * (2 * (2 * (k : Rat) + 3))) - 0 =
            (-(2 * (2 * (k : Rat) - 1))) / (((2 * (k : Rat) + 1) * (2 * (k : Rat) + 3)) * (2 * (2 * (k : Rat) + 3))) := by grind
        rw [hsub0]
        apply rat_div_eq_of_mul_eq _ _ _ _ dB dC
        grind
      · have hn4 : j + 1 ≠ k + 1 := by omega
        simp only [h1, h2, h3, hn4, ↓reduceIte]; grind

private theorem evenDiagBond_sub_pos (n k : Nat) (hk : 1 ≤ k) :
    0 < evenDiagBond n k (k - 1) := by
  unfold evenDiagBond
  have h1 : (k - 1) + 1 = k := by omega
  simp only [h1, ↓reduceIte]
  have hnum : (0 : Rat) < ((2 * k + 5 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * k + 5)
  have hden : (0 : Rat) < (((2 * k + 1) * (2 * k + 1) * (2 * k + 3) : Nat) : Rat) := by
    have : 0 < (2 * k + 1) * (2 * k + 1) * (2 * k + 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  exact rat_div_pos hnum hden

private theorem evenDiagBond_diag_neg (n k : Nat) (hk : k + 1 < n) :
    evenDiagBond n k k < 0 := by
  unfold evenDiagBond
  have h1 : k + 1 ≠ k := by omega
  simp only [h1, ↓reduceIte]
  by_cases h0 : k = 0
  · subst h0
    by_cases hn2 : 0 + 2 = n
    · simp only [hn2, and_self, ↓reduceIte]; grind
    · simp only [hn2, and_false, ↓reduceIte]; grind
  · by_cases htop : k + 2 = n
    · simp only [h0, htop, false_and, ↓reduceIte]
      have hnum : (0 : Rat) < ((4 * k * k + 20 * k + 17 : Nat) : Rat) := by
        exact_mod_cast (by omega : 0 < 4 * k * k + 20 * k + 17)
      have hden : (0 : Rat) < (((2 * k + 1) * (2 * k + 1) * (2 * k + 3) * (2 * k + 3) : Nat) : Rat) := by
        have : 0 < (2 * k + 1) * (2 * k + 1) * (2 * k + 3) * (2 * k + 3) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
        exact_mod_cast this
      have hpos := rat_div_pos hnum hden
      grind
    · simp only [h0, htop, false_and, ↓reduceIte]
      have hnum : (0 : Rat) < ((16 * (k + 1) : Nat) : Rat) := by
        exact_mod_cast (by omega : 0 < 16 * (k + 1))
      have hden : (0 : Rat) < (((2 * k + 1) * (2 * k + 1) * (2 * k + 3) * (2 * k + 3) : Nat) : Rat) := by
        have : 0 < (2 * k + 1) * (2 * k + 1) * (2 * k + 3) * (2 * k + 3) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
        exact_mod_cast this
      have hpos := rat_div_pos hnum hden
      grind

private theorem evenDiagBond_super_neg (n k : Nat) (hk1 : 1 ≤ k) (hk2 : k + 2 < n) :
    evenDiagBond n k (k + 1) < 0 := by
  unfold evenDiagBond
  have h1 : (k + 1) + 1 ≠ k := by omega
  have h2 : k + 1 ≠ k := by omega
  have h3 : k + 2 ≠ n := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  have hnum : (0 : Rat) < ((2 * k - 1 : Int) : Rat) := by
    have : (0 : Int) < (2 * k - 1 : Int) := by omega
    exact_mod_cast this
  have hden : (0 : Rat) < (((2 * k + 1) * (2 * k + 3) * (2 * k + 3) : Nat) : Rat) := by
    have : 0 < (2 * k + 1) * (2 * k + 3) * (2 * k + 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  have hpos := rat_div_pos hnum hden
  grind

private theorem sumTo_tridiag_col (n j : Nat) (hj : j + 1 < n) (c : Nat → Rat) :
    sumTo (n - 1) (fun k => c k * evenDiagBond n k j) =
      (if 0 < j then c (j - 1) * evenDiagBond n (j - 1) j else 0) +
      c j * evenDiagBond n j j +
      (if j + 2 < n then c (j + 1) * evenDiagBond n (j + 1) j else 0) := by
  have hsplit : sumTo (n - 1) (fun k => c k * evenDiagBond n k j) =
      sumTo (n - 1) (fun k => if 0 < j ∧ k = j - 1 then c k * evenDiagBond n k j else 0) +
      sumTo (n - 1) (fun k => if k = j then c k * evenDiagBond n k j else 0) +
      sumTo (n - 1) (fun k => if j + 2 < n ∧ k = j + 1 then c k * evenDiagBond n k j else 0) := by
    rw [← sumTo_add_eq, ← sumTo_add_eq]
    apply sumTo_congr; intro k hk
    by_cases e1 : k = j - 1 ∧ 0 < j
    · have e2 : k ≠ j := by omega
      have e3 : ¬ (j + 2 < n ∧ k = j + 1) := by omega
      simp [e1.1, e1.2, e2, e3]; grind
    · by_cases e2 : k = j
      · have e1' : ¬ (0 < j ∧ k = j - 1) := by omega
        have e3 : ¬ (j + 2 < n ∧ k = j + 1) := by omega
        simp [e1', e2, e3]; grind
      · by_cases e3 : j + 2 < n ∧ k = j + 1
        · have e1' : ¬ (0 < j ∧ k = j - 1) := by omega
          simp [e1', e2, e3.1, e3.2]; grind
        · have e1' : ¬ (0 < j ∧ k = j - 1) := by omega
          have hz : evenDiagBond n k j = 0 := by
            unfold evenDiagBond
            have a1 : j + 1 ≠ k := by omega
            have a2 : j ≠ k := by omega
            have a3 : j ≠ k + 1 := by omega
            simp [a1, a2, a3]
          simp [e1', e2, e3, hz]
  rw [hsplit]
  have s1 : sumTo (n - 1) (fun k => if 0 < j ∧ k = j - 1 then c k * evenDiagBond n k j else 0) =
      if 0 < j then c (j - 1) * evenDiagBond n (j - 1) j else 0 := by
    by_cases hj0 : 0 < j
    · rw [sumTo_single (n - 1) (j - 1) _ (by omega) (fun k _ hne => by simp [hne])]
      simp [hj0]
    · rw [sumTo_zero (n - 1) _ (fun k _ => by simp [hj0])]
      simp [hj0]
  have s2 : sumTo (n - 1) (fun k => if k = j then c k * evenDiagBond n k j else 0) =
      c j * evenDiagBond n j j := by
    rw [sumTo_single (n - 1) j _ (by omega) (fun k _ hne => by simp [hne])]
    simp
  have s3 : sumTo (n - 1) (fun k => if j + 2 < n ∧ k = j + 1 then c k * evenDiagBond n k j else 0) =
      if j + 2 < n then c (j + 1) * evenDiagBond n (j + 1) j else 0 := by
    by_cases hj2 : j + 2 < n
    · rw [sumTo_single (n - 1) (j + 1) _ (by omega) (fun k _ hne => by simp [hne])]
      simp [hj2]
    · rw [sumTo_zero (n - 1) _ (fun k _ => by simp [hj2])]
      simp [hj2]
  rw [s1, s2, s3]

/-- **Even Order-2 Full Closure (`Cone3D(n)`, ALL `n ≥ 2`, `g = 0`):**
the `n − 1` mirror-even diagonal diamonds `evenDiag 0, …, evenDiag (n − 2)` (all lying in
`ker R ∩ ker(R L₀)`) have linearly independent order-2 bond images for EVERY `n ≥ 2`.
Since the bond space has dimension `n − 1`, the order-2 image of the even part of `ker R`
has exact rank `n − 1` for every `n ≥ 2`. -/
theorem even_order2_full_rank (n : Nat) (hn : 2 ≤ n) (c : Nat → Rat)
    (hrel : ∀ j, j + 1 < n →
      sumTo (n - 1) (fun k => c k * bondCoord (coneD n (L0 true n (evenDiag k))) j) = 0) :
    ∀ k, k < n - 1 → c k = 0 := by
  have hcol : ∀ j, j + 1 < n →
      (if 0 < j then c (j - 1) * evenDiagBond n (j - 1) j else 0) +
      c j * evenDiagBond n j j +
      (if j + 2 < n then c (j + 1) * evenDiagBond n (j + 1) j else 0) = 0 := by
    intro j hj
    have hr := hrel j hj
    have hcongr : sumTo (n - 1) (fun k => c k * bondCoord (coneD n (L0 true n (evenDiag k))) j) =
        sumTo (n - 1) (fun k => c k * evenDiagBond n k j) :=
      sumTo_congr (n - 1) _ _ (fun k hk => by
        rw [bondCoord_coneD_L0_evenDiag n k j (by omega) hj])
    rw [hcongr, sumTo_tridiag_col n j hj c] at hr
    exact hr
  -- Helper: if c 0 > 0, then every c k > 0 (for k < n - 1), contradicting the last column j = n - 2!
  have hno_pos : ∀ d : Nat → Rat,
      (∀ j, j + 1 < n →
        (if 0 < j then d (j - 1) * evenDiagBond n (j - 1) j else 0) +
        d j * evenDiagBond n j j +
        (if j + 2 < n then d (j + 1) * evenDiagBond n (j + 1) j else 0) = 0) →
      ¬ (0 < d 0) := by
    intro d hd hpos0
    by_cases hn2 : n = 2
    · subst hn2
      have h0 := hd 0 (by decide)
      have hlt : evenDiagBond 2 0 0 < 0 := evenDiagBond_diag_neg 2 0 (by decide)
      simp only [show ¬ (0 < 0) by decide, show ¬ (0 + 2 < 2) by decide, ↓reduceIte] at h0
      have : d 0 * evenDiagBond 2 0 0 < 0 := by
        have := Rat.mul_pos hpos0 (show 0 < - evenDiagBond 2 0 0 by grind)
        grind
      grind
    · have hn3 : 3 ≤ n := by omega
      have h0 := hd 0 (by omega)
      simp only [show ¬ (0 < 0) by decide, show 0 + 2 < n by omega, ↓reduceIte] at h0
      have hb00 : evenDiagBond n 0 0 = -(7 / 9 : Rat) := by
        unfold evenDiagBond
        have : ¬ (0 + 2 = n) := by omega
        simp [this]
      have hb10 : evenDiagBond n 1 0 = (7 / 45 : Rat) := by
        unfold evenDiagBond; simp
      rw [hb00, hb10] at h0
      have hd1_eq : d 1 = 5 * d 0 := by grind
      have hpos1 : 0 < d 1 := by grind
      by_cases hn3eq : n = 3
      · subst hn3eq
        have h1 := hd 1 (by decide)
        simp only [show 0 < 1 by decide, show ¬ (1 + 2 < 3) by decide, ↓reduceIte] at h1
        have hb01 : evenDiagBond 3 0 1 = (1 / 9 : Rat) := by
          unfold evenDiagBond; simp; grind
        have hb11 : evenDiagBond 3 1 1 = -(41 / 225 : Rat) := by
          unfold evenDiagBond; simp
        rw [hb01, hb11, hd1_eq] at h1
        grind
      · have hn4 : 4 ≤ n := by omega
        -- At j = 1: (1/9) d 0 - (32/225) (5 d 0) + (9/175) d 2 = 0 => d 2 = (35/3) d 0 > 0.
        have h1 := hd 1 (by omega)
        simp only [show 0 < 1 by decide, show 1 + 2 < n by omega, ↓reduceIte] at h1
        have hb01 : evenDiagBond n 0 1 = (1 / 9 : Rat) := by
          unfold evenDiagBond
          have : ¬ (0 + 2 = n) := by omega
          simp [this]; grind
        have hb11 : evenDiagBond n 1 1 = -(32 / 225 : Rat) := by
          unfold evenDiagBond
          have : ¬ (1 + 2 = n) := by omega
          simp [this]
        have hb21 : evenDiagBond n 2 1 = (9 / 175 : Rat) := by
          unfold evenDiagBond; simp
        rw [hb01, hb11, hb21, hd1_eq] at h1
        have hpos2 : 0 < d 2 := by grind
        -- Strong induction: for every k < n - 1, 0 < d k!
        have hall_pos : ∀ k, k < n - 1 → 0 < d k := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro hk
            match k with
            | 0 => exact hpos0
            | 1 => exact hpos1
            | 2 => exact hpos2
            | j + 3 =>
              -- Use column j + 2 (so j + 2 ≥ 2, j + 4 < n):
              have hjcol := hd (j + 2) (by omega)
              simp only [show 0 < j + 2 by omega, show (j + 2) + 2 < n by omega, ↓reduceIte] at hjcol
              have hprev1 : 0 < d (j + 1) := ih (j + 1) (by omega) (by omega)
              have hprev2 : 0 < d (j + 2) := ih (j + 2) (by omega) (by omega)
              have hsup : evenDiagBond n (j + 1) (j + 2) < 0 :=
                evenDiagBond_super_neg n (j + 1) (by omega) (by omega)
              have hdiag : evenDiagBond n (j + 2) (j + 2) < 0 :=
                evenDiagBond_diag_neg n (j + 2) (by omega)
              have hsub : 0 < evenDiagBond n (j + 3) (j + 2) :=
                evenDiagBond_sub_pos n (j + 3) (by omega)
              have hp1 : 0 < d (j + 1) * (- evenDiagBond n (j + 1) (j + 2)) :=
                Rat.mul_pos hprev1 (by grind)
              have hp2 : 0 < d (j + 2) * (- evenDiagBond n (j + 2) (j + 2)) :=
                Rat.mul_pos hprev2 (by grind)
              have hprod : 0 < d (j + 3) * evenDiagBond n (j + 3) (j + 2) := by
                have heq_sub : (j + 2) - 1 = j + 1 := by omega
                rw [heq_sub] at hjcol
                grind
              by_cases hgt : 0 < d (j + 3)
              · exact hgt
              · exfalso
                have hle : d (j + 3) ≤ 0 := by grind
                have hnonneg : 0 ≤ (- d (j + 3)) * evenDiagBond n (j + 3) (j + 2) := by
                  by_cases hz : d (j + 3) = 0
                  · rw [hz]; grind
                  · exact Rat.le_of_lt (Rat.mul_pos (by grind) hsub)
                grind
        -- Now last column j = n - 2 (≥ 2): both coefficients are strictly negative, contradiction!
        have hlast := hd (n - 2) (by omega)
        simp only [show 0 < n - 2 by omega, show ¬ ((n - 2) + 2 < n) by omega, ↓reduceIte] at hlast
        have hpos_m1 : 0 < d (n - 3) := hall_pos (n - 3) (by omega)
        have hpos_m0 : 0 < d (n - 2) := hall_pos (n - 2) (by omega)
        have heq_sub : (n - 2) - 1 = n - 3 := by omega
        rw [heq_sub] at hlast
        have hsup : evenDiagBond n (n - 3) (n - 2) < 0 := by
          have := evenDiagBond_super_neg n (n - 3) (by omega) (by omega)
          have h1 : (n - 3) + 1 = n - 2 := by omega
          rwa [h1] at this
        have hdiag : evenDiagBond n (n - 2) (n - 2) < 0 :=
          evenDiagBond_diag_neg n (n - 2) (by omega)
        have hp1 : 0 < d (n - 3) * (- evenDiagBond n (n - 3) (n - 2)) :=
          Rat.mul_pos hpos_m1 (by grind)
        have hp2 : 0 < d (n - 2) * (- evenDiagBond n (n - 2) (n - 2)) :=
          Rat.mul_pos hpos_m0 (by grind)
        grind
  -- Therefore c 0 = 0 (applying hno_pos to c and to -c)!
  have hc0 : c 0 = 0 := by
    by_cases h1 : 0 < c 0
    · exact absurd h1 (hno_pos c hcol)
    · by_cases h2 : c 0 < 0
      · have hneg : ∀ j, j + 1 < n →
            (if 0 < j then (-c (j - 1)) * evenDiagBond n (j - 1) j else 0) +
            (-c j) * evenDiagBond n j j +
            (if j + 2 < n then (-c (j + 1)) * evenDiagBond n (j + 1) j else 0) = 0 := by
          intro j hj
          have := hcol j hj
          by_cases a : 0 < j <;> by_cases b : j + 2 < n <;> simp only [a, b, ↓reduceIte] at this ⊢ <;> grind
        exact absurd (show 0 < -c 0 by grind) (hno_pos (fun k => -c k) hneg)
      · grind
  -- Forward induction from c 0 = 0 forces c k = 0 for all k < n - 1!
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    | zero => exact hc0
    | succ j =>
      have hjcol := hcol j (by omega)
      simp only [show j + 2 < n by omega, ↓reduceIte] at hjcol
      have hcj : c j = 0 := ih j (by omega) (by omega)
      have hprev : (if 0 < j then c (j - 1) * evenDiagBond n (j - 1) j else 0) = 0 := by
        by_cases hj0 : 0 < j
        · simp only [hj0, ↓reduceIte]
          rw [ih (j - 1) (by omega) (by omega)]; grind
        · simp [hj0]
      rw [hprev, hcj] at hjcol
      have hsub : 0 < evenDiagBond n (j + 1) j := evenDiagBond_sub_pos n (j + 1) (by omega)
      have hne : evenDiagBond n (j + 1) j ≠ 0 := by grind
      grind

/-- **Cone3D second-rung closure (`W_1 → bonds`, all `n ≥ 2`, `g = 0`):**
the `n − 1` mirror-even diagonal diamonds `evenDiag 0, …, evenDiag (n − 2)` all lie in
`W_1 = ker R ∩ ker(R L₀)` and have linearly independent order-2 bond images
`j ↦ bondCoord (coneD n (L₀ (evenDiag k))) j`. That membership and that independence are what
the statement below says. The rank counts `rank(D L₀ |_{W_1}) = n − 1` and
`rank [R; R L₀; R L₀²] = 3n − 2` follow from it by hand, using `R L₀ = K R + D` and the first
rung; they are not stated in Lean. The second count is checked exactly at `n = 2..8` by
`engine/arena/check_certs.py`. (This is Quintus's first defect-rank step, `k = 1`.) -/
theorem cone_second_rung_W1_full_rank (n : Nat) (hn : 2 ≤ n) :
    (∀ k, k + 1 < n →
      partnerVec (evenDiag k) = evenDiag k ∧
      (∀ a, a < n → finePooled n (evenDiag k) a = 0) ∧
      (∀ a, a < n → finePooled n (L0 true n (evenDiag k)) a = 0)) ∧
    (∀ c : Nat → Rat,
      (∀ j, j + 1 < n →
        sumTo (n - 1) (fun k => c k * bondCoord (coneD n (L0 true n (evenDiag k))) j) = 0) →
      ∀ k, k + 1 < n → c k = 0) :=
  ⟨fun k hk => ⟨(evenDiag_even_kerR n k hk).1,
                (evenDiag_even_kerR n k hk).2.2,
                evenDiag_dark_order1 n k hk⟩,
   fun c hc k hk => even_order2_full_rank n hn c hc k (by omega)⟩

/-- **Algebraic residual of `evenclosure/CLOSURE.md` (`n = m + 5`, `m : Nat`):**
with `A = −1/(2(2n−5)(2n−3))`, `B = (6n−23)/(2(2n−7)(2n−5)²)`, `D = −(6n−1)/(2(2n−3)²(2n−1))`,
`T = (6n−17)/(2(2n−3)²(2n−5))`, and `λ = (6n−17)/(2n−3)`, we have `T + λ A = 0` and
`D + λ B = (48m⁴ + 544m³ + 2152m² + 3416m + 1779) / ((2m+3)(2m+5)²(2m+7)²(2m+9)) > 0`. -/
theorem evenclosure_quartic_residual (m : Nat) :
    let n : Rat := ((m + 5 : Nat) : Rat)
    let A : Rat := - (1 / (2 * (2 * n - 5) * (2 * n - 3)))
    let B : Rat := (6 * n - 23) / (2 * (2 * n - 7) * (2 * n - 5) ^ 2)
    let D : Rat := - ((6 * n - 1) / (2 * (2 * n - 3) ^ 2 * (2 * n - 1)))
    let T : Rat := (6 * n - 17) / (2 * (2 * n - 3) ^ 2 * (2 * n - 5))
    let lam : Rat := (6 * n - 17) / (2 * n - 3)
    T + lam * A = 0 ∧
    D + lam * B =
      (48 * (m : Rat) ^ 4 + 544 * (m : Rat) ^ 3 + 2152 * (m : Rat) ^ 2 +
        3416 * (m : Rat) + 1779) /
      ((2 * (m : Rat) + 3) * (2 * (m : Rat) + 5) ^ 2 *
        (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 9)) ∧
    0 < D + lam * B := by
  dsimp only
  have hm : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast (Nat.zero_le m)
  have hcast : ((m + 5 : Nat) : Rat) = (m : Rat) + 5 := by push_cast; grind
  rw [hcast]
  have d3 : (0 : Rat) < 2 * (m : Rat) + 3 := by grind
  have d5 : (0 : Rat) < 2 * (m : Rat) + 5 := by grind
  have d7 : (0 : Rat) < 2 * (m : Rat) + 7 := by grind
  have d9 : (0 : Rat) < 2 * (m : Rat) + 9 := by grind
  have d3ne : 2 * (m : Rat) + 3 ≠ 0 := by grind
  have d5ne : 2 * (m : Rat) + 5 ≠ 0 := by grind
  have d7ne : 2 * (m : Rat) + 7 ≠ 0 := by grind
  have d9ne : 2 * (m : Rat) + 9 ≠ 0 := by grind
  have d5sq : (2 * (m : Rat) + 5) ^ 2 ≠ 0 := by
    rw [show (2 * (m : Rat) + 5) ^ 2 = (2 * (m : Rat) + 5) * (2 * (m : Rat) + 5) by grind]
    exact rat_mul_ne_zero d5ne d5ne
  have d7sq : (2 * (m : Rat) + 7) ^ 2 ≠ 0 := by
    rw [show (2 * (m : Rat) + 7) ^ 2 = (2 * (m : Rat) + 7) * (2 * (m : Rat) + 7) by grind]
    exact rat_mul_ne_zero d7ne d7ne
  have h1 : 2 * ((m : Rat) + 5) - 7 = 2 * (m : Rat) + 3 := by grind
  have h2 : 2 * ((m : Rat) + 5) - 5 = 2 * (m : Rat) + 5 := by grind
  have h3 : 2 * ((m : Rat) + 5) - 3 = 2 * (m : Rat) + 7 := by grind
  have h4 : 2 * ((m : Rat) + 5) - 1 = 2 * (m : Rat) + 9 := by grind
  rw [h1, h2, h3, h4]
  have hT : (6 * ((m : Rat) + 5) - 17) / (2 * (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 5)) +
      (6 * ((m : Rat) + 5) - 17) / (2 * (m : Rat) + 7) *
        - (1 / (2 * (2 * (m : Rat) + 5) * (2 * (m : Rat) + 7))) = 0 := by
    have p1 : 2 * (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 5) ≠ 0 :=
      rat_mul_ne_zero (rat_mul_ne_zero (by decide) d7sq) d5ne
    have p2 : 2 * (2 * (m : Rat) + 5) * (2 * (m : Rat) + 7) ≠ 0 :=
      rat_mul_ne_zero (rat_mul_ne_zero (by decide) d5ne) d7ne
    rw [rat_neg_div 1 _ p2, rat_div_mul_div _ _ _ _ d7ne p2]
    have heq_den : (2 * (m : Rat) + 7) * (2 * (2 * (m : Rat) + 5) * (2 * (m : Rat) + 7)) =
        2 * (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 5) := by grind
    rw [heq_den, show (6 * ((m : Rat) + 5) - 17) * (-1) = -(6 * ((m : Rat) + 5) - 17) by grind,
        ← rat_neg_div _ _ p1]
    grind
  have hres :
      - ((6 * ((m : Rat) + 5) - 1) / (2 * (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 9))) +
      (6 * ((m : Rat) + 5) - 17) / (2 * (m : Rat) + 7) *
        ((6 * ((m : Rat) + 5) - 23) / (2 * (2 * (m : Rat) + 3) * (2 * (m : Rat) + 5) ^ 2)) =
      (48 * (m : Rat) ^ 4 + 544 * (m : Rat) ^ 3 + 2152 * (m : Rat) ^ 2 +
        3416 * (m : Rat) + 1779) /
      ((2 * (m : Rat) + 3) * (2 * (m : Rat) + 5) ^ 2 *
        (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 9)) := by
    have pA : 2 * (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 9) ≠ 0 :=
      rat_mul_ne_zero (rat_mul_ne_zero (by decide) d7sq) d9ne
    have pB0 : 2 * (2 * (m : Rat) + 3) * (2 * (m : Rat) + 5) ^ 2 ≠ 0 :=
      rat_mul_ne_zero (rat_mul_ne_zero (by decide) d3ne) d5sq
    have pB : (2 * (m : Rat) + 7) * (2 * (2 * (m : Rat) + 3) * (2 * (m : Rat) + 5) ^ 2) ≠ 0 :=
      rat_mul_ne_zero d7ne pB0
    have pC : (2 * (m : Rat) + 3) * (2 * (m : Rat) + 5) ^ 2 * (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 9) ≠ 0 :=
      rat_mul_ne_zero (rat_mul_ne_zero (rat_mul_ne_zero d3ne d5sq) d7sq) d9ne
    rw [rat_neg_div _ _ pA, rat_div_mul_div _ _ _ _ d7ne pB0, rat_add_div_eq _ _ _ _ pA pB]
    apply rat_div_eq_of_mul_eq _ _ _ _ (rat_mul_ne_zero pA pB) pC
    grind
  refine ⟨hT, hres, ?_⟩
  rw [hres]
  have hnum_pos : (0 : Rat) <
      48 * (m : Rat) ^ 4 + 544 * (m : Rat) ^ 3 + 2152 * (m : Rat) ^ 2 +
        3416 * (m : Rat) + 1779 := by
    have hnat : 0 < 48 * m ^ 4 + 544 * m ^ 3 + 2152 * m ^ 2 + 3416 * m + 1779 := by omega
    have hq : (0 : Rat) < ((48 * m ^ 4 + 544 * m ^ 3 + 2152 * m ^ 2 + 3416 * m + 1779 : Nat) : Rat) := by
      exact_mod_cast hnat
    push_cast at hq
    exact hq
  have hden_pos : (0 : Rat) <
      (2 * (m : Rat) + 3) * (2 * (m : Rat) + 5) ^ 2 *
        (2 * (m : Rat) + 7) ^ 2 * (2 * (m : Rat) + 9) := by
    have hnat : 0 < (2 * m + 3) * (2 * m + 5) ^ 2 * (2 * m + 7) ^ 2 * (2 * m + 9) := by
      have p1 : 0 < 2 * m + 3 := by omega
      have p2 : 0 < (2 * m + 5) ^ 2 := Nat.pow_pos (by omega)
      have p3 : 0 < (2 * m + 7) ^ 2 := Nat.pow_pos (by omega)
      have p4 : 0 < 2 * m + 9 := by omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p1 p2) p3) p4
    have hq : (0 : Rat) < (((2 * m + 3) * (2 * m + 5) ^ 2 * (2 * m + 7) ^ 2 * (2 * m + 9) : Nat) : Rat) := by
      exact_mod_cast hnat
    push_cast at hq
    exact hq
  exact rat_div_pos hnum_pos hden_pos

end Obelisk.Readings.Observability
