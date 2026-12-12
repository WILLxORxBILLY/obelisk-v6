import ObeliskV6.Analysis.LadderQuillen

/-!
# Analysis — `SqOneImage`, and the `2ⁿ − 2` ladder with no hypothesis

Mathlib layer. Continues `Analysis.LadderQuillen`, after which only existence in degree `2ⁿ − 2`
(`ladder_exists_of_sqOne`) still took a cited input, `SqOneImage theta`: every homogeneous
`Sq¹`-cycle of degree `≥ 2` is the reading of the Bockstein of a `ℚ/ℤ` class. Here it is proved,
so the whole ladder of `Analysis.LadderBound` holds with no hypothesis: on `(ℤ/2)ⁿ`, `n ≥ 2`, a
class over `ℚ/ℤ` that is nonzero and zero on every proper subgroup first occurs in degree
`2ⁿ − 2` (`ladder_bound_proved`), exists there (`ladder_exists_proved`), is unique there
(`ladder_unique_proved`), and its Bockstein reads as `L`, the product of the `2ⁿ − 1` nonzero
linear forms (`ladder_reading_proved`).

**The argument.**
* `bockH`: the Bockstein of `0 → 𝔽₂ → ℤ/4 → 𝔽₂ → 0` on mod-2 homogeneous cochains,
  `δ(lift F)/2 mod 2`. It is additive up to an exact cochain (`bockH_add`), sends exact to exact
  (`bockH_exact`, through `δδ = 0` from `dZ_dZ`), and satisfies the Cartan formula
  `β(a ∪ F) = a ∪ a ∪ F + a ∪ βF` for a degree-one class `a` (`bockH_cup1`, from the signed
  Leibniz rule `hd_cupZ` and `â(v) + â(w) − â(v + w) = 2 â(v) â(w)` for bits).
* So `β (phi P) ≃ phi (Sq¹ P)` (`bockH_phi`), by induction on `P`: `Sq¹ (xₙ p) = xₙ² p + xₙ Sq¹ p`.
* For a `Sq¹`-cycle `P`, the cocycle `c` of `P` has `β₂ c` exact; the integral lift of `c`
  corrects to `z` with `δz = 4u`; `2u = δv` by `exists_two_mul` (`LadderExponentTwo`); `z − 2v` is
  an integral cocycle reducing to `c`, and `δβ` over `ℚ` (`rational_exact`), so `bock β = c`.

**Proved** (no hypothesis): `sqOneImage : SqOneImage theta`, `ladder_exists_proved`.

**Cited:** nothing.
-/

open Finset MvPolynomial

namespace ObeliskV6.Analysis.LadderSqOne

open ObeliskV6.Analysis.LadderBound ObeliskV6.Analysis.LadderBoundDischarge
  ObeliskV6.Analysis.LadderExponentTwo ObeliskV6.Analysis.LadderQuillen

/-! ## The Bockstein on mod-2 homogeneous cochains -/

/-- Integral homogeneous cochains. -/
abbrev KZ (m : ℕ) := (ℕ → V m) → ℤ

section Bock

variable {m : ℕ}

/-- The lift of a mod-2 cochain with values `0, 1`. -/
def lift (F : K m) : KZ m := fun g => ((F g).val : ℤ)

/-- The Bockstein of `0 → 𝔽₂ → ℤ/4 → 𝔽₂ → 0`, on cochains: `δ(lift F) / 2 mod 2`. -/
def bockH (k : ℕ) (F : K m) : K m := fun g => ((hd k (lift F) g / 2 : ℤ) : ZMod 2)

theorem cast_lift (F : K m) (g : ℕ → V m) : ((lift F g : ℤ) : ZMod 2) = F g := by
  simp [lift]

theorem hd_cast (k : ℕ) (F : KZ m) (g : ℕ → V m) :
    ((hd k F g : ℤ) : ZMod 2) = hd k (fun g => ((F g : ℤ) : ZMod 2)) g := by
  simp [hd]

theorem two_dvd_hd_lift {k : ℕ} {F : K m} (hF : Cocycle k F) (g : ℕ → V m) :
    (2 : ℤ) ∣ hd k (lift F) g := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
  rw [hd_cast]
  have : (fun g => ((lift F g : ℤ) : ZMod 2)) = F := funext (cast_lift F)
  rw [this]; exact hF g

theorem val_mul_zmod (x y : ZMod 2) : (((x * y).val : ℕ) : ℤ) = (x.val : ℤ) * y.val := by
  revert x y; decide

theorem val_add_zmod (x y : ZMod 2) :
    (((x + y).val : ℕ) : ℤ) = (x.val : ℤ) + y.val - 2 * ((x.val : ℤ) * y.val) := by
  revert x y; decide

/-- Cup on the left with an integral function of one group element. -/
def cupZ (f : V m → ℤ) (F : KZ m) : KZ m := fun g => f (g 1 - g 0) * F (shift 1 g)

theorem cupZ_face_succ_succ (f : V m → ℤ) (F : KZ m) (i : ℕ) (g : ℕ → V m) :
    cupZ f F (face (i + 1 + 1) g) = f (g 1 - g 0) * F (face (i + 1) (shift 1 g)) := by
  simp only [cupZ, shift_face_succ]
  congr 2

theorem cupZ_face_one (f : V m → ℤ) (F : KZ m) (g : ℕ → V m) :
    cupZ f F (face 1 g) = f (g 2 - g 0) * F (shift 2 g) := by
  simp only [cupZ]
  congr 2

theorem cupZ_face_zero (f : V m → ℤ) (F : KZ m) (g : ℕ → V m) :
    cupZ f F (face 0 g) = f (g 2 - g 1) * F (shift 2 g) := by
  simp only [cupZ, face_zero_eq]
  congr 2

/-- **Leibniz over `ℤ`, with signs.** -/
theorem hd_cupZ (f : V m → ℤ) (F : KZ m) (k : ℕ) (g : ℕ → V m) :
    hd (k + 1) (cupZ f F) g = (f (g 1 - g 0) + f (g 2 - g 1) - f (g 2 - g 0)) * F (shift 2 g) -
      f (g 1 - g 0) * hd k F (shift 1 g) := by
  have hL : hd (k + 1) (cupZ f F) g =
      f (g 1 - g 0) * ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i * F (face (i + 1) (shift 1 g)) -
      f (g 2 - g 0) * F (shift 2 g) + f (g 2 - g 1) * F (shift 2 g) := by
    rw [hd, show k + 1 + 2 = k + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ']
    simp only [cupZ_face_succ_succ, zero_add, cupZ_face_one, cupZ_face_zero, mul_sum]
    have : ∀ i ∈ range (k + 1), (-1 : ℤ) ^ (i + 1 + 1) * (f (g 1 - g 0) *
        F (face (i + 1) (shift 1 g))) = f (g 1 - g 0) * ((-1) ^ i * F (face (i + 1) (shift 1 g))) :=
      fun i _ => by ring
    rw [sum_congr rfl this]
    ring
  have hR : hd k F (shift 1 g) =
      -∑ i ∈ range (k + 1), (-1 : ℤ) ^ i * F (face (i + 1) (shift 1 g)) + F (shift 2 g) := by
    rw [hd, sum_range_succ', face_zero_eq, ← sum_neg_distrib]
    have : shift 1 (shift 1 g) = shift 2 g := by funext j; simp [shift]
    rw [this]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  rw [hL, hR]
  ring

theorem lift_cup1 (a : V m → ZMod 2) (F : K m) :
    lift (cup1 a F) = cupZ (fun v => ((a v).val : ℤ)) (lift F) := by
  funext g; simp only [lift, cup1, cupZ, val_mul_zmod]

theorem bit_hom (a : V m →+ ZMod 2) (v w : V m) :
    (((a v).val : ℕ) : ℤ) + (a w).val - (a (v + w)).val = 2 * ((a v).val * (a w).val) := by
  rw [map_add, val_add_zmod]; ring

/-- **Cartan for the Bockstein**: `β(a ∪ F) = a ∪ a ∪ F + a ∪ βF` for a homomorphism `a` and a
cocycle `F`. -/
theorem bockH_cup1 (a : V m →+ ZMod 2) {k : ℕ} {F : K m} (hF : Cocycle k F) (g : ℕ → V m) :
    bockH (k + 1) (cup1 a F) g = cup1 a (cup1 a F) g + cup1 a (bockH k F) g := by
  obtain ⟨Y, hY⟩ := two_dvd_hd_lift hF (shift 1 g)
  have e : g 2 - g 0 = (g 1 - g 0) + (g 2 - g 1) := by abel
  have hs : shift 1 (shift 1 g) = shift 2 g := by funext j; simp [shift]
  have h1 : shift 1 g 1 - shift 1 g 0 = g 2 - g 1 := by simp [shift]
  simp only [bockH, lift_cup1, hd_cupZ, e, bit_hom]
  rw [hY]
  have : (2 * ((((a (g 1 - g 0)).val : ℕ) : ℤ) * ((a (g 2 - g 1)).val : ℤ)) * lift F (shift 2 g) -
      (((a (g 1 - g 0)).val : ℕ) : ℤ) * (2 * Y)) / 2 =
      (((a (g 1 - g 0)).val : ℕ) : ℤ) * ((a (g 2 - g 1)).val : ℤ) * lift F (shift 2 g) -
      (((a (g 1 - g 0)).val : ℕ) : ℤ) * Y := by
    rw [show 2 * ((((a (g 1 - g 0)).val : ℕ) : ℤ) * ((a (g 2 - g 1)).val : ℤ)) * lift F (shift 2 g) -
      (((a (g 1 - g 0)).val : ℕ) : ℤ) * (2 * Y) = 2 * ((((a (g 1 - g 0)).val : ℕ) : ℤ) *
        ((a (g 2 - g 1)).val : ℤ) * lift F (shift 2 g) - (((a (g 1 - g 0)).val : ℕ) : ℤ) * Y)
      by ring]
    exact Int.mul_ediv_cancel_left _ two_ne_zero
  rw [this]
  have hb : bockH k F (shift 1 g) = (Y : ZMod 2) := by
    simp only [bockH, hY]; rw [Int.mul_ediv_cancel_left _ two_ne_zero]
  simp only [cup1, hs, h1]
  rw [hb]
  push_cast
  rw [cast_lift]
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  linear_combination (-(a (g 1 - g 0) * (Y : ZMod 2))) * two_zmod

theorem hd_lin (k : ℕ) (A B C : KZ m) (g : ℕ → V m) :
    hd k (fun g => A g + B g - 2 * C g) g = hd k A g + hd k B g - 2 * hd k C g := by
  simp only [hd, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem local_mul {k : ℕ} {F F' : K m} (h : Local k F) (h' : Local k F') :
    Local k (fun g => F g * F' g) := fun g g' hg => by
  show F g * F' g = F g' * F' g'
  rw [h g g' hg, h' g g' hg]

theorem invariant_mul {F F' : K m} (h : Invariant F) (h' : Invariant F') :
    Invariant (fun g => F g * F' g) := fun t g => by simp only [h t g, h' t g]

/-- **The Bockstein is additive up to an exact cochain.** -/
theorem bockH_add {k : ℕ} {F F' : K m} (hl : Local k F) (hi : Invariant F) (hc : Cocycle k F)
    (hl' : Local k F') (hi' : Invariant F') (hc' : Cocycle k F') :
    Exact (k + 1) (bockH k (F + F') + bockH k F + bockH k F') := by
  refine ⟨fun g => F g * F' g, local_mul hl hl', invariant_mul hi hi', fun g => ?_⟩
  obtain ⟨Y, hY⟩ := two_dvd_hd_lift hc g
  obtain ⟨Y', hY'⟩ := two_dvd_hd_lift hc' g
  have hl2 : lift (F + F') = fun g => lift F g + lift F' g - 2 * (lift F g * lift F' g) := by
    funext g; simp only [lift, Pi.add_apply, val_add_zmod]
  have hm : (fun g => ((lift F g * lift F' g : ℤ) : ZMod 2)) = fun g => F g * F' g := by
    funext g; push_cast; rw [cast_lift, cast_lift]
  simp only [Pi.add_apply, bockH]
  rw [hl2, hd_lin, hY, hY']
  rw [show 2 * Y + 2 * Y' - 2 * hd k (fun g => lift F g * lift F' g) g =
    2 * (Y + Y' - hd k (fun g => lift F g * lift F' g) g) by ring,
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  push_cast
  rw [hd_cast, hm]
  linear_combination ((Y : ZMod 2) + Y' - hd k (fun g => F g * F' g) g) * two_zmod

theorem local_hd {k : ℕ} {A : Type*} [CommRing A] {E : (ℕ → V m) → A} (h : Local k E) :
    Local (k + 1) (hd k E) := by
  intro g g' hg
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  congr 1
  refine h _ _ fun j hj => ?_
  simp only [face]
  split_ifs
  · exact hg j (by omega)
  · exact hg (j + 1) (by omega)

theorem invariant_hd {k : ℕ} {A : Type*} [CommRing A] {E : (ℕ → V m) → A} (h : Invariant E) :
    Invariant (hd k E) := by
  intro t g
  refine sum_congr rfl fun i _ => ?_
  rw [face_add, h]

/-- `δδ = 0` on local invariant integral cochains (through the bar complex, `dZ_dZ`). -/
theorem hd_hd {k : ℕ} {E : KZ m} (hl : Local k E) (hi : Invariant E) (g : ℕ → V m) :
    hd (k + 1) (hd k E) g = 0 := by
  have e1 : E = homog (inhom k E) := (funext (homog_inhom hl hi)).symm
  have e2 : hd k (homog (inhom k E)) = homog (dG (inhom k E)) :=
    (funext (homog_dG (inhom k E))).symm
  rw [e1, e2, ← homog_dG, ← dZ_eq_dG, ← dZ_eq_dG]
  exact dZ_dZ _ _

/-- **The Bockstein of an exact cochain is exact.** -/
theorem bockH_exact {k : ℕ} {F : K m} (h : Exact (k + 1) F) : Exact (k + 2) (bockH (k + 1) F) := by
  obtain ⟨E, hl, hi, hE⟩ := h
  set A := hd k (lift E) with hA
  have hAl : Local (k + 1) A := local_hd (fun g g' hg => by simp only [lift, hl g g' hg])
  have hAi : Invariant A := invariant_hd (fun t g => by simp only [lift, hi t g])
  have hFl : Local (k + 1) F := fun g g' hg => by rw [hE, hE]; exact local_hd hl g g' hg
  have hFi : Invariant F := fun t g => by rw [hE, hE]; exact invariant_hd hi t g
  have hdiv : ∀ g, (2 : ℤ) ∣ A g - lift F g := fun g => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast
    rw [hA, hd_cast, cast_lift, hE]
    have : (fun g => ((lift E g : ℤ) : ZMod 2)) = E := funext (cast_lift E)
    rw [this, sub_self]
  set Z : KZ m := fun g => (A g - lift F g) / 2 with hZ
  have hLF : lift F = fun g => A g + 0 - 2 * Z g := by
    funext g; simp only [hZ, add_zero]; rw [Int.mul_ediv_cancel' (hdiv g)]; ring
  have hZl : Local (k + 1) Z := fun g g' hg => by
    simp only [hZ, hAl g g' hg, lift, hFl g g' hg]
  have hZi : Invariant Z := fun t g => by simp only [hZ, hAi t g, lift, hFi t g]
  refine ⟨fun g => ((Z g : ℤ) : ZMod 2), fun g g' hg => by simp only [hZl g g' hg],
    fun t g => by simp only [hZi t g], fun g => ?_⟩
  have h0 : hd (k + 1) A g = 0 := hd_hd (fun g g' hg => by simp only [lift, hl g g' hg])
    (fun t g => by simp only [lift, hi t g]) g
  simp only [bockH]
  rw [hLF, hd_lin, h0]
  have : hd (k + 1) (fun _ => (0 : ℤ)) g = 0 := by simp [hd]
  rw [this, show (0 : ℤ) + 0 - 2 * hd (k + 1) Z g = 2 * (-hd (k + 1) Z g) by ring,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  push_cast
  rw [hd_cast]
  linear_combination (-hd (k + 1) (fun g => ((Z g : ℤ) : ZMod 2)) g) * two_zmod

theorem bockH_zero (k : ℕ) : bockH k (0 : K m) = 0 := by
  funext g; simp [bockH, lift, hd]

theorem bockH_congr {k : ℕ} {F F' : K m} (h : ∀ g, F g = F' g) : bockH k F = bockH k F' := by
  rw [funext h]

/-- **The Bockstein respects cohomology**: if `F + G` is exact, so is `βF + βG`. -/
theorem bockH_resp {k : ℕ} {F G : K m} (hl : Local (k + 1) F) (hi : Invariant F)
    (hc : Cocycle (k + 1) F) (hl' : Local (k + 1) G) (hi' : Invariant G) (hc' : Cocycle (k + 1) G)
    (h : Exact (k + 1) (F + G)) : Exact (k + 2) (bockH (k + 1) F + bockH (k + 1) G) :=
  exact_congr (exact_add (bockH_add hl hi hc hl' hi' hc') (bockH_exact h)) fun g => by
    simp only [Pi.add_apply]; linear_combination bockH (k + 1) (F + G) g * two_zmod

end Bock

/-! ## The Bockstein of a polynomial cocycle is `Sq¹` -/

theorem constantCoeff_Sq1 {m : ℕ} (p : R m) : constantCoeff (Sq1 m p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : Sq1 m (C c) = 0 := (Sq1 m).map_algebraMap c
    rw [this, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p n hp =>
    rw [Derivation.leibniz, Sq1_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    simp [constantCoeff_X]

theorem bockH_const {m : ℕ} (k : ℕ) {F : K m} (h : ∀ g, F g = if k = 0 then F (fun _ => 0) else 0)
    (g : ℕ → V m) : bockH k F g = 0 := by
  by_cases hk : k = 0
  · subst hk
    have hc : ∀ g, F g = F (fun _ => 0) := fun g => by rw [h g]; simp
    simp only [bockH, hd, lift, hc]
    simp [sum_range_succ]
  · have : F = 0 := funext fun g => by rw [h g]; simp [hk]
    rw [this, bockH_zero]; rfl

/-- **`β (phi P) ≃ phi (Sq¹ P)`.** -/
theorem bockH_phi {m : ℕ} (P : R m) :
    ∀ k, Exact (k + 1) (bockH k (phi m k P) + phi m (k + 1) (Sq1 m P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro k
    have hS : Sq1 m (C c) = 0 := (Sq1 m).map_algebraMap c
    refine exact_of_eq fun g => ?_
    rw [Pi.add_apply, hS, phi_zero, Pi.zero_apply, add_zero]
    refine bockH_const k (fun g => ?_) g
    rw [phi_C, phi_C]
    split_ifs <;> rfl
  | add p q hp hq =>
    intro k
    have gp := phi_good m k p
    have gq := phi_good m k q
    have h1 := bockH_add gp.1 gp.2.1 gp.2.2 gq.1 gq.2.1 gq.2.2
    rw [← phi_add] at h1
    refine exact_congr (exact_add h1 (exact_add (hp k) (hq k))) fun g => ?_
    simp only [Pi.add_apply, map_add, phi_add]
    linear_combination (bockH k (phi m k p) g + bockH k (phi m k q) g) * two_zmod
  | mul_X p n hp =>
    intro k
    rw [mul_comm]
    have hS : Sq1 m (X n * p) = X n * Sq1 m p + X n * (X n * p) := by
      rw [Derivation.leibniz, Sq1_X, smul_eq_mul, smul_eq_mul]; ring
    rw [hS, phi_add]
    cases k with
    | zero =>
      have h1 := cup1_coord m n 0 (Sq1 m p)
      have h2 := cup1_coord m n 0 (X n * p)
      refine exact_congr (exact_add h1 h2) fun g => ?_
      have e1 : cup1 (ev n) (phi m 0 (Sq1 m p)) g = 0 := by
        simp [cup1, phi_deg_zero, constantCoeff_Sq1]
      have e2 : cup1 (ev n) (phi m 0 (X n * p)) g = 0 := by
        simp [cup1, phi_deg_zero_X_mul]
      have e3 : bockH 0 (phi m 0 (X n * p)) g = 0 :=
        bockH_const 0 (fun g => by rw [phi_deg_zero_X_mul, phi_deg_zero_X_mul]; simp) g
      simp only [Pi.add_apply, e1, e2, e3]
      ring
    | succ k =>
      have gp := phi_good m k p
      have gX := phi_good m (k + 1) (X n * p)
      -- `β(phi (xₙ p)) ≃ β(xₙ ∪ phi p)`
      have t1 := bockH_resp gX.1 gX.2.1 gX.2.2 (local_cup1 _ gp.1) (invariant_cup1 _ gp.2.1)
        (cocycle_cup1 _ gp.2.2) (exact_comm (cup1_coord m n k p))
      have hc := funext (bockH_cup1 (ev n) gp.2.2)
      -- `xₙ ∪ xₙ ∪ phi p ≃ phi (xₙ² p)`
      have t2a := exact_cup1 (ev n) (cup1_coord m n k p)
      rw [cup1_add] at t2a
      have t2 := exact_trans t2a (cup1_coord m n (k + 1) (X n * p))
      -- `xₙ ∪ β(phi p) ≃ phi (xₙ Sq¹ p)`
      have t3a := exact_cup1 (ev n) (hp k)
      rw [cup1_add] at t3a
      have t3 := exact_trans t3a (cup1_coord m n (k + 1) (Sq1 m p))
      refine exact_congr (exact_add t1 (exact_add t2 t3)) fun g => ?_
      rw [hc]
      simp only [Pi.add_apply]
      linear_combination (cup1 (ev n) (cup1 (ev n) (phi m k p)) g +
        cup1 (ev n) (bockH k (phi m k p)) g) * two_zmod


/-! ## `SqOneImage`, proved -/

section Image

variable {m k : ℕ}

theorem homog_inhom_phi (P : R m) : homog (inhom k (phi m k P)) = phi m k P :=
  funext (homog_inhom (phi_good m k P).1 (phi_good m k P).2.1)

theorem cocycleB_inhom (P : R m) : CocycleB (inhom k (phi m k P)) := by
  intro x
  have : dB (inhom k (phi m k P)) x = homog (dB (inhom k (phi m k P))) (psum x) := by
    simp [homog, diffs_psum]
  rw [this, ← dG_eq_dB, homog_dG, homog_inhom_phi]
  exact (phi_good m k P).2.2 _

theorem theta_inhom {P : R m} (hP : P.IsHomogeneous k) : theta m k (inhom k (phi m k P)) = P := by
  have hc := cocycleB_inhom (k := k) P
  refine eq_of_exact (theta_spec hc).1 hP (theta_spec hc).2 (exact_of_eq fun g => ?_)
  rw [Pi.add_apply, homog_inhom_phi]
  exact CharTwo.add_self_eq_zero _

end Image

/-- **`SqOneImage`, proved**: every homogeneous `Sq¹`-cycle of degree `d + 2` is the reading of
the Bockstein of a `ℚ/ℤ` cocycle of degree `d + 1`. The mod-2 cocycle `c` of the polynomial has
`β₂ c ≃ phi (Sq¹ P) = 0` (`bockH_phi`); so its integral lift has coboundary `2w` with `w` even up
to a coboundary, which corrects the lift to `z` with `δz = 4u`; `2u = δv` (`exists_two_mul`), so
`z − 2v` is an integral cocycle reducing to `c`, and `z − 2v = δβ` over `ℚ` (`rational_exact`):
`bock β = c`. -/
theorem sqOneImage : SqOneImage theta := by
  intro m d P hP hS
  set c : BCochain m (d + 2) := inhom (d + 2) (phi m (d + 2) P) with hcdef
  have hcc : CocycleB c := cocycleB_inhom P
  have hhc : homog c = phi m (d + 2) P := homog_inhom_phi P
  set ch : (Fin (d + 2) → V m) → ℤ := fun x => ((c x).val : ℤ) with hch
  have hcast : (fun x => ((ch x : ℤ) : ZMod 2)) = c := funext fun x => by simp [hch]
  have hev : ∀ x, (2 : ℤ) ∣ dZ ch x := fun x => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    rw [← dB_cast, hcast]
    exact hcc x
  set w : (Fin (d + 3) → V m) → ℤ := fun x => dZ ch x / 2 with hwdef
  have hw : ∀ x, dZ ch x = 2 * w x := fun x => (Int.mul_ediv_cancel' (hev x)).symm
  set w2 : BCochain m (d + 3) := fun x => ((w x : ℤ) : ZMod 2) with hw2
  have hhw : homog w2 = bockH (d + 2) (phi m (d + 2) P) := by
    funext g
    simp only [homog, hw2, hwdef, bockH]
    congr 3
    rw [← hhc]
    have : dZ ch (diffs (d + 2 + 1) g) = homog (dG ch) g := by rw [← dZ_eq_dG]; rfl
    rw [this, homog_dG]
    rfl
  have hex : Exact (d + 3) (homog w2) := by
    have := bockH_phi P (d + 2)
    rw [hS, phi_zero, add_zero] at this
    rw [hhw]; exact this
  obtain ⟨e, he⟩ := (exact_homog_iff w2).1 hex
  set eh : (Fin (d + 2) → V m) → ℤ := fun x => ((e x).val : ℤ) with hehdef
  have hecast : (fun x => ((eh x : ℤ) : ZMod 2)) = e := funext fun x => by simp [hehdef]
  have hdv : ∀ x, (2 : ℤ) ∣ w x - dZ eh x := fun x => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast
    rw [← dB_cast, hecast]
    have := he x
    simp only [hw2] at this
    rw [this, sub_self]
  set u : (Fin (d + 3) → V m) → ℤ := fun x => (w x - dZ eh x) / 2 with hudef
  have hu : ∀ x, w x - dZ eh x = 2 * u x := fun x => (Int.mul_ediv_cancel' (hdv x)).symm
  set z : (Fin (d + 2) → V m) → ℤ := fun x => ch x - 2 * eh x with hzdef
  have hz : ∀ x, dZ z x = 4 * u x := fun x => by
    rw [hzdef, dZ_eq_dR, dR_sub, dR_const_mul, ← dZ_eq_dR, ← dZ_eq_dR, hw x]
    linear_combination 2 * hu x
  have huc : CocycleZ u := fun g => by
    have h4 : (fun x => 4 * u x) = dZ z := funext fun x => (hz x).symm
    have := dZ_dZ z g
    rw [← h4, dZ_eq_dR, dR_const_mul, ← dZ_eq_dR] at this
    linarith
  obtain ⟨v, hv⟩ := exists_two_mul m (d + 2) u huc
  set z' : (Fin (d + 2) → V m) → ℤ := fun x => z x - 2 * v x with hz'def
  have hz'c : ∀ g, dZ z' g = 0 := fun g => by
    rw [hz'def, dZ_eq_dR, dR_sub, dR_const_mul, ← dZ_eq_dR, ← dZ_eq_dR, hz g, ← hv g]
    ring
  obtain ⟨β, hβ⟩ := rational_exact (h := fun x => (z' x : ℚ)) (fun g => by
    rw [dQ_cast, hz'c g, Int.cast_zero])
  have hbock : bock β = c := by
    funext x
    simp only [bock]
    rw [← hβ x, Int.floor_intCast, hz'def, hzdef]
    push_cast
    have : ((ch x : ℤ) : ZMod 2) = c x := congrFun hcast x
    rw [this]
    linear_combination (-((eh x : ZMod 2) + (v x : ZMod 2))) * two_zmod
  refine ⟨β, fun x => ⟨z' x, (hβ x).symm⟩, ?_⟩
  rw [hbock]
  exact theta_inhom hP

/-! ## The ladder, with no hypothesis -/

/-- **Existence for every `n ≥ 2`, with no hypothesis**: a `ℚ/ℤ` class of degree `2ⁿ − 2` on
`(ℤ/2)ⁿ`, nonzero, zero on every proper subgroup, whose Bockstein reads as `L`. With
`ladder_bound_proved` and `ladder_unique_proved`: the first degree is `2ⁿ − 2`, once. -/
theorem ladder_exists_proved {n d : ℕ} (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
    ∃ f : QCochain n (d + 1), CocycleQ f ∧ VanishesOnProper f ∧ ¬ CoboundaryQ f ∧
      theta n (d + 2) (bock f) = L n :=
  ladder_exists_of_sqOne sqOneImage hn hd

end ObeliskV6.Analysis.LadderSqOne

