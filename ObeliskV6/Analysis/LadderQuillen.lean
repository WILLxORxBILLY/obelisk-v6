import ObeliskV6.Analysis.LadderExponentTwo

/-!
# Analysis — the mod-2 cohomology of `(ℤ/2)ᵐ` is the polynomial ring, on bar cochains

Mathlib layer. Continues `Analysis.LadderExponentTwo`, after which the `2ⁿ − 2` ladder theorems
of `Analysis.LadderBound` stood on one cited input, `QuillenPolynomial`. Here it is proved: a
reading `theta` of mod-2 bar cocycles on `(ℤ/2)ᵐ` as homogeneous polynomials in
`𝔽₂[x₁, …, xₘ]`, additive, zero exactly on coboundaries, and natural in every homomorphism. So
`ladder_bound_proved`, `ladder_reading_proved`, `ladder_unique_proved` and `ladder_three_proved`
have no hypothesis; existence (`ladder_exists_of_sqOne`) still takes `SqOneImage theta`.

**The argument** (the product comparison for `(ℤ/2) × H`, by the sequence of the index-2
subgroup). Write `G = (ℤ/2)ᵐ⁺¹`, `H = {x | x₀ = 0}`, `p` the projection onto `H`. On mod-2
homogeneous cochains of sequences (`K`, from `LadderExponentTwo`):
* `0 → C*(G) → C*_H → C*(G) → 0`, the middle being `H`-invariant cochains and the second map the
  transfer `tr2`; its kernel is the `G`-invariant cochains (`invariant_of_tr2`), a lift of `F` is
  `chi F`, and the connecting map is the cup with `x₀` (`hd_chi`);
* restriction to `H` is onto in cohomology, through the prism homotopy along `p`
  (`prism_cocycle`), so the transfer is zero in cohomology and the sequence splits:
  `x₀ ∪` is injective (`exact_of_cup1`) and its image is the kernel of restriction
  (`exists_cup1`).
By induction on `m`, `H*(G) = 𝔽₂[x₀] ⊗ H*(H)`: the polynomial cocycles `phi m k P`
(`Σⱼ x₀ʲ ∪ p*(phi Qⱼ)` for `P = Σⱼ x₀ʲ Qⱼ`) are onto (`phi_onto`) and injective (`phi_inj`) in
cohomology. Products with degree-one classes are computed by the Leibniz rule (`hd_cup1`) and
the swap `a ∪ b + b ∪ a = δ(ab)` (`swap`), which give `xᵢ ∪ phi P ≃ phi (xᵢ P)` (`cup1_coord`)
and naturality (`phi_natural`). `theta` picks the polynomial; `exact_homog_iff` passes between
bar coboundaries and exact homogeneous cochains.

**Proved** (no hypothesis): `quillenPolynomial : QuillenPolynomial theta`, and the ladder
theorems above.

**Still cited:** `SqOneImage` (existence in degree `2ⁿ − 2` for `n ≥ 4`).
-/

open Finset MvPolynomial

namespace ObeliskV6.Analysis.LadderQuillen

open ObeliskV6.Analysis.LadderBound ObeliskV6.Analysis.LadderBoundDischarge
  ObeliskV6.Analysis.LadderExponentTwo

/-! ## Mod-2 homogeneous cochains -/

/-- Mod-2 homogeneous cochains on `(ℤ/2)ᵐ`, as functions of sequences. -/
abbrev K (m : ℕ) := (ℕ → V m) → ZMod 2

theorem two_zmod : (2 : ZMod 2) = 0 := rfl

theorem neg_one_zmod : (-1 : ZMod 2) = 1 := rfl

section Cochains

variable {m : ℕ}

theorem hd_two (k : ℕ) (F : K m) (g : ℕ → V m) :
    hd k F g = ∑ i ∈ range (k + 2), F (face i g) := by
  simp [hd]

/-- Drop the first `j` entries. -/
def shift (j : ℕ) (g : ℕ → V m) : ℕ → V m := fun k => g (k + j)

/-- Cup on the left with a function `f` of one group element, read as a cochain of degree one:
`(f ∪ F)(g₀, g₁, …) = f(g₁ − g₀) · F(g₁, g₂, …)`. -/
def cup1 (f : V m → ZMod 2) (F : K m) : K m := fun g => f (g 1 - g 0) * F (shift 1 g)

theorem face_zero_eq (g : ℕ → V m) : face 0 g = shift 1 g := by
  funext k; simp [face, shift]

theorem shift_face_succ (i : ℕ) (g : ℕ → V m) :
    shift 1 (face (i + 1) g) = face i (shift 1 g) := by
  funext k; simp only [shift, face]; split_ifs <;> first | rfl | omega

theorem cup1_face_succ_succ (f : V m → ZMod 2) (F : K m) (i : ℕ) (g : ℕ → V m) :
    cup1 f F (face (i + 1 + 1) g) = f (g 1 - g 0) * F (face (i + 1) (shift 1 g)) := by
  simp only [cup1, shift_face_succ]
  congr 2

theorem cup1_face_one (f : V m → ZMod 2) (F : K m) (g : ℕ → V m) :
    cup1 f F (face 1 g) = f (g 2 - g 0) * F (shift 2 g) := by
  simp only [cup1]
  congr 2

theorem cup1_face_zero (f : V m → ZMod 2) (F : K m) (g : ℕ → V m) :
    cup1 f F (face 0 g) = f (g 2 - g 1) * F (shift 2 g) := by
  simp only [cup1, face_zero_eq]
  congr 2

/-- **Leibniz for a cup with a degree-one cochain.** -/
theorem hd_cup1 (f : V m → ZMod 2) (F : K m) (k : ℕ) (g : ℕ → V m) :
    hd (k + 1) (cup1 f F) g = (f (g 1 - g 0) + f (g 2 - g 0) + f (g 2 - g 1)) * F (shift 2 g) +
      f (g 1 - g 0) * hd k F (shift 1 g) := by
  have hL : hd (k + 1) (cup1 f F) g =
      f (g 1 - g 0) * ∑ i ∈ range (k + 1), F (face (i + 1) (shift 1 g)) +
      f (g 2 - g 0) * F (shift 2 g) + f (g 2 - g 1) * F (shift 2 g) := by
    rw [hd_two, show k + 1 + 2 = k + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ']
    simp only [cup1_face_succ_succ, zero_add, cup1_face_one, cup1_face_zero, mul_sum]
  have hR : hd k F (shift 1 g) = ∑ i ∈ range (k + 1), F (face (i + 1) (shift 1 g)) +
      F (shift 2 g) := by
    rw [hd_two, sum_range_succ', face_zero_eq]
    rfl
  rw [hL, hR]
  linear_combination (-(f (g 1 - g 0) * F (shift 2 g))) * two_zmod

theorem hd_cup1_hom (f : V m →+ ZMod 2) (F : K m) (k : ℕ) (g : ℕ → V m) :
    hd (k + 1) (cup1 f F) g = f (g 1 - g 0) * hd k F (shift 1 g) := by
  rw [hd_cup1]
  have : f (g 2 - g 0) = f (g 1 - g 0) + f (g 2 - g 1) := by
    rw [← map_add]; congr 1; abel
  rw [this]
  linear_combination (f (g 1 - g 0) + f (g 2 - g 1)) * F (shift 2 g) * two_zmod

/-- A cocycle of degree `k`. -/
def Cocycle (k : ℕ) (F : K m) : Prop := ∀ g, hd k F g = 0

theorem local_cup1 (f : V m → ZMod 2) {k : ℕ} {F : K m} (hF : Local k F) :
    Local (k + 1) (cup1 f F) := by
  intro g g' h
  simp only [cup1]
  rw [h 0 (by omega), h 1 (by omega), hF (shift 1 g) (shift 1 g') fun j hj => h _ (by omega)]

theorem invariant_cup1 (f : V m → ZMod 2) {F : K m} (hF : Invariant F) :
    Invariant (cup1 f F) := by
  intro t g
  simp only [cup1, add_sub_add_left_eq_sub]
  congr 1
  exact hF t (shift 1 g)

theorem cocycle_cup1 (f : V m →+ ZMod 2) {k : ℕ} {F : K m} (hF : Cocycle k F) :
    Cocycle (k + 1) (cup1 f F) := fun g => by rw [hd_cup1_hom, hF, mul_zero]

theorem hd_add (k : ℕ) (F F' : K m) (g : ℕ → V m) : hd k (F + F') g = hd k F g + hd k F' g := by
  simp [hd, mul_add, sum_add_distrib]

theorem cup1_add (f : V m → ZMod 2) (F F' : K m) : cup1 f (F + F') = cup1 f F + cup1 f F' := by
  funext g; simp [cup1, mul_add]

theorem cup1_zero (f : V m → ZMod 2) : cup1 f (0 : K m) = 0 := by
  funext g; simp [cup1]

/-- **The swap**: for homomorphisms `a, b` and a cocycle `F`,
`a ∪ b ∪ F + b ∪ a ∪ F = δ((a·b) ∪ F)`. -/
theorem swap (a b : V m →+ ZMod 2) {k : ℕ} {F : K m} (hF : Cocycle k F) (g : ℕ → V m) :
    cup1 a (cup1 b F) g + cup1 b (cup1 a F) g = hd (k + 1) (cup1 (fun v => a v * b v) F) g := by
  rw [hd_cup1, hF, mul_zero, add_zero]
  have e : g 2 - g 0 = (g 1 - g 0) + (g 2 - g 1) := by abel
  have hs : shift 1 (shift 1 g) = shift 2 g := by funext j; simp [shift]
  simp only [cup1, hs, e, map_add]
  have h1 : shift 1 g 1 - shift 1 g 0 = g 2 - g 1 := by simp [shift]
  rw [h1]
  linear_combination (-(a (g 1 - g 0) * b (g 1 - g 0) + a (g 2 - g 1) * b (g 2 - g 1))) *
    F (shift 2 g) * two_zmod

/-! ### Exact cochains -/

/-- A cochain of degree `k` is a coboundary of an invariant cochain of degree `k − 1` (in degree
`0`: it is zero). -/
def Exact : ℕ → K m → Prop
  | 0, F => ∀ g, F g = 0
  | k + 1, F => ∃ E : K m, Local k E ∧ Invariant E ∧ ∀ g, F g = hd k E g

theorem local_add {k : ℕ} {F F' : K m} (h : Local k F) (h' : Local k F') : Local k (F + F') :=
  fun g g' hg => by simp only [Pi.add_apply, h g g' hg, h' g g' hg]

theorem invariant_add {F F' : K m} (h : Invariant F) (h' : Invariant F') : Invariant (F + F') :=
  fun t g => by simp only [Pi.add_apply, h t g, h' t g]

theorem exact_add {k : ℕ} {F F' : K m} (h : Exact k F) (h' : Exact k F') : Exact k (F + F') := by
  cases k with
  | zero => intro g; simp [h g, h' g]
  | succ k =>
    obtain ⟨E, hl, hi, hE⟩ := h
    obtain ⟨E', hl', hi', hE'⟩ := h'
    exact ⟨E + E', local_add hl hl', invariant_add hi hi', fun g => by
      rw [hd_add, Pi.add_apply, hE, hE']⟩

theorem exact_zero (k : ℕ) : Exact k (0 : K m) := by
  cases k with
  | zero => intro g; rfl
  | succ k => exact ⟨0, fun _ _ _ => rfl, fun _ _ => rfl, fun g => by simp [hd]⟩

theorem exact_congr {k : ℕ} {F F' : K m} (h : Exact k F) (e : ∀ g, F g = F' g) : Exact k F' := by
  have : F = F' := funext e
  exact this ▸ h

theorem exact_cup1 (f : V m →+ ZMod 2) {k : ℕ} {F : K m} (h : Exact k F) :
    Exact (k + 1) (cup1 f F) := by
  cases k with
  | zero =>
    refine ⟨0, fun _ _ _ => rfl, fun _ _ => rfl, fun g => ?_⟩
    simp [cup1, h (shift 1 g), hd]
  | succ k =>
    obtain ⟨E, hl, hi, hE⟩ := h
    exact ⟨cup1 f E, local_cup1 f hl, invariant_cup1 f hi, fun g => by
      rw [hd_cup1_hom, cup1, hE]⟩

/-- In char 2, `F + F = 0`. -/
theorem add_self_K (F : K m) : F + F = 0 := by
  funext g; simp [CharTwo.add_self_eq_zero]

/-! ### Pulling back along a homomorphism -/

/-- Pull back along `φ`, vertex by vertex. -/
def pullH {m' : ℕ} (φ : V m' →+ V m) (F : K m) : K m' := fun g => F (fun k => φ (g k))

theorem face_comp {m' : ℕ} (φ : V m' →+ V m) (i : ℕ) (g : ℕ → V m') :
    face i (fun k => φ (g k)) = fun k => φ (face i g k) := by
  funext k; simp only [face]; split_ifs <;> rfl

theorem hd_pullH {m' : ℕ} (φ : V m' →+ V m) (k : ℕ) (F : K m) (g : ℕ → V m') :
    hd k (pullH φ F) g = hd k F (fun j => φ (g j)) := by
  simp only [hd, pullH, face_comp]

theorem local_pullH {m' : ℕ} (φ : V m' →+ V m) {k : ℕ} {F : K m} (h : Local k F) :
    Local k (pullH φ F) := fun g g' hg => h _ _ fun j hj => by rw [hg j hj]

theorem invariant_pullH {m' : ℕ} (φ : V m' →+ V m) {F : K m} (h : Invariant F) :
    Invariant (pullH φ F) := fun t g => by
  simp only [pullH, map_add]; exact h (φ t) _

theorem cocycle_pullH {m' : ℕ} (φ : V m' →+ V m) {k : ℕ} {F : K m} (h : Cocycle k F) :
    Cocycle k (pullH φ F) := fun g => by rw [hd_pullH, h]

theorem exact_pullH {m' : ℕ} (φ : V m' →+ V m) {k : ℕ} {F : K m} (h : Exact k F) :
    Exact k (pullH φ F) := by
  cases k with
  | zero => intro g; exact h _
  | succ k =>
    obtain ⟨E, hl, hi, hE⟩ := h
    exact ⟨pullH φ E, local_pullH φ hl, invariant_pullH φ hi, fun g => by
      rw [hd_pullH]; exact hE _⟩

theorem pullH_cup1 {m' : ℕ} (φ : V m' →+ V m) (f : V m → ZMod 2) (F : K m) :
    pullH φ (cup1 f F) = cup1 (fun v => f (φ v)) (pullH φ F) := by
  funext g; simp only [pullH, cup1, map_sub]; rfl

theorem pullH_add {m' : ℕ} (φ : V m' →+ V m) (F F' : K m) :
    pullH φ (F + F') = pullH φ F + pullH φ F' := rfl

/-- A cochain of degree `0` that is invariant is constant. -/
theorem const_of_local_zero {F : K m} (hl : Local 0 F) (hi : Invariant F) (g g' : ℕ → V m) :
    F g = F g' := by
  have h1 : F g = F (fun _ => (0 : V m)) := by
    rw [← hi (-g 0) g]; exact hl _ _ fun k hk => by
      have : k = 0 := by omega
      subst this; simp
  have h2 : F g' = F (fun _ => (0 : V m)) := by
    rw [← hi (-g' 0) g']; exact hl _ _ fun k hk => by
      have : k = 0 := by omega
      subst this; simp
  rw [h1, h2]

theorem local_face_stair {G : Type*} [AddCommGroup G] {A : Type*} [CommRing A] (f : G → G)
    {q : ℕ} {F : (ℕ → G) → A} (hF : Local (q + 1) F) (g : ℕ → G) :
    F (face (q + 2) (stair f (q + 1) g)) = F (fun k => f (g k)) := by
  refine hF _ _ fun k hk => ?_
  simp only [face, stair, show k < q + 2 by omega, show k ≤ q + 1 by omega, ↓reduceIte]

end Cochains

/-! ## The index-2 subgroup: transfer, splitting, and the connecting map `x₀ ∪` -/

section Rank

variable {m : ℕ}

/-- The first coordinate, a class of degree one. -/
def x0 : V (m + 1) →+ ZMod 2 := Pi.evalAddMonoidHom (fun _ => ZMod 2) 0

/-- Invariant under `H = {x | x₀ = 0}`. -/
def HInv (B : K (m + 1)) : Prop :=
  ∀ h : V (m + 1), killFirst h = h → ∀ g : ℕ → V (m + 1), B (fun k => h + g k) = B g

/-- The transfer: sum over the two cosets of `H`. -/
def tr2 (B : K (m + 1)) : K (m + 1) := fun g => B g + B (fun k => e0 + g k)

/-- Keep `F` on simplices whose first vertex lies in `H`. -/
def chi (F : K (m + 1)) : K (m + 1) := fun g => (1 + g 0 0) * F g

theorem hInv_of_invariant {B : K (m + 1)} (h : Invariant B) : HInv B := fun t _ g => h t g

theorem apply_zero_of_killFirst {h : V (m + 1)} (hh : killFirst h = h) : h 0 = 0 := by
  rw [← hh]; rfl

theorem hInv_add {B B' : K (m + 1)} (h : HInv B) (h' : HInv B') : HInv (B + B') :=
  fun t ht g => by simp only [Pi.add_apply, h t ht g, h' t ht g]

theorem invariant_tr2 {B : K (m + 1)} (hB : HInv B) : Invariant (tr2 B) := by
  intro s g
  have hk : killFirst (killFirst s) = killFirst s := killFirst_killFirst s
  rcases split_elem s with hs | hs
  · simp only [tr2]
    rw [hs, hB _ hk]
    have : (fun k => e0 + (killFirst s + g k)) = fun k => killFirst s + (e0 + g k) := by
      funext k; abel
    rw [this, hB _ hk]
  · simp only [tr2]
    rw [hs]
    have e1 : (fun k => e0 + killFirst s + g k) = fun k => killFirst s + (e0 + g k) := by
      funext k; abel
    have e2 : (fun k => e0 + (e0 + killFirst s + g k)) = fun k => killFirst s + g k := by
      funext k
      rw [← add_assoc, ← add_assoc, e0_add_e0, zero_add]
    rw [e1, e2, hB _ hk, hB _ hk, add_comm]

theorem tr2_invariant {F : K (m + 1)} (hF : Invariant F) (g : ℕ → V (m + 1)) : tr2 F g = 0 := by
  simp only [tr2]; rw [hF]; exact CharTwo.add_self_eq_zero _

theorem local_tr2 {q : ℕ} {B : K (m + 1)} (hB : Local q B) : Local q (tr2 B) := by
  intro g g' h
  simp only [tr2]
  rw [hB g g' h, hB (fun k => e0 + g k) (fun k => e0 + g' k) fun k hk => by simp only [h k hk]]

theorem hd_tr2 (q : ℕ) (B : K (m + 1)) (g : ℕ → V (m + 1)) :
    hd q (tr2 B) g = tr2 (hd q B) g := by
  simp only [hd, tr2, face_add, mul_add, sum_add_distrib]

/-- **The kernel of the transfer is the `G`-invariant cochains.** -/
theorem invariant_of_tr2 {B : K (m + 1)} (hB : HInv B) (h0 : ∀ g, tr2 B g = 0) : Invariant B := by
  have he : ∀ g, B (fun k => e0 + g k) = B g := fun g => by
    have := h0 g
    simp only [tr2] at this
    exact (CharTwo.add_eq_zero.1 this).symm
  intro s g
  have hk : killFirst (killFirst s) = killFirst s := killFirst_killFirst s
  rcases split_elem s with hs | hs
  · rw [hs, hB _ hk]
  · rw [hs]
    have e1 : (fun k => e0 + killFirst s + g k) = fun k => killFirst s + (e0 + g k) := by
      funext k; abel
    rw [e1, hB _ hk, he]

theorem hInv_chi {F : K (m + 1)} (hF : Invariant F) : HInv (chi F) := by
  intro h hh g
  simp only [chi, Pi.add_apply, apply_zero_of_killFirst hh, zero_add, hF h g]

theorem local_chi {k : ℕ} {F : K (m + 1)} (hF : Local k F) : Local k (chi F) := by
  intro g g' h
  simp only [chi]; rw [h 0 (by omega), hF g g' h]

theorem tr2_chi {F : K (m + 1)} (hF : Invariant F) (g : ℕ → V (m + 1)) : tr2 (chi F) g = F g := by
  simp only [tr2, chi, hF e0 g, Pi.add_apply]
  have he : (e0 : V (m + 1)) 0 = 1 := rfl
  rw [he]
  have : ∀ a : ZMod 2, (1 + a) + (1 + (1 + a)) = 1 := by decide
  rw [← add_mul, this, one_mul]

/-- **The connecting map is `x₀ ∪`**: `δ(χF) = x₀ ∪ F` for an invariant cocycle `F`. -/
theorem hd_chi {k : ℕ} {F : K (m + 1)} (hF : Cocycle k F) (g : ℕ → V (m + 1)) :
    hd k (chi F) g = cup1 x0 F g := by
  have h0 := hF g
  rw [hd_two, sum_range_succ'] at h0
  rw [hd_two, sum_range_succ']
  have hf : ∀ i, face (i + 1) g 0 = g 0 := fun i => by simp [face]
  have hf0 : face 0 g 0 = g 1 := by simp [face]
  simp only [chi, hf, hf0, ← mul_sum]
  simp only [cup1, x0, Pi.evalAddMonoidHom_apply, Pi.sub_apply, ← face_zero_eq]
  linear_combination (1 + g 0 0) * h0

theorem stair_addH {h : V (m + 1)} (hh : killFirst h = h) (j : ℕ) (g : ℕ → V (m + 1)) :
    stair (⇑killFirst) j (fun k => h + g k) = fun k => h + stair (⇑killFirst) j g k := by
  funext k
  simp only [stair]
  split_ifs
  · rw [map_add, hh]
  · rfl

theorem hInv_prism {q : ℕ} {F : K (m + 1)} (hF : HInv F) : HInv (prism (⇑killFirst) q F) := by
  intro h hh g
  refine sum_congr rfl fun j _ => ?_
  rw [stair_addH hh, hF h hh]

theorem invariant_pull_killFirst {B : K (m + 1)} (hB : HInv B) :
    Invariant (fun g => B (fun k => killFirst (g k))) := by
  intro t g
  simp only [map_add]
  exact hB _ (killFirst_killFirst t) _

/-- The prism along `killFirst`, on a cocycle of degree `q + 1`: `F − F ∘ p = δ(S F)`. -/
theorem prism_cocycle {q : ℕ} {F : K (m + 1)} (hl : Local (q + 1) F) (hc : Cocycle (q + 1) F)
    (g : ℕ → V (m + 1)) :
    hd q (prism (⇑killFirst) q F) g = F g + F (fun k => killFirst (g k)) := by
  have := homotopy (⇑killFirst) q F g
  have h0 : prism (⇑killFirst) (q + 1) (hd (q + 1) F) g = 0 := by
    simp [prism, hc _]
  rw [h0, add_zero, local_face_stair _ hl, CharTwo.sub_eq_add] at this
  exact this

/-- **Injectivity of `x₀ ∪` in cohomology.** -/
theorem exact_of_cup1 {k : ℕ} {F : K (m + 1)} (hl : Local k F) (hi : Invariant F)
    (hc : Cocycle k F) (h : Exact (k + 1) (cup1 x0 F)) : Exact k F := by
  obtain ⟨E, hEl, hEi, hE⟩ := h
  set D := chi F + E with hD
  have hDh : HInv D := hInv_add (hInv_chi hi) (hInv_of_invariant hEi)
  have hDl : Local k D := local_add (local_chi hl) hEl
  have hDc : Cocycle k D := fun g => by
    rw [hD, hd_add, hd_chi hc, ← hE]; exact CharTwo.add_self_eq_zero _
  have htr : ∀ g, tr2 D g = F g := fun g => by
    simp only [hD, tr2, Pi.add_apply]
    have := tr2_chi hi g
    have h2 := tr2_invariant hEi g
    simp only [tr2] at this h2
    linear_combination this + h2
  cases k with
  | zero =>
    intro g
    rw [← htr g]
    have := hDc (fun j => if j = 0 then g 0 else e0 + g 0)
    rw [hd_two] at this
    simp only [sum_range_succ, sum_range_zero, zero_add] at this
    have e1 : D (face 0 fun j => if j = 0 then g 0 else e0 + g 0) = D (fun k => e0 + g k) :=
      hDl _ _ fun j hj => by
        have : j = 0 := by omega
        subst this; simp [face]
    have e2 : D (face 1 fun j => if j = 0 then g 0 else e0 + g 0) = D g :=
      hDl _ _ fun j hj => by
        have : j = 0 := by omega
        subst this; simp [face]
    rw [e1, e2] at this
    simp only [tr2]
    linear_combination this
  | succ k =>
    refine ⟨tr2 (prism (⇑killFirst) k D), local_tr2 (local_prism _ hDl),
      invariant_tr2 (hInv_prism hDh), fun g => ?_⟩
    rw [hd_tr2]
    simp only [tr2, prism_cocycle hDl hDc]
    have h1 := htr g
    have h2 := tr2_invariant (invariant_pull_killFirst hDh) g
    simp only [tr2] at h1 h2
    linear_combination -h1 - h2

/-- **Exactness at `H*(G)`**: a cocycle whose restriction along `p` is exact is `x₀ ∪ F'` up to
an exact cochain. -/
theorem exists_cup1 {k : ℕ} {F : K (m + 1)} (hl : Local (k + 1) F) (hi : Invariant F)
    (hc : Cocycle (k + 1) F) (h : Exact (k + 1) (fun g => F (fun j => killFirst (g j)))) :
    ∃ F' : K (m + 1), Local k F' ∧ Invariant F' ∧ Cocycle k F' ∧
      Exact (k + 1) (F + cup1 x0 F') := by
  obtain ⟨E', hEl, hEi, hE⟩ := h
  set Y := E' + prism (⇑killFirst) k F with hY
  have hYh : HInv Y := hInv_add (hInv_of_invariant hEi) (hInv_prism (hInv_of_invariant hi))
  have hYl : Local k Y := local_add hEl (local_prism _ hl)
  have hYF : ∀ g, hd k Y g = F g := fun g => by
    rw [hY, hd_add, prism_cocycle hl hc, ← hE g]
    linear_combination (F fun j => killFirst (g j)) * two_zmod
  have hF'c : Cocycle k (tr2 Y) := fun g => by
    rw [hd_tr2, tr2, hYF, hYF, hi]; exact CharTwo.add_self_eq_zero (F g)
  have hF'i : Invariant (tr2 Y) := invariant_tr2 hYh
  refine ⟨tr2 Y, local_tr2 hYl, hF'i, hF'c, Y + chi (tr2 Y), local_add hYl (local_chi
    (local_tr2 hYl)), ?_, fun g => ?_⟩
  · refine invariant_of_tr2 (hInv_add hYh (hInv_chi hF'i)) fun g => ?_
    have := tr2_chi hF'i g
    simp only [tr2, Pi.add_apply] at this ⊢
    linear_combination this + (Y g + Y fun k => e0 + g k) * two_zmod
  · rw [hd_add, hYF, hd_chi hF'c]; rfl

end Rank


/-! ## Polynomial cocycles -/

section Poly

variable {m : ℕ}

/-- `x₀ʲ ∪ F`. -/
def xpow (j : ℕ) (F : K (m + 1)) : K (m + 1) := (cup1 x0)^[j] F

theorem xpow_zero (F : K (m + 1)) : xpow 0 F = F := rfl

theorem xpow_succ (j : ℕ) (F : K (m + 1)) : xpow (j + 1) F = cup1 x0 (xpow j F) :=
  Function.iterate_succ_apply' _ _ _

theorem xpow_add (j : ℕ) (F F' : K (m + 1)) : xpow j (F + F') = xpow j F + xpow j F' := by
  induction j with
  | zero => rfl
  | succ j ih => rw [xpow_succ, xpow_succ, xpow_succ, ih, cup1_add]

theorem xpow_zero_fun (j : ℕ) : xpow j (0 : K (m + 1)) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [xpow_succ, ih, cup1_zero]

theorem local_xpow {d : ℕ} {F : K (m + 1)} (h : Local d F) (j : ℕ) : Local (d + j) (xpow j F) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [xpow_succ]; exact local_cup1 _ ih

theorem invariant_xpow {F : K (m + 1)} (h : Invariant F) (j : ℕ) : Invariant (xpow j F) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [xpow_succ]; exact invariant_cup1 _ ih

theorem cocycle_xpow {d : ℕ} {F : K (m + 1)} (h : Cocycle d F) (j : ℕ) :
    Cocycle (d + j) (xpow j F) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [xpow_succ]; exact cocycle_cup1 x0 ih

theorem exact_xpow {d : ℕ} {F : K (m + 1)} (h : Exact d F) (j : ℕ) : Exact (d + j) (xpow j F) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [xpow_succ]; exact exact_cup1 x0 ih

theorem xpow_restrict (j : ℕ) (F : K (m + 1)) (g : ℕ → V m) :
    xpow (j + 1) F (fun k => zeroFirst (g k)) = 0 := by
  rw [xpow_succ]
  simp only [cup1]
  rw [← map_sub]
  show (zeroFirst (g 1 - g 0)) 0 * _ = 0
  rw [show (zeroFirst (g 1 - g 0)) 0 = 0 from rfl, zero_mul]

theorem cup1_sum (f : V m → ZMod 2) {ι : Type*} (s : Finset ι) (F : ι → K m) :
    cup1 f (∑ j ∈ s, F j) = ∑ j ∈ s, cup1 f (F j) := by
  funext g; simp [cup1, Finset.sum_apply, mul_sum]

theorem local_sum {k : ℕ} {ι : Type*} (s : Finset ι) {F : ι → K m}
    (h : ∀ j ∈ s, Local k (F j)) : Local k (∑ j ∈ s, F j) :=
  Finset.sum_induction _ (Local k) (fun _ _ => local_add) (fun _ _ _ => rfl) h

theorem invariant_sum {ι : Type*} (s : Finset ι) {F : ι → K m}
    (h : ∀ j ∈ s, Invariant (F j)) : Invariant (∑ j ∈ s, F j) :=
  Finset.sum_induction _ Invariant (fun _ _ => invariant_add) (fun _ _ => rfl) h

theorem cocycle_add {k : ℕ} {F F' : K m} (h : Cocycle k F) (h' : Cocycle k F') :
    Cocycle k (F + F') := fun g => by rw [hd_add, h, h', add_zero]

theorem cocycle_zero (k : ℕ) : Cocycle k (0 : K m) := fun g => by simp [hd]

theorem cocycle_sum {k : ℕ} {ι : Type*} (s : Finset ι) {F : ι → K m}
    (h : ∀ j ∈ s, Cocycle k (F j)) : Cocycle k (∑ j ∈ s, F j) :=
  Finset.sum_induction _ (Cocycle k) (fun _ _ => cocycle_add) (cocycle_zero k) h

theorem exact_sum {k : ℕ} {ι : Type*} (s : Finset ι) {F : ι → K m}
    (h : ∀ j ∈ s, Exact k (F j)) : Exact k (∑ j ∈ s, F j) :=
  Finset.sum_induction _ (Exact k) (fun _ _ => exact_add) (exact_zero k) h

theorem pullH_zero {m' : ℕ} (φ : V m' →+ V m) : pullH φ (0 : K m) = 0 := rfl

end Poly

/-- **The polynomial cocycles.** `phi m k P` is the degree-`k` cocycle of `(ℤ/2)ᵐ` read off the
degree-`k` part of `P`: through `P = Σⱼ x₀ʲ · Qⱼ(x₁, …)`, it is `Σⱼ x₀ʲ ∪ p*(phi Qⱼ)`. -/
noncomputable def phi : (m : ℕ) → ℕ → R m → K m
  | 0, k, P => fun _ => if k = 0 then constantCoeff P else 0
  | m + 1, k, P => fun g => ∑ j ∈ range (k + 1),
      xpow j (pullH dropFirst (phi m (k - j) ((finSuccEquiv (ZMod 2) m P).coeff j))) g

theorem phi_succ {m : ℕ} (k : ℕ) (P : R (m + 1)) : phi (m + 1) k P =
    ∑ j ∈ range (k + 1),
      xpow j (pullH dropFirst (phi m (k - j) ((finSuccEquiv (ZMod 2) m P).coeff j))) := by
  funext g; simp only [phi, Finset.sum_apply]

theorem phi_good : ∀ (m k : ℕ) (P : R m),
    Local k (phi m k P) ∧ Invariant (phi m k P) ∧ Cocycle k (phi m k P)
  | 0, k, P => ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun g => by
      rw [hd_two]; simp only [phi]
      split_ifs with h
      · subst h; simp; exact Or.inl rfl
      · simp⟩
  | m + 1, k, P => by
      rw [phi_succ]
      refine ⟨local_sum _ fun j hj => ?_, invariant_sum _ fun j _ => ?_,
        cocycle_sum _ fun j hj => ?_⟩
      · have hj : j ≤ k := by simp at hj; omega
        have := local_xpow (local_pullH dropFirst (phi_good m (k - j)
          ((finSuccEquiv (ZMod 2) m P).coeff j)).1) j
        rwa [Nat.sub_add_cancel hj] at this
      · exact invariant_xpow (invariant_pullH _ (phi_good m _ _).2.1) j
      · have hj : j ≤ k := by simp at hj; omega
        have := cocycle_xpow (cocycle_pullH dropFirst (phi_good m (k - j)
          ((finSuccEquiv (ZMod 2) m P).coeff j)).2.2) j
        rwa [Nat.sub_add_cancel hj] at this

theorem phi_add : ∀ (m k : ℕ) (P Q : R m), phi m k (P + Q) = phi m k P + phi m k Q
  | 0, k, P, Q => by
      funext g; simp only [phi, map_add, Pi.add_apply]; split_ifs <;> simp
  | m + 1, k, P, Q => by
      rw [phi_succ, phi_succ, phi_succ, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [map_add, Polynomial.coeff_add, phi_add m, pullH_add, xpow_add]

theorem phi_zero (m k : ℕ) : phi m k (0 : R m) = 0 := by
  have := phi_add m k 0 0
  rw [add_zero] at this
  simpa using this

theorem phi_smul (m k : ℕ) (c : ZMod 2) (P : R m) : phi m k (c • P) = c • phi m k P := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) c with rfl | rfl
  · simp [phi_zero]
  · simp

/-- `phi` as an additive map. -/
noncomputable def phiHom (m k : ℕ) : R m →+ K m where
  toFun := phi m k
  map_zero' := phi_zero m k
  map_add' := phi_add m k

theorem phi_deg_zero : ∀ (m : ℕ) (P : R m) (g : ℕ → V m), phi m 0 P g = constantCoeff P
  | 0, P, g => by simp [phi]
  | m + 1, P, g => by
      rw [phi_succ]
      simp only [zero_add, sum_range_one, Nat.sub_zero, xpow_zero]
      rw [pullH, phi_deg_zero m, constantCoeff_eq, constantCoeff_eq, finSuccEquiv_coeff_coeff]
      simp

theorem finSuccEquiv_C' {m : ℕ} (c : ZMod 2) :
    finSuccEquiv (ZMod 2) m (C c) = Polynomial.C (C c) :=
  (finSuccEquiv (ZMod 2) m).commutes c

theorem phi_C : ∀ (m k : ℕ) (c : ZMod 2) (g : ℕ → V m),
    phi m k (C c) g = if k = 0 then c else 0
  | 0, k, c, g => by simp [phi]
  | m + 1, k, c, g => by
      rw [phi_succ, finSuccEquiv_C', Finset.sum_apply, sum_range_succ']
      simp only [Polynomial.coeff_C_succ, phi_zero, pullH_zero, xpow_zero_fun, Pi.zero_apply,
        sum_const_zero, zero_add, Polynomial.coeff_C_zero, Nat.sub_zero, xpow_zero]
      rw [pullH, phi_C m]

/-- Restriction to `H`: only the `x₀⁰` part survives. -/
theorem phi_restrict {m : ℕ} (k : ℕ) (P : R (m + 1)) :
    pullH zeroFirst (phi (m + 1) k P) = phi m k ((finSuccEquiv (ZMod 2) m P).coeff 0) := by
  funext g
  rw [pullH, phi_succ, Finset.sum_apply, sum_range_succ']
  simp only [xpow_restrict, sum_const_zero, zero_add, Nat.sub_zero, xpow_zero]
  rfl

/-- **`x₀ ∪ phi P = phi (x₀ P)`.** -/
theorem phi_X0_mul {m : ℕ} (k : ℕ) (P : R (m + 1)) :
    phi (m + 1) (k + 1) (X 0 * P) = cup1 x0 (phi (m + 1) k P) := by
  rw [phi_succ, phi_succ, map_mul, finSuccEquiv_X_zero, sum_range_succ', cup1_sum]
  simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, phi_zero, pullH_zero,
    xpow_zero_fun, add_zero, Nat.add_sub_add_right, xpow_succ]

theorem finSuccEquiv_rename_succ {m : ℕ} (Q : R m) :
    finSuccEquiv (ZMod 2) m (rename Fin.succ Q) = Polynomial.C Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [rename_C, finSuccEquiv_C']
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => rw [map_mul, map_mul, hp, rename_X, finSuccEquiv_X_succ, map_mul]

/-- **Pulled back from `H`.** -/
theorem phi_rename {m : ℕ} (k : ℕ) (Q : R m) :
    phi (m + 1) k (rename Fin.succ Q) = pullH dropFirst (phi m k Q) := by
  rw [phi_succ, finSuccEquiv_rename_succ, sum_range_succ']
  simp only [Polynomial.coeff_C_succ, phi_zero, pullH_zero, xpow_zero_fun, sum_const_zero,
    zero_add, Polynomial.coeff_C_zero, Nat.sub_zero, xpow_zero]

theorem isHomogeneous_of_X_mul {n : ℕ} {i : Fin n} {P : R n} {k : ℕ}
    (h : (X i * P).IsHomogeneous (k + 1)) : P.IsHomogeneous k := by
  intro d hd
  have key : (X i * P).coeff (Finsupp.single i 1 + d) ≠ (0 : ZMod 2) := by rwa [coeff_X_mul]
  have h' := h key
  rw [map_add] at h'
  have : (Finsupp.weight 1) (Finsupp.single i 1) = 1 := by
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  omega

theorem eq_C_of_zero {P : R 0} : P = C (constantCoeff P) := by
  ext d
  rw [Subsingleton.elim d 0, coeff_C, constantCoeff_eq]
  simp

/-- **Injective in cohomology**: a homogeneous polynomial whose cocycle is exact is `0`. -/
theorem phi_inj : ∀ (m k : ℕ) (P : R m), P.IsHomogeneous k → Exact k (phi m k P) → P = 0
  | 0, k, P, hP, hE => by
      cases k with
      | zero =>
        have := hE (fun _ => 0)
        simp only [phi] at this
        simp only [ite_true] at this
        rw [eq_C_of_zero (P := P), this, C_0]
      | succ k =>
        ext d
        by_contra hd
        have := hP hd
        rw [Subsingleton.elim d 0] at this
        simp at this
  | m + 1, k, P, hP, hE => by
      induction k generalizing P with
      | zero =>
        have hQ := hP.finSuccEquiv_coeff_isHomogeneous 0 0 rfl
        have hQ0 := phi_inj m 0 _ hQ (phi_restrict 0 P ▸ exact_pullH zeroFirst hE)
        by_contra hne
        have h0 := hP.totalDegree hne
        rw [totalDegree_eq_zero_iff_eq_C] at h0
        apply hne
        rw [h0, ← constantCoeff_eq]
        have : constantCoeff ((finSuccEquiv (ZMod 2) m P).coeff 0) = constantCoeff P := by
          rw [constantCoeff_eq, constantCoeff_eq, finSuccEquiv_coeff_coeff]
          simp
        rw [← this, hQ0, map_zero, C_0]
      | succ k ih =>
        have hQ := hP.finSuccEquiv_coeff_isHomogeneous 0 (k + 1) (zero_add _)
        have hQ0 := phi_inj m (k + 1) _ hQ (phi_restrict (k + 1) P ▸ exact_pullH zeroFirst hE)
        obtain ⟨P', rfl⟩ : ∃ P', P = X 0 * P' := by
          refine ⟨(finSuccEquiv (ZMod 2) m).symm
            (Polynomial.divX (finSuccEquiv (ZMod 2) m P)), ?_⟩
          have h1 := Polynomial.X_mul_divX_add (finSuccEquiv (ZMod 2) m P)
          rw [hQ0, map_zero, add_zero] at h1
          apply (finSuccEquiv (ZMod 2) m).injective
          rw [map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero, h1]
        have hP' := isHomogeneous_of_X_mul hP
        rw [phi_X0_mul] at hE
        have := ih P' hP' (exact_of_cup1 (phi_good _ _ _).1 (phi_good _ _ _).2.1
          (phi_good _ _ _).2.2 hE)
        rw [this, mul_zero]

/-- **Onto in cohomology**: every invariant cocycle is a polynomial cocycle up to an exact
cochain. -/
theorem phi_onto : ∀ (m k : ℕ) (F : K m), Local k F → Invariant F → Cocycle k F →
    ∃ P : R m, P.IsHomogeneous k ∧ Exact k (F + phi m k P)
  | 0, k, F, hl, hi, hc => by
      have e : ∀ g g' : ℕ → V 0, g = g' := fun g g' => Subsingleton.elim g g'
      cases k with
      | zero =>
        refine ⟨C (F fun _ => 0), isHomogeneous_C _ _, fun g => ?_⟩
        rw [Pi.add_apply, phi_C]
        simp only [ite_true]
        rw [e g (fun _ => 0)]
        exact CharTwo.add_self_eq_zero _
      | succ k =>
        refine ⟨0, isHomogeneous_zero _ _ _, F, fun g g' _ => by rw [e g g'], hi, fun g => ?_⟩
        have hc' := hc g
        rw [hd_two] at hc'
        rw [hd_two, phi_zero, Pi.add_apply, Pi.zero_apply, add_zero]
        simp only [e _ g, sum_const, card_range, nsmul_eq_mul] at hc' ⊢
        push_cast at hc' ⊢
        linear_combination -hc' + F g * two_zmod
  | m + 1, 0, F, hl, hi, hc => by
      obtain ⟨Q, hQ, hQe⟩ := phi_onto m 0 (pullH zeroFirst F) (local_pullH _ hl)
        (invariant_pullH _ hi) (cocycle_pullH _ hc)
      set F1 := F + phi (m + 1) 0 (rename Fin.succ Q) with hF1
      have hg := phi_good (m + 1) 0 (rename Fin.succ Q)
      have hl1 : Local 0 F1 := local_add hl hg.1
      have hi1 : Invariant F1 := invariant_add hi hg.2.1
      have hp : Exact 0 (fun g => F1 (fun j => killFirst (g j))) :=
        exact_congr (exact_pullH dropFirst hQe) fun g => by
          simp only [hF1, Pi.add_apply, phi_rename, pullH]
          rfl
      refine ⟨rename Fin.succ Q, hQ.rename_isHomogeneous, fun g => ?_⟩
      rw [← hF1, const_of_local_zero hl1 hi1 g (fun j => killFirst (g j))]
      exact hp g
  | m + 1, k + 1, F, hl, hi, hc => by
      obtain ⟨Q, hQ, hQe⟩ := phi_onto m (k + 1) (pullH zeroFirst F) (local_pullH _ hl)
        (invariant_pullH _ hi) (cocycle_pullH _ hc)
      set F1 := F + phi (m + 1) (k + 1) (rename Fin.succ Q) with hF1
      have hg := phi_good (m + 1) (k + 1) (rename Fin.succ Q)
      have hl1 : Local (k + 1) F1 := local_add hl hg.1
      have hi1 : Invariant F1 := invariant_add hi hg.2.1
      have hc1 : Cocycle (k + 1) F1 := cocycle_add hc hg.2.2
      have hp : Exact (k + 1) (fun g => F1 (fun j => killFirst (g j))) :=
        exact_congr (exact_pullH dropFirst hQe) fun g => by
          simp only [hF1, Pi.add_apply, phi_rename, pullH]
          rfl
      obtain ⟨F', hl', hi', hc', hx⟩ := exists_cup1 hl1 hi1 hc1 hp
      obtain ⟨P', hP', hP'e⟩ := phi_onto (m + 1) k F' hl' hi' hc'
      refine ⟨rename Fin.succ Q + X 0 * P', hQ.rename_isHomogeneous.add (by
        have := (isHomogeneous_X (ZMod 2) (0 : Fin (m + 1))).mul hP'
        rwa [show 1 + k = k + 1 from Nat.add_comm 1 k] at this), ?_⟩
      refine exact_congr (exact_add hx (exact_cup1 x0 hP'e)) fun g => ?_
      rw [phi_add, phi_X0_mul, cup1_add]
      simp only [hF1, Pi.add_apply]
      linear_combination cup1 x0 F' g * two_zmod
termination_by m k => (m, k)


/-! ## Products with degree-one classes, and naturality -/

/-- The `i`-th coordinate, a class of degree one. -/
def ev {m : ℕ} (i : Fin m) : V m →+ ZMod 2 := Pi.evalAddMonoidHom (fun _ => ZMod 2) i

theorem exact_of_eq {m k : ℕ} {F : K m} (h : ∀ g, F g = 0) : Exact k F :=
  exact_congr (exact_zero k) fun g => (h g).symm

/-- `x₀ʲ ∪ (a ∪ F)` and `a ∪ (x₀ʲ ∪ F)` agree up to an exact cochain. -/
theorem swap_xpow {m : ℕ} (a : V (m + 1) →+ ZMod 2) {d : ℕ} {F : K (m + 1)} (hl : Local d F)
    (hi : Invariant F) (hc : Cocycle d F) :
    ∀ l, Exact (d + l + 1) (xpow l (cup1 a F) + cup1 a (xpow l F))
  | 0 => exact_of_eq fun g => by simp [xpow_zero, CharTwo.add_self_eq_zero]
  | l + 1 => by
    have h1 := exact_cup1 x0 (swap_xpow a hl hi hc l)
    have h2 : Exact (d + l + 1 + 1)
        (cup1 x0 (cup1 a (xpow l F)) + cup1 a (cup1 x0 (xpow l F))) :=
      ⟨cup1 (fun v => x0 v * a v) (xpow l F), local_cup1 _ (local_xpow hl l),
        invariant_cup1 _ (invariant_xpow hi l), fun g => by
          rw [Pi.add_apply, swap x0 a (cocycle_xpow hc l) g]⟩
    refine exact_congr (exact_add h1 h2) fun g => ?_
    simp only [Pi.add_apply, xpow_succ, cup1_add]
    linear_combination (cup1 x0 (cup1 a (xpow l F)) g) * two_zmod

theorem phi_deg_zero_X_mul {m : ℕ} (i : Fin m) (P : R m) (g : ℕ → V m) :
    phi m 0 (X i * P) g = 0 := by
  rw [phi_deg_zero, map_mul, constantCoeff_X, zero_mul]

/-- **Multiplying by a coordinate**: `xᵢ ∪ phi P` is `phi (xᵢ P)` up to an exact cochain. -/
theorem cup1_coord : ∀ (m : ℕ) (i : Fin m) (k : ℕ) (P : R m),
    Exact (k + 1) (cup1 (ev i) (phi m k P) + phi m (k + 1) (X i * P))
  | 0, i, _, _ => i.elim0
  | m + 1, i, k, P => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [phi_X0_mul]
      exact exact_of_eq fun g => by
        show cup1 x0 (phi (m + 1) k P) g + cup1 x0 (phi (m + 1) k P) g = 0
        exact CharTwo.add_self_eq_zero _
    · set Q : ℕ → R m := fun l => (finSuccEquiv (ZMod 2) m P).coeff l with hQ
      have hP1 : phi (m + 1) (k + 1) (X j.succ * P) = ∑ l ∈ range (k + 1),
          xpow l (pullH dropFirst (phi m (k + 1 - l) (X j * Q l))) := by
        rw [phi_succ, map_mul, finSuccEquiv_X_succ, sum_range_succ]
        simp only [Polynomial.coeff_C_mul, Nat.sub_self]
        have : pullH dropFirst (phi m 0 (X j * Q (k + 1))) = 0 := by
          funext g; exact phi_deg_zero_X_mul j _ _
        rw [this, xpow_zero_fun, add_zero]
      rw [hP1, phi_succ, cup1_sum, ← sum_add_distrib]
      refine exact_sum _ fun l hl => ?_
      have hl : l ≤ k := by simp at hl; omega
      have hg := phi_good m (k - l) (Q l)
      have hT := swap_xpow (ev j.succ) (local_pullH dropFirst hg.1)
        (invariant_pullH dropFirst hg.2.1) (cocycle_pullH dropFirst hg.2.2) l
      have hI := exact_xpow (exact_pullH dropFirst (cup1_coord m j (k - l) (Q l))) l
      rw [show k - l + l + 1 = k + 1 by omega] at hT
      rw [show k - l + 1 + l = k + 1 by omega] at hI
      refine exact_congr (exact_add hT hI) fun g => ?_
      rw [show k + 1 - l = k - l + 1 by omega, pullH_add, xpow_add, pullH_cup1]
      simp only [Pi.add_apply]
      have e : (fun v => (ev j) (dropFirst v)) = ⇑(ev j.succ) := rfl
      rw [e]
      linear_combination (xpow l (cup1 (ev j.succ) (pullH dropFirst (phi m (k - l) (Q l)))) g) *
        two_zmod

/-- The linear form of a homomorphism `f : V m → 𝔽₂`. -/
noncomputable def lin {m : ℕ} (f : V m →+ ZMod 2) : R m := ∑ i, f (Pi.single i 1) • (X i : R m)

theorem hom_expand {m : ℕ} (f : V m →+ ZMod 2) (v : V m) :
    f v = ∑ i, f (Pi.single i 1) * ev i v := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  show f (Pi.single i (v i)) = f (Pi.single i 1) * v i
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (v i) with h | h <;> rw [h] <;> simp

theorem exact_smul {m k : ℕ} (c : ZMod 2) {F : K m} (h : Exact k F) : Exact k (c • F) := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) c with rfl | rfl
  · exact exact_of_eq fun g => by simp
  · simpa using h

/-- **Multiplying by a linear form.** -/
theorem cup1_lin {m : ℕ} (f : V m →+ ZMod 2) (k : ℕ) (P : R m) :
    Exact (k + 1) (cup1 f (phi m k P) + phi m (k + 1) (lin f * P)) := by
  have e1 : cup1 f (phi m k P) = ∑ i, f (Pi.single i 1) • cup1 (ev i) (phi m k P) := by
    funext g
    simp only [cup1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hom_expand f, sum_mul]
    refine sum_congr rfl fun i _ => by ring
  have e2 : phi m (k + 1) (lin f * P) = ∑ i, f (Pi.single i 1) • phi m (k + 1) (X i * P) := by
    have : lin f * P = ∑ i, f (Pi.single i 1) • (X i * P) := by
      rw [lin, sum_mul]; exact sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    rw [this]
    have h := map_sum (phiHom m (k + 1)) (fun i => f (Pi.single i 1) • (X i * P)) univ
    simp only [phiHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
    rw [h]
    exact sum_congr rfl fun i _ => phi_smul _ _ _ _
  rw [e1, e2, ← sum_add_distrib]
  refine exact_sum _ fun i _ => ?_
  rw [← smul_add]
  exact exact_smul _ (cup1_coord m i k P)

theorem pullPoly_X {m' m : ℕ} (φ : V m' →+ V m) (i : Fin m) :
    pullPoly φ (X i) = lin ((ev i).comp φ) := by
  simp only [pullPoly, aeval_X, lin, AddMonoidHom.comp_apply]
  rfl

theorem pullPoly_C {m' m : ℕ} (φ : V m' →+ V m) (c : ZMod 2) : pullPoly φ (C c) = C c := by
  simp [pullPoly, algebraMap_eq]

theorem exact_trans {m k : ℕ} {F G H : K m} (h : Exact k (F + G)) (h' : Exact k (G + H)) :
    Exact k (F + H) :=
  exact_congr (exact_add h h') fun g => by
    simp only [Pi.add_apply]; linear_combination G g * two_zmod

theorem exact_comm {m k : ℕ} {F G : K m} (h : Exact k (F + G)) : Exact k (G + F) := by
  rwa [add_comm]

/-- **Naturality**: restriction along `φ` reads as the substitution `pullPoly φ`. -/
theorem phi_natural {m' m : ℕ} (φ : V m' →+ V m) (P : R m) :
    ∀ k, Exact k (pullH φ (phi m k P) + phi m' k (pullPoly φ P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro k
    refine exact_of_eq fun g => ?_
    rw [pullPoly_C, Pi.add_apply, pullH, phi_C, phi_C]
    exact CharTwo.add_self_eq_zero _
  | add p q hp hq =>
    intro k
    refine exact_congr (exact_add (hp k) (hq k)) fun g => ?_
    simp only [phi_add, map_add, pullH_add, Pi.add_apply]
    ring
  | mul_X p n hp =>
    intro k
    rw [mul_comm]
    cases k with
    | zero =>
      refine exact_of_eq fun g => ?_
      rw [Pi.add_apply, pullH, phi_deg_zero_X_mul, map_mul, pullPoly_X, phi_deg_zero, map_mul]
      simp [lin, constantCoeff_X]
    | succ k =>
      have h1 := exact_pullH φ (cup1_coord m n k p)
      rw [pullH_add, pullH_cup1] at h1
      replace h1 := exact_comm h1
      have h2 := exact_cup1 ((ev n).comp φ) (hp k)
      rw [cup1_add] at h2
      have h3 := cup1_lin ((ev n).comp φ) k (pullPoly φ p)
      rw [← pullPoly_X, ← map_mul] at h3
      exact exact_trans h1 (exact_trans h2 h3)

theorem lin_isHomogeneous {m : ℕ} (f : V m →+ ZMod 2) : (lin f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    rw [smul_eq_C_mul]; exact (isHomogeneous_X _ i).C_mul _

theorem pullPoly_isHomogeneous {m' m : ℕ} (φ : V m' →+ V m) {P : R m} {k : ℕ}
    (h : P.IsHomogeneous k) : (pullPoly φ P).IsHomogeneous k := by
  have := h.aeval (fun i => ∑ j, φ (Pi.single j 1) i • (X j : R m')) (n := 1) fun i => by
    have := lin_isHomogeneous ((ev i).comp φ)
    simpa [lin, ev, Pi.evalAddMonoidHom_apply] using this
  simpa [pullPoly] using this

/-! ## The reading of bar cocycles -/

theorem dG_eq_dB {m d : ℕ} (b : BCochain m d) : dG b = dB b := by
  funext g; simp [dG, dB]

theorem cocycle_homog {m k : ℕ} {c : BCochain m k} (hc : CocycleB c) : Cocycle k (homog c) :=
  fun g => by rw [← homog_dG, dG_eq_dB]; exact hc _

/-- **Bar coboundaries are exact homogeneous cochains, and back.** -/
theorem exact_homog_iff {m k : ℕ} (c : BCochain m (k + 1)) :
    Exact (k + 1) (homog c) ↔ CoboundaryB c := by
  constructor
  · rintro ⟨E, hl, hi, hE⟩
    refine ⟨inhom k E, fun x => ?_⟩
    have e1 : c x = homog c (psum x) := by simp [homog, diffs_psum]
    have e2 : dB (inhom k E) x = homog (dG (inhom k E)) (psum x) := by
      simp [homog, diffs_psum, dG_eq_dB]
    have e3 : homog (inhom k E) = E := funext (homog_inhom hl hi)
    rw [e1, e2, homog_dG, e3, hE]
  · rintro ⟨b, hb⟩
    refine ⟨homog b, local_homog b, invariant_homog b, fun g => ?_⟩
    rw [← homog_dG, dG_eq_dB]
    simp [homog, hb]

theorem homog_pullB {m' m k : ℕ} (φ : V m' →+ V m) (c : BCochain m k) :
    homog (pullB φ c) = pullH φ (homog c) := by
  funext g
  simp only [homog, pullB, pullH]
  congr 1
  funext i
  simp [LadderExponentTwo.diffs, map_sub]

theorem cocycleB_pull {m' m k : ℕ} (φ : V m' →+ V m) {c : BCochain m k} (hc : CocycleB c) :
    CocycleB (pullB φ c) := fun g => by
  have : dB (pullB φ c) g = dB c (φ ∘ g) := by
    simp only [dB, pullB, contractNth_comp]; rfl
  rw [this]; exact hc _

theorem cocycleB_add {m k : ℕ} {c c' : BCochain m k} (hc : CocycleB c) (hc' : CocycleB c') :
    CocycleB (c + c') := fun g => by
  have : dB (c + c') g = dB c g + dB c' g := by
    simp only [dB, Pi.add_apply, sum_add_distrib]; ring
  rw [this, hc, hc', add_zero]

open Classical in
/-- **The reading**: a bar cocycle reads as the homogeneous polynomial whose cocycle it is, up
to a coboundary. -/
noncomputable def theta : Reading := fun m k c =>
  if h : ∃ P : R m, P.IsHomogeneous k ∧ Exact k (homog c + phi m k P) then h.choose else 0

theorem theta_spec {m k : ℕ} {c : BCochain m k} (hc : CocycleB c) :
    (theta m k c).IsHomogeneous k ∧ Exact k (homog c + phi m k (theta m k c)) := by
  have h : ∃ P : R m, P.IsHomogeneous k ∧ Exact k (homog c + phi m k P) :=
    phi_onto m k _ (local_homog c) (invariant_homog c) (cocycle_homog hc)
  simp only [theta, h, ↓reduceDIte]
  exact h.choose_spec

theorem eq_of_exact {m k : ℕ} {F : K m} {P P' : R m} (hP : P.IsHomogeneous k)
    (hP' : P'.IsHomogeneous k) (h : Exact k (F + phi m k P)) (h' : Exact k (F + phi m k P')) :
    P = P' := by
  have h2 : Exact k (phi m k (P + P')) := exact_congr (exact_add h h') fun g => by
    simp only [phi_add, Pi.add_apply]; linear_combination F g * two_zmod
  exact CharTwo.add_eq_zero.1 (phi_inj m k _ (hP.add hP') h2)

/-- **`QuillenPolynomial`, proved**: the mod-2 cohomology of `(ℤ/2)ᵐ` is the polynomial ring,
naturally, read on bar cocycles by `theta`. -/
theorem quillenPolynomial : QuillenPolynomial theta := by
  refine ⟨fun m k c hc => (theta_spec hc).1, fun m k c c' hc hc' => ?_, fun m k c hc => ?_,
    fun m m' k φ c hc => ?_⟩
  · have hcc := cocycleB_add hc hc'
    refine eq_of_exact (theta_spec hcc).1 ((theta_spec hc).1.add (theta_spec hc').1)
      (theta_spec hcc).2 ?_
    refine exact_congr (exact_add (theta_spec hc).2 (theta_spec hc').2) fun g => ?_
    simp only [phi_add, Pi.add_apply]
    show _ = (c + c') (diffs k g) + _
    simp only [Pi.add_apply]
    rw [show homog c g = c (diffs k g) from rfl, show homog c' g = c' (diffs k g) from rfl]
    ring
  · constructor
    · intro h0
      have := (theta_spec hc).2
      rw [h0, phi_zero, add_zero] at this
      exact (exact_homog_iff c).1 this
    · intro hcb
      have h1 := (exact_homog_iff c).2 hcb
      exact phi_inj m (k + 1) _ (theta_spec hc).1 (exact_congr (exact_add h1 (theta_spec hc).2)
        fun g => by simp only [Pi.add_apply]; linear_combination homog c g * two_zmod)
  · have hpc := cocycleB_pull φ hc
    refine eq_of_exact (theta_spec hpc).1 (pullPoly_isHomogeneous φ (theta_spec hc).1)
      (theta_spec hpc).2 ?_
    have h1 := exact_pullH φ (theta_spec hc).2
    rw [pullH_add, ← homog_pullB] at h1
    exact exact_trans h1 (phi_natural φ _ k)

/-! ## The ladder theorems, unconditional -/

theorem ladder_bound_proved {n d : ℕ} {f : QCochain n (d + 1)} (hf : CocycleQ f)
    (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) : 2 ^ n - 2 ≤ d + 1 :=
  ladder_bound_q quillenPolynomial hf hvan hnz

theorem ladder_reading_proved {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) :
    theta n (d + 2) (bock f) = L n :=
  ladder_reading_q quillenPolynomial hd hf hvan hnz

theorem ladder_unique_proved {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f f' : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f)
    (hf' : CocycleQ f') (hvan' : VanishesOnProper f') (hnz' : ¬ CoboundaryQ f') :
    CoboundaryQ (f - f') :=
  ladder_unique_q quillenPolynomial hd hf hvan hnz hf' hvan' hnz'

theorem ladder_three_proved {d : ℕ} {f : QCochain 3 (d + 1)} (hf : CocycleQ f)
    (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) :
    6 ≤ d + 1 ∧ (d + 1 = 6 → theta 3 (d + 2) (bock f) = Sq1 3 y3) :=
  ladder_three_q quillenPolynomial hf hvan hnz

theorem ladder_exists_of_sqOne (hS : SqOneImage theta) {n d : ℕ} (hn : 2 ≤ n)
    (hd : d + 1 = 2 ^ n - 2) :
    ∃ f : QCochain n (d + 1), CocycleQ f ∧ VanishesOnProper f ∧ ¬ CoboundaryQ f ∧
      theta n (d + 2) (bock f) = L n :=
  ladder_exists_q quillenPolynomial hS hn hd

end ObeliskV6.Analysis.LadderQuillen

