import ObeliskV6.Analysis.LadderBoundDischarge

/-!
# Analysis — `2` kills the integral cohomology of `(ℤ/2)ᵐ`, on bar cochains

Mathlib layer. Continues `Analysis.LadderBoundDischarge`, where `IntegralExponentTwo` (every
integral bar cocycle of degree `≥ 2` on `(ℤ/2)ᵐ`, doubled, is a coboundary) was the one cited
input left behind `BocksteinExponentTwo`. Here it is proved, for every rank and every positive
degree, so `BocksteinExponentTwo` is proved too and the `2ⁿ − 2` ladder theorems of
`Analysis.LadderBound` stand on `QuillenPolynomial` alone (with `SqOneImage` for existence).

**The argument** (transfer from an index-2 subgroup, and a splitting). Write
`G = (ℤ/2)ᵐ⁺¹ = C × H`, `C = {0, e₀}`, `H = (ℤ/2)ᵐ`, and `p : G → G` the projection onto `H`
(kill the first coordinate). For an integral cocycle `z`:
* `z ∘ p` is pulled back from `H`, where `2` kills it by induction on `m`;
* `w = z − z ∘ p` is, on homogeneous cochains, `δ(S Z)` with `S` the prism homotopy between the
  identity and `p` (`homotopy`); `S Z` is invariant under `H` only;
* summing over the two cosets of `H` (`tr`) makes it invariant under `G` and commutes with `δ`,
  and on the `G`-invariant `w` it is multiplication by `[G : H] = 2`: so `2w = δ(tr (S Z))`.
The base `m = 0` is the averaging identity of `LadderBoundDischarge` (`|G| = 1`).

Homogeneous cochains are functions of sequences `ℕ → G` (`face`, `hd`); a homogeneous cochain of
degree `d` depends on the first `d + 1` entries (`Local`). The passage to the bar cochains of
`Analysis.LadderBound` is `homog` (differences of consecutive entries) and `inhom` (partial sums);
`homog_dG` says it carries the bar coboundary to the homogeneous one.

**Proved** (no hypothesis):
* `homotopy`: the prism identity `δS + Sδ = id − p*` for any vertex map, on sequences;
* `exists_two_mul`: every integral bar cocycle of positive degree on `(ℤ/2)ᵐ`, doubled, is a
  coboundary;
* `integralExponentTwo : IntegralExponentTwo` and `bocksteinExponentTwo : BocksteinExponentTwo`;
* `ladder_bound_q`, `ladder_reading_q`, `ladder_unique_q`, `ladder_three_q`: the ladder theorems
  with `QuillenPolynomial` as the only hypothesis; `ladder_exists_q` with `SqOneImage` added.

**Still cited:** `QuillenPolynomial` and `SqOneImage` (the mod-2 cohomology ring).
-/

open Finset

namespace ObeliskV6.Analysis.LadderExponentTwo

open ObeliskV6.Analysis.LadderBound ObeliskV6.Analysis.LadderBoundDischarge

/-! ## Homogeneous cochains on sequences -/

section Homogeneous

variable {G : Type*} [AddCommGroup G] {A : Type*} [CommRing A]

/-- Delete the entry at position `i`. -/
def face (i : ℕ) (g : ℕ → G) : ℕ → G := fun k => if k < i then g k else g (k + 1)

/-- The homogeneous coboundary of a cochain of degree `q`:
`δF(g₀, …, g_{q+1}) = Σᵢ (−1)ⁱ F(g₀, …, ĝᵢ, …)`. -/
def hd (q : ℕ) (F : (ℕ → G) → A) (g : ℕ → G) : A :=
  ∑ i ∈ range (q + 2), (-1 : A) ^ i * F (face i g)

/-- The `j`-th step of the prism from the identity to the vertex map `f`:
`(f g₀, …, f gⱼ, gⱼ, gⱼ₊₁, …)`. -/
def stair (f : G → G) (j : ℕ) (g : ℕ → G) : ℕ → G :=
  fun k => if k ≤ j then f (g k) else g (k - 1)

/-- The prism homotopy, on a cochain of degree `q + 1`: `S F(g) = Σⱼ (−1)ʲ F(stair j g)`. -/
def prism (f : G → G) (q : ℕ) (F : (ℕ → G) → A) (g : ℕ → G) : A :=
  ∑ j ∈ range (q + 1), (-1 : A) ^ j * F (stair f j g)

omit [AddCommGroup G] in
theorem face_stair_lt (f : G → G) {i j : ℕ} (h : i ≤ j) (g : ℕ → G) :
    face i (stair f (j + 1) g) = stair f j (face i g) := by
  funext k
  simp only [face, stair]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

omit [AddCommGroup G] in
theorem face_stair_gt (f : G → G) {i j : ℕ} (h : j < i) (g : ℕ → G) :
    face (i + 1) (stair f j g) = stair f j (face i g) := by
  funext k
  simp only [face, stair]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

omit [AddCommGroup G] in
theorem face_stair_succ (f : G → G) (j : ℕ) (g : ℕ → G) :
    face (j + 1) (stair f (j + 1) g) = face (j + 1) (stair f j g) := by
  funext k
  simp only [face, stair]
  split_ifs <;> first | rfl | omega

omit [AddCommGroup G] in
theorem face_zero_stair (f : G → G) (g : ℕ → G) : face 0 (stair f 0 g) = g := by
  funext k
  simp only [face, stair]
  split_ifs <;> first | rfl | omega

theorem neg_one_pow_mul_pow (j : ℕ) (x : A) : (-1 : A) ^ j * ((-1) ^ j * x) = x := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

theorem neg_one_pow_mul_pow_succ (j : ℕ) (x : A) :
    (-1 : A) ^ j * ((-1) ^ (j + 1) * x) = -x := by
  rw [pow_succ, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

theorem sum_range_split (a : ℕ → A) {j n : ℕ} (h : j + 2 ≤ n) :
    ∑ i ∈ range n, a i = ∑ i ∈ range j, a i + a j + a (j + 1) + ∑ i ∈ Ico (j + 2) n, a i := by
  rw [← sum_range_add_sum_Ico _ h, sum_range_succ, sum_range_succ]

omit [AddCommGroup G] in
/-- **The prism identity**: `δ(S F) + S(δF) = F − F ∘ f`, where the last term is read through
`face (q + 2) (stair f (q + 1) g)`, which agrees with `f ∘ g` on the first `q + 2` entries. -/
theorem homotopy (f : G → G) (q : ℕ) (F : (ℕ → G) → A) (g : ℕ → G) :
    hd q (prism f q F) g + prism f (q + 1) (hd (q + 1) F) g =
      F g - F (face (q + 2) (stair f (q + 1) g)) := by
  set t : ℕ → ℕ → A := fun i j => (-1 : A) ^ i * ((-1) ^ j * F (stair f j (face i g))) with ht
  have h1 : hd q (prism f q F) g =
      ∑ j ∈ range (q + 1), (∑ i ∈ range (j + 1), t i j + ∑ i ∈ Ico (j + 1) (q + 2), t i j) := by
    simp only [hd, prism, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_range_add_sum_Ico _ (by simp at hj; omega)]
  have h2 : prism f (q + 1) (hd (q + 1) F) g =
      ∑ j ∈ range (q + 2), ((-1 : A) ^ j * ∑ i ∈ range j, (-1) ^ i * F (face i (stair f j g))) +
      (∑ j ∈ range (q + 2), F (face j (stair f j g)) -
      ∑ j ∈ range (q + 2), F (face (j + 1) (stair f j g))) +
      ∑ j ∈ range (q + 2),
        ((-1 : A) ^ j * ∑ i ∈ Ico (j + 2) (q + 3), (-1) ^ i * F (face i (stair f j g))) := by
    simp only [prism, hd]
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [show q + 1 + 2 = q + 3 by ring,
      sum_range_split _ (show j + 2 ≤ q + 3 by simp at hj; omega)]
    rw [mul_add, mul_add, mul_add, neg_one_pow_mul_pow, neg_one_pow_mul_pow_succ]
    ring
  have hA : ∑ j ∈ range (q + 2),
      ((-1 : A) ^ j * ∑ i ∈ range j, (-1) ^ i * F (face i (stair f j g))) =
      -∑ j ∈ range (q + 1), ∑ i ∈ range (j + 1), t i j := by
    rw [sum_range_succ']
    simp only [sum_range_zero, mul_zero, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [face_stair_lt f (by simp at hi; omega)]
    simp only [ht, pow_succ]; ring
  have hD : ∑ j ∈ range (q + 2),
      ((-1 : A) ^ j * ∑ i ∈ Ico (j + 2) (q + 3), (-1) ^ i * F (face i (stair f j g))) =
      -∑ j ∈ range (q + 1), ∑ i ∈ Ico (j + 1) (q + 2), t i j := by
    rw [sum_range_succ]
    simp only [show q + 1 + 2 = q + 3 by ring, Ico_self, sum_empty, mul_zero, add_zero,
      ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show Ico (j + 2) (q + 3) = Ico (j + 1 + 1) (q + 2 + 1) from rfl,
      ← sum_Ico_add' (fun i => (-1 : A) ^ i * F (face i (stair f j g))) (j + 1) (q + 2) 1]
    simp only [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [face_stair_gt f (by simp at hi; omega)]
    simp only [ht, pow_succ]; ring
  have hB1 : ∑ j ∈ range (q + 2), F (face j (stair f j g)) =
      ∑ j ∈ range (q + 1), F (face (j + 1) (stair f j g)) + F g := by
    rw [sum_range_succ', face_zero_stair]
    congr 1
    exact sum_congr rfl fun j _ => by rw [face_stair_succ]
  have hB2 : ∑ j ∈ range (q + 2), F (face (j + 1) (stair f j g)) =
      ∑ j ∈ range (q + 1), F (face (j + 1) (stair f j g)) +
        F (face (q + 2) (stair f (q + 1) g)) := sum_range_succ _ _
  rw [h1, h2, hA, hD, hB1, hB2, sum_add_distrib]
  ring

/-- A cochain of degree `d`: it depends only on the first `d + 1` entries. -/
def Local (d : ℕ) (F : (ℕ → G) → A) : Prop :=
  ∀ g g' : ℕ → G, (∀ k ≤ d, g k = g' k) → F g = F g'

/-- Invariant under translation by `G`. -/
def Invariant (F : (ℕ → G) → A) : Prop :=
  ∀ (t : G) (g : ℕ → G), F (fun k => t + g k) = F g

omit [AddCommGroup G] in
theorem local_prism (f : G → G) {q : ℕ} {F : (ℕ → G) → A} (hF : Local (q + 1) F) :
    Local q (prism f q F) := by
  intro g g' h
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  congr 1
  refine hF _ _ fun k hk => ?_
  simp only [stair]
  split_ifs
  · rw [h k (by omega)]
  · rw [h (k - 1) (by omega)]

/-- Differences of consecutive entries: the bar coordinates of a homogeneous simplex. -/
def diffs (d : ℕ) (g : ℕ → G) : Fin d → G := fun i => g (i.val + 1) - g i.val

/-- A bar cochain read on homogeneous simplices. -/
def homog {d : ℕ} (b : (Fin d → G) → A) : (ℕ → G) → A := fun g => b (diffs d g)

/-- Partial sums: the homogeneous simplex `(0, x₀, x₀ + x₁, …)` of bar coordinates `x`. -/
def psum {d : ℕ} (x : Fin d → G) (k : ℕ) : G :=
  ∑ i ∈ range k, if h : i < d then x ⟨i, h⟩ else 0

/-- A homogeneous cochain read on bar coordinates. -/
def inhom (d : ℕ) (B : (ℕ → G) → A) : (Fin d → G) → A := fun x => B (psum x)

omit [CommRing A] in
theorem local_homog {d : ℕ} (b : (Fin d → G) → A) : Local d (homog b) := by
  intro g g' h
  simp only [homog]
  congr 1
  funext i
  have := i.isLt
  simp only [diffs]
  rw [h _ (by omega), h _ (by omega)]

omit [CommRing A] in
theorem invariant_homog {d : ℕ} (b : (Fin d → G) → A) : Invariant (homog b) := by
  intro t g
  simp only [homog]
  congr 1
  funext i
  simp only [diffs, add_sub_add_left_eq_sub]

theorem diffs_psum {d : ℕ} (x : Fin d → G) : diffs d (psum x) = x := by
  funext i
  simp [diffs, psum, sum_range_succ, i.isLt]

theorem psum_diffs {d : ℕ} (g : ℕ → G) (k : ℕ) : psum (diffs d g) k = g (min k d) - g 0 := by
  induction k with
  | zero => simp [psum]
  | succ k ih =>
    simp only [psum] at ih ⊢
    rw [sum_range_succ, ih]
    by_cases h : k < d
    · simp only [h, ↓reduceDIte]
      rw [min_eq_left (by omega), min_eq_left (by omega)]
      simp only [diffs]; abel
    · simp only [h, ↓reduceDIte, add_zero]
      rw [min_eq_right (by omega), min_eq_right (by omega)]

omit [CommRing A] in
theorem homog_inhom {d : ℕ} {B : (ℕ → G) → A} (hl : Local d B) (hi : Invariant B) (g : ℕ → G) :
    homog (inhom d B) g = B g := by
  simp only [homog, inhom]
  rw [← hi (-g 0) g]
  refine hl _ _ fun k hk => ?_
  rw [psum_diffs, min_eq_left hk]; abel

/-- The bar coboundary for any abelian group `G` (`dR` is the case `G = V n`). -/
def dG {d : ℕ} (b : (Fin d → G) → A) (g : Fin (d + 1) → G) : A :=
  b (fun i => g i.succ) +
    ∑ j : Fin (d + 1), (-1 : A) ^ (j.val + 1) * b (Fin.contractNth j (· + ·) g)

theorem diffs_face_zero {d : ℕ} (g : ℕ → G) :
    diffs d (face 0 g) = fun i => diffs (d + 1) g i.succ := by
  funext i
  simp [diffs, face]

theorem diffs_face_succ {d : ℕ} (g : ℕ → G) (j : Fin (d + 1)) :
    diffs d (face (j.val + 1) g) = Fin.contractNth j (· + ·) (diffs (d + 1) g) := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    simp only [diffs, face, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    simp only [diffs, face, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | abel
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    simp only [diffs, face, Fin.val_succ]
    split_ifs <;> first | rfl | omega

/-- **The bar coboundary is the homogeneous one**: `homog (δ b) = δ (homog b)`. -/
theorem homog_dG {d : ℕ} (b : (Fin d → G) → A) (g : ℕ → G) :
    homog (dG b) g = hd d (homog b) g := by
  simp only [homog, dG, hd]
  rw [sum_range_succ', sum_range]
  simp only [diffs_face_succ, diffs_face_zero, pow_zero, one_mul]
  rw [add_comm]

theorem face_add (t : G) (i : ℕ) (g : ℕ → G) :
    face i (fun k => t + g k) = fun k => t + face i g k := by
  funext k; simp only [face]; split_ifs <;> rfl

end Homogeneous

/-! ## `(ℤ/2)ᵐ⁺¹ = C × (ℤ/2)ᵐ` -/

section Rank

variable {m : ℕ}

/-- Forget the first coordinate. -/
def dropFirst : V (m + 1) →+ V m where
  toFun := Fin.tail
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Put `0` in the first coordinate. -/
def zeroFirst : V m →+ V (m + 1) where
  toFun x := Fin.cons (0 : ZMod 2) x
  map_zero' := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_add' x y := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The projection onto `H = {x | x₀ = 0}`. -/
def killFirst : V (m + 1) →+ V (m + 1) := zeroFirst.comp dropFirst

/-- The generator of `C`. -/
def e0 : V (m + 1) := Fin.cons 1 0

theorem killFirst_apply_zero (s : V (m + 1)) : killFirst s 0 = 0 := rfl

theorem killFirst_apply_succ (s : V (m + 1)) (i : Fin m) : killFirst s i.succ = s i.succ := rfl

theorem killFirst_killFirst (s : V (m + 1)) : killFirst (killFirst s) = killFirst s := rfl

theorem killFirst_e0 : killFirst (e0 : V (m + 1)) = 0 := by
  funext i; refine Fin.cases rfl (fun i => ?_) i; rfl

theorem e0_add_e0 : (e0 : V (m + 1)) + e0 = 0 := by
  funext i; refine Fin.cases rfl (fun i => ?_) i; rfl

/-- Every element is `h` or `e₀ + h` with `h ∈ H`. -/
theorem split_elem (s : V (m + 1)) : s = killFirst s ∨ s = e0 + killFirst s := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (s 0) with h | h
  · left; funext i; refine Fin.cases ?_ (fun i => ?_) i
    · simp [killFirst_apply_zero, h]
    · rfl
  · right; funext i; refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Pi.add_apply, killFirst_apply_zero, add_zero, h]; rfl
    · simp only [Pi.add_apply, killFirst_apply_succ]
      show s i.succ = 0 + s i.succ
      rw [zero_add]

/-- Invariant under translation by `H`. -/
def HInvariant (B : (ℕ → V (m + 1)) → ℤ) : Prop :=
  ∀ h : V (m + 1), killFirst h = h → ∀ g : ℕ → V (m + 1), B (fun k => h + g k) = B g

/-- The transfer from `H` to `G`: sum over the two cosets. -/
def tr (B : (ℕ → V (m + 1)) → ℤ) (g : ℕ → V (m + 1)) : ℤ := B g + B (fun k => e0 + g k)

theorem invariant_tr {B : (ℕ → V (m + 1)) → ℤ} (hB : HInvariant B) : Invariant (tr B) := by
  intro s g
  have hk : killFirst (killFirst s) = killFirst s := killFirst_killFirst s
  rcases split_elem s with hs | hs
  · simp only [tr]
    rw [hs, hB _ hk]
    have : (fun k => e0 + (killFirst s + g k)) = fun k => killFirst s + (e0 + g k) := by
      funext k; abel
    rw [this, hB _ hk]
  · simp only [tr]
    rw [hs]
    have e1 : (fun k => e0 + killFirst s + g k) = fun k => killFirst s + (e0 + g k) := by
      funext k; abel
    have e2 : (fun k => e0 + (e0 + killFirst s + g k)) = fun k => killFirst s + g k := by
      funext k
      rw [← add_assoc, ← add_assoc, e0_add_e0, zero_add]
    rw [e1, e2, hB _ hk, hB _ hk, add_comm]

theorem tr_of_invariant {F : (ℕ → V (m + 1)) → ℤ} (hF : Invariant F) (g : ℕ → V (m + 1)) :
    tr F g = 2 * F g := by
  simp only [tr]; rw [hF]; ring

theorem local_tr {q : ℕ} {B : (ℕ → V (m + 1)) → ℤ} (hB : Local q B) : Local q (tr B) := by
  intro g g' h
  simp only [tr]
  rw [hB g g' h, hB (fun k => e0 + g k) (fun k => e0 + g' k) fun k hk => by simp only [h k hk]]

theorem hd_tr (q : ℕ) (B : (ℕ → V (m + 1)) → ℤ) (g : ℕ → V (m + 1)) :
    hd q (tr B) g = tr (hd q B) g := by
  simp only [hd, tr, face_add, mul_add, sum_add_distrib]

theorem stair_add {h : V (m + 1)} (hh : killFirst h = h) (j : ℕ) (g : ℕ → V (m + 1)) :
    stair (⇑killFirst) j (fun k => h + g k) = fun k => h + stair (⇑killFirst) j g k := by
  funext k
  simp only [stair]
  split_ifs
  · rw [map_add, hh]
  · rfl

theorem hInvariant_prism {q : ℕ} {F : (ℕ → V (m + 1)) → ℤ} (hF : Invariant F) :
    HInvariant (prism (⇑killFirst) q F) := by
  intro h hh g
  refine sum_congr rfl fun j _ => ?_
  rw [stair_add hh, hF]

end Rank

/-! ## Pulling back along a homomorphism -/

theorem dZ_pull {m n d : ℕ} (φ : V m →+ V n) (z : (Fin d → V n) → ℤ) (g : Fin (d + 1) → V m) :
    dZ (fun x => z (φ ∘ x)) g = dZ z (φ ∘ g) := by
  simp only [dZ, contractNth_comp]
  rfl

theorem dZ_eq_dG {n d : ℕ} (b : (Fin d → V n) → ℤ) : dZ b = dG b := rfl

/-! ## The integral exponent -/

/-- **`2` kills every integral bar cocycle of positive degree on `(ℤ/2)ᵐ`**: `2 z = δc`. -/
theorem exists_two_mul (m q : ℕ) (z : (Fin (q + 1) → V m) → ℤ) (hz : CocycleZ z) :
    ∃ c : (Fin q → V m) → ℤ, ∀ x, 2 * z x = dZ c x := by
  induction m generalizing q with
  | zero =>
    obtain ⟨c, hc⟩ := integral_pow_exact hz
    refine ⟨fun x => 2 * c x, fun x => ?_⟩
    rw [dZ_eq_dR, dR_const_mul, ← dZ_eq_dR, ← hc x]; ring
  | succ m ih =>
    -- the part pulled back from `H`
    set z' : (Fin (q + 1) → V m) → ℤ := fun x => z (zeroFirst ∘ x) with hz'def
    have hz' : CocycleZ z' := fun g => by rw [hz'def, dZ_pull, hz]
    obtain ⟨c0, hc0⟩ := ih q z' hz'
    set c1 : (Fin q → V (m + 1)) → ℤ := fun y => c0 (dropFirst ∘ y) with hc1def
    have hc1 : ∀ x, dZ c1 x = 2 * z (killFirst ∘ x) := fun x => by
      rw [hc1def, dZ_pull, ← hc0]; rfl
    -- the part that vanishes on `H`, through homogeneous cochains
    set Z : (ℕ → V (m + 1)) → ℤ := homog z with hZ
    have hdZ : ∀ g, hd (q + 1) Z g = 0 := fun g => by
      rw [hZ, ← homog_dG, ← dZ_eq_dG]; exact hz _
    have hW : ∀ g, hd q (prism (⇑killFirst) q Z) g = Z g - Z (fun k => killFirst (g k)) := by
      intro g
      have := homotopy (⇑killFirst) q Z g
      have h0 : prism (⇑killFirst) (q + 1) (hd (q + 1) Z) g = 0 := by
        simp [prism, hdZ]
      rw [h0, add_zero] at this
      rw [this]
      congr 1
      refine local_homog z _ _ fun k hk => ?_
      simp only [face, stair, show k < q + 2 by omega, show k ≤ q + 1 by omega, ↓reduceIte]
    set B := tr (prism (⇑killFirst) q Z) with hBdef
    have hBl : Local q B := local_tr (local_prism _ (local_homog z))
    have hBi : Invariant B := invariant_tr (hInvariant_prism (invariant_homog z))
    have hinvW : Invariant (fun g => Z g - Z (fun k => killFirst (g k))) := by
      intro t g
      simp only [hZ, map_add]
      rw [invariant_homog z t g, invariant_homog z (killFirst t)]
    have hB : ∀ g, hd q B g = 2 * (Z g - Z (fun k => killFirst (g k))) := fun g => by
      rw [hBdef, hd_tr]
      have : hd q (prism (⇑killFirst) q Z) = fun g => Z g - Z (fun k => killFirst (g k)) :=
        funext hW
      rw [this, tr_of_invariant hinvW]
    set c' : (Fin q → V (m + 1)) → ℤ := inhom q B with hc'def
    have hc' : ∀ x, dZ c' x = 2 * (z x - z (killFirst ∘ x)) := fun x => by
      have e1 : dZ c' x = homog (dG c') (psum x) := by
        simp only [homog, diffs_psum, dZ_eq_dG]
      have e2 : homog c' = B := funext (homog_inhom hBl hBi)
      rw [e1, homog_dG, e2, hB, hZ]
      simp only [homog, diffs_psum]
      congr 3
      funext i
      simp only [diffs, Function.comp_apply]
      rw [← map_sub]
      congr 1
      exact congrFun (diffs_psum x) i
    refine ⟨fun y => c' y + c1 y, fun x => ?_⟩
    rw [dZ_eq_dR, dR_add, ← dZ_eq_dR, ← dZ_eq_dR, hc', hc1]
    ring

/-- **`IntegralExponentTwo`, proved.** -/
theorem integralExponentTwo : IntegralExponentTwo :=
  fun m k z hz => exists_two_mul m (k + 1) z hz

/-- **`BocksteinExponentTwo`, proved**: a `ℚ/ℤ` class on `(ℤ/2)ᵐ` is determined by its Bockstein
read mod 2. -/
theorem bocksteinExponentTwo : BocksteinExponentTwo :=
  bocksteinExponentTwo_of_integral integralExponentTwo

/-! ## The ladder theorems with `QuillenPolynomial` as the only hypothesis -/

section Quillen

variable {Θ : Reading} (hQ : QuillenPolynomial Θ)
include hQ

/-- **The `2ⁿ − 2` bound, with Quillen alone.** -/
theorem ladder_bound_q {n d : ℕ} {f : QCochain n (d + 1)} (hf : CocycleQ f)
    (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) : 2 ^ n - 2 ≤ d + 1 :=
  ladder_bound hQ bocksteinExponentTwo hf hvan hnz

/-- **In degree `2ⁿ − 2` the Bockstein reads as `L`, with Quillen alone.** -/
theorem ladder_reading_q {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) :
    Θ n (d + 2) (bock f) = L n :=
  ladder_reading hQ bocksteinExponentTwo hd hf hvan hnz

/-- **At most one class in degree `2ⁿ − 2`, with Quillen alone.** -/
theorem ladder_unique_q {n d : ℕ} (hd : d + 1 = 2 ^ n - 2) {f f' : QCochain n (d + 1)}
    (hf : CocycleQ f) (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f)
    (hf' : CocycleQ f') (hvan' : VanishesOnProper f') (hnz' : ¬ CoboundaryQ f') :
    CoboundaryQ (f - f') :=
  ladder_unique hQ bocksteinExponentTwo hd hf hvan hnz hf' hvan' hnz'

/-- **Existence for every `n ≥ 2`, with Quillen and `SqOneImage`.** -/
theorem ladder_exists_q (hS : SqOneImage Θ) {n d : ℕ} (hn : 2 ≤ n) (hd : d + 1 = 2 ^ n - 2) :
    ∃ f : QCochain n (d + 1), CocycleQ f ∧ VanishesOnProper f ∧ ¬ CoboundaryQ f ∧
      Θ n (d + 2) (bock f) = L n :=
  ladder_exists hQ bocksteinExponentTwo hS hn hd

/-- **`n = 3`, with Quillen alone.** -/
theorem ladder_three_q {d : ℕ} {f : QCochain 3 (d + 1)} (hf : CocycleQ f)
    (hvan : VanishesOnProper f) (hnz : ¬ CoboundaryQ f) :
    6 ≤ d + 1 ∧ (d + 1 = 6 → Θ 3 (d + 2) (bock f) = Sq1 3 y3) :=
  ladder_three hQ bocksteinExponentTwo hf hvan hnz

end Quillen

end ObeliskV6.Analysis.LadderExponentTwo

