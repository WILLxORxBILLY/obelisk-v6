import Obelisk.EndpointKernel

/-!
# The boundary's intervals form a cochain complex

Lean core only. Finite sums and differences of rationals, and `xor` of bits, over the cut points
`0, …, n` of the boundary. No distance, angle or measure.

**The complex.** The cells between two setpoints `i ≤ j` (`Obelisk.EndpointKernel`) are the
intervals of the boundary: send the cell `(i, j)` to the arrow `i → j + 1` between cut points.
This is a bijection onto the pairs `a < b` of the `n + 1` cut points, so a reading of the cells is
a *1-cochain* on the simplex whose vertices are the cut points. A function `v` on the cut points
is a 0-cochain, its *coboundary* is `δv (a, b) = v b − v a`, and a 1-cochain is *flat* when every
triangle sum vanishes, `e (a, b) + e (b, c) = e (a, c)`. The unit squares of `EndpointKernel` are
2-cells.

**Declared structure (why this is a reading).** Two landings of a pattern of cells on the
boundary's `n` bands, each a chosen rule:
* *flat Shadow*: band `k` receives every cell whose stretch covers it, `i ≤ k ≤ j`;
* *two points*: band `k` receives what lands at its two setpoints: the cells with radial
  setpoint `k` (`out k`) and the cells with vertical setpoint `k` (`into k`).

**Proved.**
1. *Flat is coboundary (H¹ of the simplex is zero), with no antisymmetry assumed.*
   `gradient_iff_triangles`: a table `A` on `n` labels has every triangle sum
   `A i j + A j k + A k i` zero exactly when `A i j = r i − r j` for one function `r`. The
   one-bit form, `bit_flat_iff_coboundary`: `U i j ⊕ U j k ⊕ U k i = 0` for all triples exactly
   when `U i j = v i ⊕ v j`. `bit_potential_unique`: the potential is unique up to the global
   flip, so the kernel of `δ` on bits is `{0, 1}`, the ℤ/2 0-form symmetry. The same for rationals
   (`potential_unique`): up to a constant.
2. *Each landing is a boundary map.* `shadow_running`: the Shadow arrival at band `k` is the
   running total over cut points `c ≤ k` of out-flow minus in-flow. `shadow_kernel_iff`: the
   Shadow landing sees nothing exactly when out-flow equals in-flow at every cut point: its blind
   patterns are the *circulations*, the 1-cycles.
3. *Both landings together miss exactly the squares.* `both_landings_iff_zero_margins` and
   `both_landings_iff_squares`: a pattern is blind to both landings exactly when every total at
   both setpoints is zero, which `EndpointKernel.kernel_is_square_span` makes exactly the span of
   the unit squares `+ − − +`.

So the cocycles of the sandwich side have a home on the invariants' side: tables on the
boundary's points are 1-cochains, gradients are coboundaries, and the landings are boundary maps
whose common kernel is the squares. The Games lane reads `gradient_iff_triangles` as: a results
table is transitive (one rating explains it) exactly when every triangle sum vanishes.

**Sources.** v2 `2031/bit-preserving-fold.md` (17 Nov 2026: flat one-bit interval fields are a
coboundary plus a cut, the triangle obstruction); v1
`records/runs/20261114-foundations-onslaught/01_DEC_HODGE_SHADOW_KERNEL.md` (14 Nov 2026, S1, S3:
the Shadow running total, its kernel the cycle space, the two kernels meeting in the squares).
-/
namespace Obelisk.IntervalCochains

open Obelisk Obelisk.EndpointKernel

/-! ## 1. Flat is coboundary -/

/-- **Triangle criterion.** A table has every triangle sum zero (repetitions allowed) exactly
when it is a gradient `r i − r j`. -/
theorem gradient_iff_triangles (n : Nat) (A : Nat → Nat → Rat) :
    (∀ i j k, i < n → j < n → k < n → A i j + A j k + A k i = 0) ↔
      ∃ r : Nat → Rat, ∀ i j, i < n → j < n → A i j = r i - r j := by
  constructor
  · intro h
    refine ⟨fun i => A i 0, fun i j hi hj => ?_⟩
    have h0 : 0 < n := by omega
    have hjj := h j j j hj hj hj
    have h00 := h 0 0 0 h0 h0 h0
    have hj0 := h j 0 j hj h0 hj
    have hij0 := h i j 0 hi hj h0
    show A i j = A i 0 - A j 0
    grind
  · rintro ⟨r, hr⟩ i j k hi hj hk
    rw [hr i j hi hj, hr j k hj hk, hr k i hk hi]
    grind

/-- A gradient's potential is unique up to a constant: the kernel of `δ` is the constants. -/
theorem potential_unique (n : Nat) (r s : Nat → Rat)
    (h : ∀ i j, i < n → j < n → r i - r j = s i - s j) :
    ∀ i, i < n → r i = s i + (r 0 - s 0) := by
  intro i hi
  have := h i 0 hi (by omega)
  grind

/-- Flat on the intervals of the cut points `0, …, n` (`a < b < c`) is coboundary. -/
theorem flat_iff_coboundary (n : Nat) (e : Nat → Nat → Rat) :
    (∀ a b c, a < b → b < c → c ≤ n → e a b + e b c = e a c) ↔
      ∃ v : Nat → Rat, ∀ a b, a < b → b ≤ n → e a b = v b - v a := by
  constructor
  · intro h
    refine ⟨fun a => if a = 0 then 0 else e 0 a, fun a b hab hb => ?_⟩
    by_cases ha : a = 0
    · subst ha
      have hb0 : b ≠ 0 := by omega
      show e 0 b = (if b = 0 then 0 else e 0 b) - (if (0 : Nat) = 0 then 0 else e 0 0)
      rw [if_neg hb0, if_pos rfl]
      grind
    · have := h 0 a b (by omega) hab hb
      have hb0 : b ≠ 0 := by omega
      simp only [ha, hb0, if_false]
      grind
  · rintro ⟨v, hv⟩ a b c hab hbc hc
    rw [hv a b hab (by omega), hv b c hbc hc, hv a c (by omega) hc]
    grind

/-- **One bit.** A bit on every pair has every triangle `xor` zero exactly when it is the `xor`
of a bit on each end: a coboundary over ℤ/2. -/
theorem bit_flat_iff_coboundary (n : Nat) (U : Nat → Nat → Bool) :
    (∀ i j k, i < n → j < n → k < n → (U i j ^^ U j k ^^ U k i) = false) ↔
      ∃ v : Nat → Bool, ∀ i j, i < n → j < n → U i j = (v i ^^ v j) := by
  constructor
  · intro h
    refine ⟨fun i => U i 0, fun i j hi hj => ?_⟩
    have h0 : 0 < n := by omega
    have hjj := h j j j hj hj hj
    have hj0 := h j 0 j hj h0 hj
    have hij0 := h i j 0 hi hj h0
    have hii := h i i i hi hi hi
    have hi0 := h i 0 i hi h0 hi
    show U i j = (U i 0 ^^ U j 0)
    revert hjj hj0 hij0 hii hi0
    cases U i j <;> cases U j j <;> cases U j 0 <;> cases U 0 j <;> cases U 0 i <;>
      cases U i 0 <;> cases U i i <;> simp
  · rintro ⟨v, hv⟩ i j k hi hj hk
    rw [hv i j hi hj, hv j k hj hk, hv k i hk hi]
    cases v i <;> cases v j <;> cases v k <;> rfl

/-- **The ℤ/2 0-form symmetry.** Two bit potentials with the same coboundary are equal or differ
by the global flip. -/
theorem bit_potential_unique (n : Nat) (v w : Nat → Bool)
    (h : ∀ i j, i < n → j < n → (v i ^^ v j) = (w i ^^ w j)) :
    (∀ i, i < n → v i = w i) ∨ (∀ i, i < n → v i = !w i) := by
  by_cases hn : n = 0
  · left; intro i hi; omega
  have h0 : 0 < n := by omega
  by_cases e0 : v 0 = w 0
  · left
    intro i hi
    have := h i 0 hi h0
    revert this e0
    cases v i <;> cases w i <;> cases v 0 <;> cases w 0 <;> simp
  · right
    intro i hi
    have := h i 0 hi h0
    revert this e0
    cases v i <;> cases w i <;> cases v 0 <;> cases w 0 <;> simp

/-- The triangle obstruction: three bits on the sides of one triangle with `xor` one are not
the coboundary of any bits on its corners. -/
theorem bit_triangle_obstruction (U : Nat → Nat → Bool) (i j k : Nat)
    (h : (U i j ^^ U j k ^^ U k i) = true) :
    ¬ ∃ v : Nat → Bool, U i j = (v i ^^ v j) ∧ U j k = (v j ^^ v k) ∧ U k i = (v k ^^ v i) := by
  rintro ⟨v, h1, h2, h3⟩
  rw [h1, h2, h3] at h
  revert h
  cases v i <;> cases v j <;> cases v k <;> decide

/-! ## 2. The two landings -/

/-- `out v n k`: the cells with radial setpoint `k` (arrows leaving cut point `k`). -/
def out (v : Grid) (n k : Nat) : Rat := sumTo n (v k)

/-- `into v n k`: the cells with vertical setpoint `k` (arrows arriving at cut point `k + 1`). -/
def into (v : Grid) (n k : Nat) : Rat := sumTo n (fun i => v i k)

/-- Flat Shadow: band `k` receives every cell `(i, j)` whose stretch `i ≤ k ≤ j` covers it. -/
def shadow (v : Grid) (n k : Nat) : Rat :=
  sumTo n (fun i => sumTo n (fun j => if i ≤ k ∧ k ≤ j then v i j else 0))

/-- Two points: band `k` receives the cells with either setpoint at `k`. -/
def twoPoints (v : Grid) (n k : Nat) : Rat := out v n k + into v n k

/-- In-flow at cut point `c`: nothing at `c = 0`, else the cells with vertical setpoint `c − 1`. -/
def inflow (v : Grid) (n c : Nat) : Rat := if c = 0 then 0 else into v n (c - 1)

theorem sumTo_add' (n : Nat) (f g : Nat → Rat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := sum_add n f g

theorem sumTo_congr (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Summing a filter `i ≤ k` over `i < n`, with `k < n`, is the sum over `i < k + 1`. -/
theorem sumTo_le (n k : Nat) (hk : k < n) (g : Nat → Rat) :
    sumTo n (fun i => if i ≤ k then g i else 0) = sumTo (k + 1) g := by
  have h := truncate_sum (fun i => if i ≤ k then g i else 0) (k + 1) n (by omega)
    (fun i hi _ => by simp; omega)
  rw [h]
  exact sumTo_congr _ _ _ (fun i hi => by simp; omega)

/-- Summing a filter `k ≤ j` over `j < n`, with `k ≤ n`, is the total less the first `k`. -/
theorem sumTo_ge (n k : Nat) (hk : k ≤ n) (f : Nat → Rat) :
    sumTo n (fun j => if k ≤ j then f j else 0) = sumTo n f - sumTo k f := by
  have split : ∀ j, f j = (if k ≤ j then f j else 0) + (if k ≤ j then 0 else f j) := by
    intro j; split <;> grind
  have htot : sumTo n f = sumTo n (fun j => if k ≤ j then f j else 0) +
      sumTo n (fun j => if k ≤ j then 0 else f j) := by
    rw [← sumTo_add']
    exact sumTo_congr _ _ _ (fun j _ => split j)
  have hlow : sumTo n (fun j => if k ≤ j then 0 else f j) = sumTo k f := by
    rw [truncate_sum (fun j => if k ≤ j then 0 else f j) k n hk (fun i hi _ => by simp; omega)]
    exact sumTo_congr _ _ _ (fun i hi => by simp; omega)
  rw [htot, hlow]
  grind

/-- **The Shadow landing is a running total of divergence.** For a pattern on the cells
(`v i j = 0` when `j < i`) and a band `k < n`: arrival = `Σ_{c ≤ k} out c − Σ_{c < k} into c`. -/
theorem shadow_running (v : Grid) (n k : Nat) (hk : k < n) (tri : ∀ i j, j < i → v i j = 0) :
    shadow v n k = sumTo (k + 1) (out v n) - sumTo k (into v n) := by
  unfold shadow
  have inner : ∀ i, sumTo n (fun j => if i ≤ k ∧ k ≤ j then v i j else 0) =
      if i ≤ k then sumTo n (v i) - sumTo k (v i) else 0 := by
    intro i
    by_cases hi : i ≤ k
    · simp only [hi, true_and, if_true]
      exact sumTo_ge n k (by omega) (v i)
    · simp only [hi, false_and, if_false]
      exact sumTo_zero n _ (fun _ _ => rfl)
  rw [sumTo_congr n _ _ (fun i _ => inner i), sumTo_le n k hk
    (fun i => sumTo n (v i) - sumTo k (v i))]
  rw [← sumTo_sub]
  have swap : sumTo (k + 1) (fun i => sumTo k (v i)) = sumTo k (into v n) := by
    have h1 := prefix_transpose v (k + 1) k
    unfold prefixMass at h1
    rw [h1]
    apply sumTo_congr
    intro j hj
    unfold into
    exact (truncate_sum (fun i => v i j) (k + 1) n (by omega)
      (fun i hi _ => tri i j (by omega))).symm
  rw [swap]
  rfl

/-- `Σ_{c < k+1} inflow c = Σ_{c < k} into c`. -/
theorem sumTo_inflow (v : Grid) (n : Nat) : ∀ k, sumTo (k + 1) (inflow v n) = sumTo k (into v n)
  | 0 => by simp [sumTo, inflow]; grind
  | k + 1 => by
      have ih := sumTo_inflow v n k
      show sumTo (k + 1) (inflow v n) + inflow v n (k + 1) = sumTo k (into v n) + into v n k
      rw [ih]
      simp [inflow]

/-- **The Shadow landing misses exactly the circulations**: out-flow equals in-flow at every cut
point `c < n` (at the last cut point `n` it then follows from `total_balance`). -/
theorem shadow_kernel_iff (v : Grid) (n : Nat) (tri : ∀ i j, j < i → v i j = 0) :
    (∀ k, k < n → shadow v n k = 0) ↔ ∀ c, c < n → out v n c = inflow v n c := by
  have run : ∀ k, k < n → shadow v n k = sumTo (k + 1) (fun c => out v n c - inflow v n c) := by
    intro k hk
    rw [shadow_running v n k hk tri, ← sumTo_sub, sumTo_inflow]
  constructor
  · intro h c hc
    have hc' := run c hc
    rw [h c hc] at hc'
    by_cases c0 : c = 0
    · subst c0
      simp [sumTo] at hc'
      grind
    · have hp := run (c - 1) (by omega)
      rw [h (c - 1) (by omega)] at hp
      have e : c - 1 + 1 = c := by omega
      rw [e] at hp
      simp only [sumTo] at hc'
      rw [← hp] at hc'
      grind
  · intro h k hk
    rw [run k hk]
    exact sumTo_zero _ _ (fun c hc => by rw [h c (by omega)]; grind)

/-- Every arrow leaves once and arrives once: the totals of `out` and `into` agree. -/
theorem total_balance (v : Grid) (n : Nat) : sumTo n (out v n) = sumTo n (into v n) := by
  have := prefix_transpose v n n
  unfold prefixMass at this
  exact this

/-! ## 3. Both landings together miss exactly the squares -/

/-- A pattern is blind to both landings exactly when every total at both setpoints is zero. -/
theorem both_landings_iff_zero_margins (v : Grid) (n : Nat) (tri : ∀ i j, j < i → v i j = 0) :
    ((∀ k, k < n → shadow v n k = 0) ∧ (∀ k, k < n → twoPoints v n k = 0)) ↔
      zeroMargins n v := by
  rw [shadow_kernel_iff v n tri]
  constructor
  · rintro ⟨hs, ht⟩
    have hin : ∀ c, c < n → into v n c = 0 := by
      intro c
      induction c with
      | zero =>
        intro hc
        have h1 := hs 0 hc
        have h2 := ht 0 hc
        simp [inflow] at h1
        unfold twoPoints at h2
        grind
      | succ c ih =>
        intro hc
        have h1 := hs (c + 1) hc
        have h2 := ht (c + 1) hc
        have h3 := ih (by omega)
        simp only [inflow, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at h1
        unfold twoPoints at h2
        grind
    refine ⟨fun i hi => ?_, fun j hj => hin j hj⟩
    have h2 := ht i hi
    unfold twoPoints at h2
    show out v n i = 0
    have := hin i hi
    grind
  · intro ⟨hr, hc⟩
    have ho : ∀ k, k < n → out v n k = 0 := hr
    have hi : ∀ k, k < n → into v n k = 0 := hc
    refine ⟨fun c hc' => ?_, fun k hk => ?_⟩
    · rw [ho c hc']
      unfold inflow
      split
      · rfl
      · rw [hi (c - 1) (by omega)]
    · unfold twoPoints
      rw [ho k hk, hi k hk]
      grind

/-- **Both landings together miss exactly the unit squares** of `EndpointKernel`. -/
theorem both_landings_iff_squares (v : Grid) (n : Nat) (tri : ∀ i j, j < i → v i j = 0) :
    ((∀ k, k < n → shadow v n k = 0) ∧ (∀ k, k < n → twoPoints v n k = 0)) ↔
      ∃ c : Grid, (∀ a b, ¬ (0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ i j, i < n → j < n → v i j = squareSum c i j :=
  (both_landings_iff_zero_margins v n tri).trans (kernel_is_square_span v n tri)

end Obelisk.IntervalCochains
