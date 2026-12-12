import Mathlib

/-!
# On every connected graph, the strings reached are exactly the even-`Y` ones

Mathlib. This extends `Bridges.EvenYCount` and `Bridges.EvenYPath` (core, list form) from paths
to any graph that has a spanning tree. A Pauli string on `n` cells is `v : Fin n → ZMod 2 × ZMod 2`
with letters `(x, z)`: `I = (0,0)`, `X = (1,0)`, `Z = (0,1)`, `Y = (1,1)`. The product is `v + g`,
the commutation form is `sympl v g = Σ (x_v z_g + z_v x_g)`, and the parity of `Y` is
`ypar v = Σ x_v z_v`. A quarter-turn by a generator `g` that anticommutes with `v` sends `v` to
`v + g`. The starting strings are those with no `Y` (`noY`), the local products.

The graph enters through a numbering toward a root (`Order`): each cell `i` other than the last
has a neighbour `p i` with a larger number. Every connected graph has one: number the cells by
decreasing distance from a root, and the parent in a breadth-first tree is such a neighbour. The
generators are the local `Y` on each cell and, on each tree edge, `Y_iX_{p i}` and `X_iY_{p i}`.
Adding generators only adds strings.

* `ypar_add`: `ypar(v + g) = ypar v + ypar g + sympl v g`.
* `reached_even`: if every generator has an odd number of `Y`s, then only even-`Y` strings are
  reached.
* **`reaches_all`**: every even-`Y` string is reached. A `Y` on cell `k` is pushed to its
  parent `p k` with at most two moves (`Y I → Z Y`, `Y Z → I Y`, `Y Y → I Z`, `Y X → Y Z → I Y`).
  Cells are cleared in increasing order, and at the root the even parity leaves no `Y`.
* **`reached_iff`**: so the strings reached are exactly the even-`Y` ones. By
  `EvenYCount.even_count` there are `(4ⁿ + 2ⁿ)/2` of them, the count the engine checks for
  connected graphs on at most 4 vertices.
-/

namespace ObeliskV6.Analysis.Substrate.EvenYGraph

set_option linter.unusedSimpArgs false

variable {n : ℕ}

/-- A letter `(x, z)`. -/
abbrev L := ZMod 2 × ZMod 2

def lX : L := (1, 0)
def lY : L := (1, 1)

/-- The commutation form. -/
def sympl (v w : Fin n → L) : ZMod 2 := ∑ i, ((v i).1 * (w i).2 + (v i).2 * (w i).1)

/-- The parity of the number of `Y`s. -/
def ypar (v : Fin n → L) : ZMod 2 := ∑ i, (v i).1 * (v i).2

theorem ypar_add (v g : Fin n → L) : ypar (v + g) = ypar v + ypar g + sympl v g := by
  simp only [ypar, sympl, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem sympl_add_right (v g h : Fin n → L) : sympl v (g + h) = sympl v g + sympl v h := by
  simp only [sympl, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem sympl_single (v : Fin n → L) (k : Fin n) (a : L) :
    sympl v (Pi.single k a) = (v k).1 * a.2 + (v k).2 * a.1 := by
  simp only [sympl]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [Pi.single_apply, hi]
  · simp

theorem ypar_single (k : Fin n) (a : L) : ypar (Pi.single k a : Fin n → L) = a.1 * a.2 := by
  simp only [ypar]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [Pi.single_apply, hi]
  · simp

/-- The strings reached from `base` by quarter-turns with generators in `gens`. -/
inductive Reached (gens : Set (Fin n → L)) (base : Set (Fin n → L)) : (Fin n → L) → Prop
  | base (v) : v ∈ base → Reached gens base v
  | step (v g) : Reached gens base v → g ∈ gens → sympl v g = 1 → Reached gens base (v + g)

/-- No `Y` anywhere. -/
def noY : Set (Fin n → L) := {u | ∀ i, u i ≠ lY}

/-- **Real operations keep the parity of `Y`.** -/
theorem reached_even {gens : Set (Fin n → L)} (hodd : ∀ g ∈ gens, ypar g = 1)
    {base : Set (Fin n → L)} (hb : ∀ u ∈ base, ypar u = 0) {v : Fin n → L}
    (h : Reached gens base v) : ypar v = 0 := by
  induction h with
  | base v hv => exact hb v hv
  | step v g _ hg hs ih => rw [ypar_add, ih, hodd g hg, hs]; decide

theorem noY_even (u : Fin n → L) (hu : u ∈ noY) : ypar u = 0 := by
  simp only [ypar]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hu i
  rcases hui : u i with ⟨a, b⟩
  rw [hui] at this
  simp only [lY, ne_eq] at this
  fin_cases a <;> fin_cases b
  all_goals first | decide | exact absurd rfl this

/-- A move backwards: if `v + g` is reached and `g` anticommutes with `v`, then `v` is reached. -/
theorem back {gens base : Set (Fin n → L)} {v g : Fin n → L} (h : Reached gens base (v + g))
    (hg : g ∈ gens) (hs : sympl v g = 1) : Reached gens base v := by
  have hss : sympl (v + g) g = 1 := by
    have : sympl (v + g) g = sympl v g + sympl g g := by
      simp only [sympl, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, hs]
    have : sympl g g = 0 := by
      simp only [sympl]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show (g i).1 * (g i).2 + (g i).2 * (g i).1 = 2 * ((g i).1 * (g i).2) by ring]
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    rw [this, add_zero]
  have := Reached.step _ _ h hg hss
  have hgg : g + g = 0 := by
    ext i <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.zero_apply, Prod.fst_zero,
      Prod.snd_zero] <;> exact CharTwo.add_self_eq_zero _
  rwa [add_assoc, hgg, add_zero] at this

/-- A numbering toward a root: every cell but the last has a neighbour `p i` numbered higher, and
the generators hold the local `Y`s and, on each edge `i — p i`, `Y_iX_{p i}` and `X_iY_{p i}`. -/
structure Order (gens : Set (Fin n → L)) where
  p : Fin n → Fin n
  up : ∀ i : Fin n, i.val + 1 < n → i < p i
  localY : ∀ i, Pi.single i lY ∈ gens
  edgeYX : ∀ i : Fin n, i.val + 1 < n → Pi.single i lY + Pi.single (p i) lX ∈ gens
  edgeXY : ∀ i : Fin n, i.val + 1 < n → Pi.single i lX + Pi.single (p i) lY ∈ gens

theorem pair_apply_left (k j : Fin n) (hkj : k ≠ j) (a b : L) :
    (Pi.single k a + Pi.single j b : Fin n → L) k = a := by
  simp [Pi.single_apply, hkj]

theorem pair_apply_right (k j : Fin n) (hkj : k ≠ j) (a b : L) :
    (Pi.single k a + Pi.single j b : Fin n → L) j = b := by
  simp [Pi.single_apply, Ne.symm hkj]

theorem pair_apply_other (k j i : Fin n) (hk : i ≠ k) (hj : i ≠ j) (a b : L) :
    (Pi.single k a + Pi.single j b : Fin n → L) i = 0 := by
  simp [Pi.single_apply, hk, hj]

theorem sympl_pair (v : Fin n → L) (k j : Fin n) (a b : L) :
    sympl v (Pi.single k a + Pi.single j b) =
      ((v k).1 * a.2 + (v k).2 * a.1) + ((v j).1 * b.2 + (v j).2 * b.1) := by
  rw [sympl_add_right, sympl_single, sympl_single]

theorem ypar_pair (k j : Fin n) (hkj : k ≠ j) (a b : L) :
    ypar (Pi.single k a + Pi.single j b : Fin n → L) = a.1 * a.2 + b.1 * b.2 := by
  simp only [ypar, Pi.add_apply]
  rw [Finset.sum_eq_add k j hkj]
  · simp [Pi.single_apply, hkj, Ne.symm hkj]
  · intro i _ hi; simp [Pi.single_apply, hi.1, hi.2]
  · simp
  · simp

/-- **Pushing a `Y` to the parent**: if cell `k` carries `Y`, some `v'` with no `Y` at `k`, equal
to `v` off `k` and `p k`, of the same parity, is joined to `v` by moves (`v` is reached when `v'`
is). -/
theorem push {gens : Set (Fin n → L)} (o : Order gens) {base : Set (Fin n → L)}
    (v : Fin n → L) (k : Fin n) (hk : k.val + 1 < n) (hY : v k = lY) :
    ∃ v' : Fin n → L, v' k ≠ lY ∧ (∀ i, i ≠ k → i ≠ o.p k → v' i = v i) ∧
      ypar v' = ypar v ∧ (Reached gens base v' → Reached gens base v) := by
  set j := o.p k
  have hkj : k ≠ j := ne_of_lt (o.up k hk)
  have gYX := o.edgeYX k hk
  have gXY := o.edgeXY k hk
  have gYj := o.localY j
  -- the four cases of the letter at the parent
  rcases hvj : v j with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · -- `Y I → Z Y` by `X_k Y_j`
    refine ⟨v + (Pi.single k lX + Pi.single j lY), ?_, ?_, ?_, ?_⟩
    · rw [Pi.add_apply, pair_apply_left k j hkj, hY]; decide
    · intro i hi1 hi2; rw [Pi.add_apply, pair_apply_other k j i hi1 hi2, add_zero]
    · rw [ypar_add, ypar_pair k j hkj, sympl_pair, hY, hvj]; simp only [lX, lY]; generalize ypar v = t; revert t; decide
    · intro h; exact back h gXY (by rw [sympl_pair, hY, hvj]; simp only [lX, lY]; decide)
  · -- `Y Z → I Y` by `Y_k X_j`
    refine ⟨v + (Pi.single k lY + Pi.single j lX), ?_, ?_, ?_, ?_⟩
    · rw [Pi.add_apply, pair_apply_left k j hkj, hY]; decide
    · intro i hi1 hi2; rw [Pi.add_apply, pair_apply_other k j i hi1 hi2, add_zero]
    · rw [ypar_add, ypar_pair k j hkj, sympl_pair, hY, hvj]; simp only [lX, lY]; generalize ypar v = t; revert t; decide
    · intro h; exact back h gYX (by rw [sympl_pair, hY, hvj]; simp only [lX, lY]; decide)
  · -- `Y X → Y Z` by `Y_j`, then `Y Z → I Y` by `Y_k X_j`
    set v1 := v + Pi.single j lY
    have h1k : v1 k = lY := by
      simp only [v1, Pi.add_apply, Pi.single_apply, hkj, ite_false, add_zero, hY]
    have h1j : v1 j = ((0 : ZMod 2), (1 : ZMod 2)) := by
      simp only [v1, Pi.add_apply, Pi.single_apply, ite_true, hvj, lY]; decide
    have hs1 : sympl v (Pi.single j lY) = 1 := by rw [sympl_single, hvj]; simp only [lY]; decide
    refine ⟨v1 + (Pi.single k lY + Pi.single j lX), ?_, ?_, ?_, ?_⟩
    · rw [Pi.add_apply, pair_apply_left k j hkj, h1k]; decide
    · intro i hi1 hi2
      rw [Pi.add_apply, pair_apply_other k j i hi1 hi2, add_zero]
      simp [v1, Pi.single_apply, hi2]
    · rw [ypar_add, ypar_pair k j hkj, sympl_pair, h1k, h1j, ypar_add, ypar_single, hs1]
      simp only [lX, lY]; generalize ypar v = t; revert t; decide
    · intro h
      exact back (back (v := v1) h gYX (by rw [sympl_pair, h1k, h1j]; simp only [lX, lY]; decide)) gYj hs1
  · -- `Y Y → I Z` by `Y_k X_j`
    refine ⟨v + (Pi.single k lY + Pi.single j lX), ?_, ?_, ?_, ?_⟩
    · rw [Pi.add_apply, pair_apply_left k j hkj, hY]; decide
    · intro i hi1 hi2; rw [Pi.add_apply, pair_apply_other k j i hi1 hi2, add_zero]
    · rw [ypar_add, ypar_pair k j hkj, sympl_pair, hY, hvj]; simp only [lX, lY]; generalize ypar v = t; revert t; decide
    · intro h; exact back h gYX (by rw [sympl_pair, hY, hvj]; simp only [lX, lY]; decide)

/-- **Every even-`Y` string is reached**, on any graph with a numbering toward a root. -/
theorem reaches_all {gens : Set (Fin n → L)} (o : Order gens) (v : Fin n → L)
    (hv : ypar v = 0) : Reached gens noY v := by
  -- `P k`: every even string with no `Y` below `k` is reached
  suffices H : ∀ d k, k + d + 1 = n → ∀ w : Fin n → L, ypar w = 0 →
      (∀ i : Fin n, i.val < k → w i ≠ lY) → Reached gens noY w by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact Reached.base _ (fun i => i.elim0)
    · exact H (n - 1) 0 (by omega) v hv (fun i hi => absurd hi (Nat.not_lt_zero _))
  intro d
  induction d with
  | zero =>
    intro k hk w hw hlow
    refine Reached.base _ fun i => ?_
    by_cases hi : i.val < k
    · exact hlow i hi
    · -- `i` is the last cell; parity forces no `Y` there
      intro hiY
      have hlast : i.val = k := by omega
      have : ypar w = 1 := by
        simp only [ypar]
        rw [Finset.sum_eq_single i]
        · rw [hiY]; rfl
        · intro j _ hj
          have hjk : j.val < k := by
            have : j.val ≠ i.val := fun h => hj (Fin.ext h)
            omega
          have := hlow j hjk
          rcases hwj : w j with ⟨a, b⟩
          rw [hwj] at this
          simp only [lY, ne_eq] at this
          fin_cases a <;> fin_cases b
          all_goals first | decide | exact absurd rfl this
        · simp
      rw [hw] at this; exact absurd this (by decide)
  | succ d ih =>
    intro k hk w hw hlow
    have hkn : k < n := by omega
    by_cases hkY : w ⟨k, hkn⟩ = lY
    · obtain ⟨w', h1, h2, h3, h4⟩ := push o (base := noY) w ⟨k, hkn⟩ (by simp; omega) hkY
      apply h4
      refine ih (k + 1) (by omega) w' (by rw [h3, hw]) fun i hi => ?_
      by_cases hik : i.val = k
      · have : i = ⟨k, hkn⟩ := Fin.ext hik
        rw [this]; exact h1
      · have hik' : i ≠ ⟨k, hkn⟩ := fun h => hik (by rw [h])
        have hip : i ≠ o.p ⟨k, hkn⟩ := by
          intro h
          have := o.up ⟨k, hkn⟩ (by simp; omega)
          rw [← h] at this
          have : k < i.val := this
          omega
        rw [h2 i hik' hip]; exact hlow i (by omega)
    · refine ih (k + 1) (by omega) w hw fun i hi => ?_
      by_cases hik : i.val = k
      · have : i = ⟨k, hkn⟩ := Fin.ext hik
        rw [this]; exact hkY
      · exact hlow i (by omega)

/-- **Exactly the even-`Y` strings** are reached, when every generator has an odd number of `Y`s
(as the local `Y`s and the edge generators do). -/
theorem reached_iff {gens : Set (Fin n → L)} (o : Order gens)
    (hodd : ∀ g ∈ gens, ypar g = 1) (v : Fin n → L) :
    Reached gens noY v ↔ ypar v = 0 :=
  ⟨reached_even hodd noY_even, reaches_all o v⟩

end ObeliskV6.Analysis.Substrate.EvenYGraph
