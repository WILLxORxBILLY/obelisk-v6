import Mathlib
import ObeliskV6.Analysis.V3.Canon.Swap
import ObeliskV6.Analysis.V3.Lenses.QubitChart

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/Folds.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Folds: what folding a density along the swap keeps, loses, and when a folded view closes

Nothing here is canon. Every statement is plain mathematics over `ℝ`, stated on the canon
library's own definitions where a canon object is involved (`Pt`, `swap`, `InEo`, `InIo`,
`InGamma0`, `Bloch`).

## Sources

Restated and re-proved from two modules of the old repository (main at commit `3a067ad6`):

* `/Users/will/Developer/obelisk/theory/proofs/lean/Obelisk/FoldClosure.lean`
  ("when a folded view predicts itself");
* `/Users/will/Developer/obelisk/theory/proofs/lean/Obelisk/FoldBridge.lean`
  ("a fold of amounts and the two by two tables: three obstructions").

Read for their mathematics only. The fold here is the canon one: the meridional swap
`Φ(r, θ, h) = (1 - h, θ, 1 - r)` of `canon/geometry.md` 6.5 (`Obelisk.swap`), which exchanges
`r` and `D = 1 - h` and pairs each point of `E°` with one point of `I°`. Folding a density means
treating a point and its partner as one. The density fold used here, `foldSum`, is the
symmetrisation along the swap: `μ P + μ (swap P)`, twice the swap-even part of `μ`. Off `Γ₀` it is
the combined amount of a point and its partner; on `Γ₀`, where the swap fixes each point, it is
`2 μ P` and counts the surface point twice. It is not the push-forward of `μ` to the quotient
`swapSetoid`, and no theorem here links `foldSum` to the folded points `swapFold`. The notes this
lines up with are `2031/bit-preserving-fold.md` (the unrestricted fold is many-to-one; restricted
to a two-state code it is one-to-one) and `2031/shannon-seams.md` section 8 (the folded address
sees only the sum of the two branch weights; different branch laws share the same sum).

## How objects are represented

* An amount on a pair is a pair of reals `(p, q)`: the amount at a point and at its partner.
* A density is a real function on points, `μ : Pt ℝ Θ → ℝ`. Its fold is
  `foldSum μ P = μ P + μ (swap P)` and its imbalance is `foldImb μ P = μ P - μ (swap P)`.
* The fold of points is the quotient of `Pt ℝ Θ` by "equal, or partners under the swap"
  (`swapSetoid`).
* A finite fold of amounts along any map `f : X → Y` of finite sets is the sum over fibres
  (`push`).
* A table is a two by two complex matrix. `blochTable s v` (no factor `1/2`) is the table with
  total part `s` and arrow `v`; it duplicates `stokesJ` / `rho` of `ObeliskV3M/StokesMatrix.lean`
  in a second normalisation: `stokesJ S0 S1 S2 S3` carries a factor `1/2`, so
  `blochTable s v` is twice `stokesJ s v.x v.y v.z`. That link is not proved here and that file
  is not imported. In detail, `blochTable s v` is the table with total part `s` and
  arrow the canon Bloch vector `v`: `[[s + z, x - i y], [x + i y, s - z]]`.
* A "system under test" is an arbitrary given map on states. The model imposes no law of change;
  nothing here chooses one.

## What is proved (plain words)

1. **The fold of a pair.** `(p, q) ↦ p + q` keeps the sum and loses the imbalance `p - q`; the
   pair is recovered from the two (`pair_recover`, `pair_eq_iff`). Swapping the two amounts does
   not change the fold (`foldPair_comm`). The one-bit statement: restricted to amounts that sit
   on one side only, the fold is exactly two-to-one, and the side (a `Bool`) together with the
   folded amount recovers the pair (`oneSided_fold`, `oneSided_injective`,
   `oneSided_fibre_eq`); with the side known, the fold is one-to-one
   (`foldPair_injective_of_side`). The branch fraction `p / (p + q)` lies in `[0, 1]` and with
   the sum recovers the pair (`branch_fraction_bounds`, `pair_of_sum_fraction`).
2. **The fold of a density along the swap.** The fold is the same at a point and its partner;
   the imbalance changes sign; on the interface `Γ₀` the imbalance is zero; the density is
   recovered from fold and imbalance (`foldSum_swap`, `foldImb_swap`, `foldImb_Gamma0`,
   `density_recover`). Summed over any finite set of `E°` points the fold keeps the total of
   that set and its mirror image (`foldSum_total`). The densities the fold cannot see are exactly
   the swap-odd ones (`foldSum_eq_zero_iff`).
3. **When a folded view closes (any system under test).** For any map `f` on states and any
   onto view `π`, there is a map `g` on the view with `π ∘ f = g ∘ π` exactly when `f` sends
   states the view identifies to states the view identifies (`projectable_iff`); `g` is then
   unique (`projectable_unique`). On the swap fold of points this reads: `f` passes to the fold
   exactly when it sends partners to equal-or-partner points (`swapFold_closes_iff`). Linear
   version: a linear `F` closes on an onto linear view exactly when it keeps the view's kernel
   (`closure_iff`, `closure_unique`), and on the density fold exactly when it sends swap-odd
   densities to swap-odd densities (`foldSum_closure_iff`).
4. **Three obstructions (FoldBridge).**
   * A. A rule from densities on a finite set to square tables that respects sums and scalings,
     sends non-negative densities to positive semidefinite tables, and has the density on the
     diagonal, gives a diagonal table for every density (`no_coherence`).
   * B. Reading a density as `∑ μ x • K x` is a function of the finite fold along `f` exactly
     when `K` is equal on each fibre of `f` (`reading_factors_iff`).
   * C. Averaging a table with its transpose keeps trace, positivity and is idempotent, drops
     exactly the arrow's `y` component (`transposeAvg_blochTable`), but fails the two-copy test
     (`transposeAvg_not_twoPositive`). Complete positivity is not defined here. More generally a map scaling the arrow by `l1, l2, l3`
     that passes the two-copy test has `|l1 + l2| ≤ 1 + l3` and `|l1 - l2| ≤ 1 - l3`
     (`blochDiag_bounds`), so dropping `y` forces `|l1| + |l3| ≤ 1` (`blur_bound`).

## What is not covered

* Any entropy statement in bits. The one-bit claim is proved as the two-to-one count above, not
  as a Shannon entropy; the `h₂(2/3)` and conditional entropy figures of `shannon-seams.md`
  section 8 are not proved here.
* FoldClosure F2 (`closure_pow`, closure for every number of steps) and F3 as a family indexed by
  time: they read the map as a law iterated in steps, which is a law of change. Left out.
* FoldClosure F6 (the column fold `Θ × Wd → Θ`, the depth-independent law, the shear): it rests
  on a chosen law and an old column encoding, not on the canon swap. Left out.
* FoldBridge's `stokesJ` encoding from the old `StokesCone` module: replaced by `blochTable`
  over the canon `Bloch`. The converse of `blochDiag_bounds` (the inequalities suffice for
  complete positivity) is not proved, as in the source.
* Anything continuous: densities with respect to a volume measure, the volume factor
  `(1 - h)/r`, the log-odds identity of `shannon-seams.md` section 8. Only pointwise and finite
  sums are treated.
* No reading of any map here as a law, reply or flow of the theory.
-/

namespace ObeliskV3M.Folds

open ObeliskV3 Finset Matrix
open scoped ComplexOrder

noncomputable section

/-! ## 1. The fold of a pair of amounts -/

section Pair

/-- The fold of a pair: the combined amount. -/
def foldPair (x : ℝ × ℝ) : ℝ := x.1 + x.2

/-- What the fold loses: the imbalance between the two sides. -/
def imbalance (x : ℝ × ℝ) : ℝ := x.1 - x.2

/-- Swapping the two amounts does not change the fold, and changes the sign of the imbalance. -/
theorem foldPair_comm (x : ℝ × ℝ) :
    foldPair x.swap = foldPair x ∧ imbalance x.swap = - imbalance x := by
  simp only [foldPair, imbalance, Prod.fst_swap, Prod.snd_swap]; constructor <;> ring

/-- The pair is recovered from the sum together with the imbalance. -/
theorem pair_recover (x : ℝ × ℝ) :
    x = ((foldPair x + imbalance x) / 2, (foldPair x - imbalance x) / 2) := by
  ext <;> simp only [foldPair, imbalance] <;> ring

/-- Two pairs are equal exactly when they have the same fold and the same imbalance. -/
theorem pair_eq_iff (x y : ℝ × ℝ) :
    x = y ↔ foldPair x = foldPair y ∧ imbalance x = imbalance y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [pair_recover x, pair_recover y, h1, h2]

/-- The amount `m` placed on one side only: on the first side when `b` is `true`, on the
second when `false`. -/
def oneSided (b : Bool) (m : ℝ) : ℝ × ℝ := if b then (m, 0) else (0, m)

/-- A one-sided amount folds to itself, whichever side it sits on. -/
theorem oneSided_fold (b : Bool) (m : ℝ) : foldPair (oneSided b m) = m := by
  cases b <;> simp [oneSided, foldPair]

/-- **One bit.** For a non-zero amount, the side together with the amount is recovered from the
one-sided pair: `(b, m) ↦ oneSided b m` is one-to-one on non-zero amounts. -/
theorem oneSided_injective {b b' : Bool} {m m' : ℝ} (hm : m ≠ 0)
    (h : oneSided b m = oneSided b' m') : b = b' ∧ m = m' := by
  cases b <;> cases b' <;> simp_all [oneSided, Prod.ext_iff, eq_comm]

/-- **One bit.** Among one-sided pairs, the pairs that fold to `m ≠ 0` are exactly two,
`(m, 0)` and `(0, m)`, and they differ. So the fold is two-to-one there, and what it loses is
the side. -/
theorem oneSided_fibre_eq {m : ℝ} (hm : m ≠ 0) :
    {x : ℝ × ℝ | (∃ b n, x = oneSided b n) ∧ foldPair x = m} = {(m, 0), (0, m)} ∧
      ((m, 0) : ℝ × ℝ) ≠ (0, m) := by
  refine ⟨?_, fun h => hm (Prod.ext_iff.1 h).1⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨b, n, rfl⟩, hx⟩
    rw [oneSided_fold] at hx
    subst hx
    cases b
    · right; rfl
    · left; rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨true, m, rfl⟩, by simp [foldPair]⟩
    · exact ⟨⟨false, m, rfl⟩, by simp [foldPair]⟩

/-- With the side known, the fold is one-to-one: two one-sided pairs on the same side with the
same fold are equal. -/
theorem foldPair_injective_of_side (b : Bool) {m m' : ℝ}
    (h : foldPair (oneSided b m) = foldPair (oneSided b m')) : oneSided b m = oneSided b m' := by
  rw [oneSided_fold, oneSided_fold] at h; rw [h]

/-- For non-negative amounts with positive sum, the branch fraction `p / (p + q)` is in
`[0, 1]`. -/
theorem branch_fraction_bounds {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p + q) :
    0 ≤ p / (p + q) ∧ p / (p + q) ≤ 1 :=
  ⟨div_nonneg hp hs.le, (div_le_one hs).2 (by linarith)⟩

/-- The pair is recovered from its sum and its branch fraction, when the sum is not zero. -/
theorem pair_of_sum_fraction {p q : ℝ} (hs : p + q ≠ 0) :
    p = (p + q) * (p / (p + q)) ∧ q = (p + q) * (1 - p / (p + q)) := by
  refine ⟨by field_simp, ?_⟩
  field_simp
  ring

end Pair

/-! ## 2. The fold of a density along the canon swap -/

section Density

variable {Θ : Type}

/-- The symmetrised density along the swap: the amount at a point plus the amount at its swap
partner (twice the swap-even part). On `Γ₀` this is `2 μ P`, see `foldImb_Gamma0`. -/
def foldSum (μ : Pt ℝ Θ → ℝ) (P : Pt ℝ Θ) : ℝ := μ P + μ (swap P)

/-- What the fold of a density loses: the imbalance between a point and its partner. -/
def foldImb (μ : Pt ℝ Θ → ℝ) (P : Pt ℝ Θ) : ℝ := μ P - μ (swap P)

/-- The fold is the same at a point and at its partner. -/
theorem foldSum_swap (μ : Pt ℝ Θ → ℝ) (P : Pt ℝ Θ) : foldSum μ (swap P) = foldSum μ P := by
  simp only [foldSum, swap_swap]; ring

/-- The imbalance changes sign from a point to its partner. -/
theorem foldImb_swap (μ : Pt ℝ Θ → ℝ) (P : Pt ℝ Θ) : foldImb μ (swap P) = - foldImb μ P := by
  simp only [foldImb, swap_swap]; ring

/-- On the interface `Γ₀`, where the swap fixes each point, the imbalance is zero and the fold
is twice the amount. -/
theorem foldImb_Gamma0 (μ : Pt ℝ Θ → ℝ) {P : Pt ℝ Θ} (hP : InGamma0 P) :
    foldImb μ P = 0 ∧ foldSum μ P = 2 * μ P := by
  simp only [foldImb, foldSum, swap_fixes_Gamma0 P hP]; constructor <;> ring

/-- The density is recovered from its fold together with its imbalance, at the point and at its
partner. -/
theorem density_recover (μ : Pt ℝ Θ → ℝ) (P : Pt ℝ Θ) :
    μ P = (foldSum μ P + foldImb μ P) / 2 ∧ μ (swap P) = (foldSum μ P - foldImb μ P) / 2 := by
  simp only [foldSum, foldImb]; constructor <;> ring

/-- **The fold keeps the total.** For a finite set `S` of points of `E°`, the folded amounts over
`S` add up to the total amount on `S` together with its mirror image `swap '' S` (which lies in
`I°` and does not meet `S`). -/
theorem foldSum_total [DecidableEq (Pt ℝ Θ)] (μ : Pt ℝ Θ → ℝ) (S : Finset (Pt ℝ Θ))
    (hS : ∀ P ∈ S, InEo P) :
    ∑ P ∈ S, foldSum μ P = ∑ P ∈ S ∪ S.image swap, μ P := by
  classical
  have hdisj : Disjoint S (S.image swap) := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP'
    exact (domains_disjoint (swap Q)).1 ⟨hS _ hP, swap_maps_Eo_to_Io Q (hS Q hQ)⟩
  rw [Finset.sum_union hdisj, Finset.sum_image (fun P _ Q _ h => swap_injective P Q h)]
  simp only [foldSum, Finset.sum_add_distrib]

/-- The fold as a linear map on densities. -/
def foldSumL : (Pt ℝ Θ → ℝ) →ₗ[ℝ] (Pt ℝ Θ → ℝ) where
  toFun := foldSum
  map_add' μ ν := by funext P; simp only [foldSum, Pi.add_apply]; ring
  map_smul' c μ := by funext P; simp only [foldSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem foldSumL_apply (μ : Pt ℝ Θ → ℝ) : foldSumL μ = foldSum μ := rfl

/-- **What the fold cannot see.** A density has zero fold exactly when it is swap-odd:
`μ (swap P) = - μ P` at every point. -/
theorem foldSum_eq_zero_iff (μ : Pt ℝ Θ → ℝ) :
    foldSum μ = 0 ↔ ∀ P, μ (swap P) = - μ P := by
  rw [funext_iff]
  refine forall_congr' fun P => ?_
  simp only [foldSum, Pi.zero_apply]
  constructor <;> intro h <;> linarith

end Density

/-! ## 3. When a folded view closes, for any system under test -/

section Closure

/-- **A folded view closes exactly when the map respects its fibres.** Let `f` be any map on
states, read as any system under test (the model imposes no law of change and none is chosen
here), and `π` an onto view. There is a map `g` on the view with `π ∘ f = g ∘ π` exactly when
any two states the view identifies are sent to states the view identifies. -/
theorem projectable_iff {S T : Type*} (π : S → T) (hπ : Function.Surjective π) (f : S → S) :
    (∃ g : T → T, ∀ x, π (f x) = g (π x)) ↔ ∀ x y, π x = π y → π (f x) = π (f y) := by
  constructor
  · rintro ⟨g, hg⟩ x y hxy
    rw [hg, hg, hxy]
  · intro h
    refine ⟨fun t => π (f (Function.surjInv hπ t)), fun x => ?_⟩
    exact h x _ (Function.surjInv_eq hπ (π x)).symm

/-- The map on the view, when it exists, is unique. -/
theorem projectable_unique {S T : Type*} {π : S → T} (hπ : Function.Surjective π) {f : S → S}
    {g g' : T → T} (hg : ∀ x, π (f x) = g (π x)) (hg' : ∀ x, π (f x) = g' (π x)) : g = g' := by
  funext t
  obtain ⟨x, rfl⟩ := hπ t
  rw [← hg, ← hg']

variable {Θ : Type}

/-- The relation "equal, or partners under the swap", on points. -/
def swapSetoid : Setoid (Pt ℝ Θ) where
  r P Q := Q = P ∨ Q = swap P
  iseqv := by
    refine ⟨fun P => Or.inl rfl, ?_, ?_⟩
    · rintro P Q (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (swap_swap P).symm
    · rintro P Q R (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (swap_swap P)

/-- The fold of points: a point and its partner become one. -/
def swapFold (P : Pt ℝ Θ) : Quotient (swapSetoid (Θ := Θ)) := Quotient.mk _ P

/-- **The swap fold closes exactly when partners go to partners.** For any map `f` on points
(any system under test; no law of change is chosen), there is a map `g` on the folded points
with `swapFold ∘ f = g ∘ swapFold` exactly when, for every point `P`, the images of `P` and of
its partner are equal or partners. -/
theorem swapFold_closes_iff (f : Pt ℝ Θ → Pt ℝ Θ) :
    (∃ g : Quotient (swapSetoid (Θ := Θ)) → Quotient (swapSetoid (Θ := Θ)),
        ∀ P, swapFold (f P) = g (swapFold P)) ↔
      ∀ P, f (swap P) = f P ∨ f (swap P) = swap (f P) := by
  rw [projectable_iff swapFold Quotient.mk_surjective f]
  constructor
  · intro h P
    exact Quotient.exact (h P (swap P) (Quotient.sound (Or.inr rfl)))
  · intro h P Q hPQ
    rcases Quotient.exact hPQ with rfl | rfl
    · rfl
    · exact Quotient.sound (h P)

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **Linear version.** A linear map `F` (any system under test) closes on an onto linear view
`Pv`, meaning there is a linear `G` with `Pv ∘ F = G ∘ Pv`, exactly when `F` sends the view's
kernel into the view's kernel. -/
theorem closure_iff (Pv : V →ₗ[R] W) (hP : Function.Surjective Pv) (F : V →ₗ[R] V) :
    (∃ G : W →ₗ[R] W, Pv ∘ₗ F = G ∘ₗ Pv) ↔ ∀ x, Pv x = 0 → Pv (F x) = 0 := by
  constructor
  · rintro ⟨G, h⟩ x hx
    have := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply] at this
    rw [this, hx, map_zero]
  · intro hk
    have hPg : ∀ w, Pv (Function.surjInv hP w) = w := Function.surjInv_eq hP
    have key : ∀ x y, Pv x = Pv y → Pv (F x) = Pv (F y) := by
      intro x y hxy
      have := hk (x - y) (by rw [map_sub, hxy, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero] at this
    let G : W →ₗ[R] W :=
      { toFun := fun w => Pv (F (Function.surjInv hP w))
        map_add' := fun w w' => by
          have := key (Function.surjInv hP (w + w'))
            (Function.surjInv hP w + Function.surjInv hP w') (by rw [map_add, hPg, hPg, hPg])
          simp only [this, map_add]
        map_smul' := fun c w => by
          have := key (Function.surjInv hP (c • w)) (c • Function.surjInv hP w)
            (by rw [map_smul, hPg, hPg])
          simp only [this, map_smul, RingHom.id_apply] }
    refine ⟨G, ?_⟩
    ext x
    simp only [G, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact key x (Function.surjInv hP (Pv x)) (by rw [hPg])

/-- The linear map on the view, when it exists, is unique. -/
theorem closure_unique {Pv : V →ₗ[R] W} (hP : Function.Surjective Pv) {F : V →ₗ[R] V}
    {G G' : W →ₗ[R] W} (h : Pv ∘ₗ F = G ∘ₗ Pv) (h' : Pv ∘ₗ F = G' ∘ₗ Pv) : G = G' := by
  ext w
  obtain ⟨x, rfl⟩ := hP w
  have := LinearMap.congr_fun (h.symm.trans h') x
  simpa using this

/-- **The density fold closes exactly when swap-odd stays swap-odd.** For any linear map `F` on
densities (any system under test; no law of change is chosen), there is a linear `G` with
`foldSum ∘ F = G ∘ foldSum` exactly when `F` sends every swap-odd density to a swap-odd
density. -/
theorem foldSum_closure_iff (F : (Pt ℝ Θ → ℝ) →ₗ[ℝ] (Pt ℝ Θ → ℝ)) :
    (∃ G : (Pt ℝ Θ → ℝ) →ₗ[ℝ] (Pt ℝ Θ → ℝ), foldSumL ∘ₗ F = G ∘ₗ foldSumL) ↔
      ∀ μ : Pt ℝ Θ → ℝ, (∀ P, μ (swap P) = - μ P) → ∀ P, F μ (swap P) = - F μ P := by
  constructor
  · rintro ⟨G, h⟩ μ hμ
    rw [← foldSum_eq_zero_iff]
    have := LinearMap.congr_fun h μ
    simp only [LinearMap.comp_apply, foldSumL_apply] at this
    rw [this, (foldSum_eq_zero_iff μ).2 hμ, map_zero]
  · intro hF
    refine ⟨foldSumL ∘ₗ F ∘ₗ ((1 / 2 : ℝ) • LinearMap.id), ?_⟩
    ext μ P
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    -- `(1/2) • foldSum μ - μ` is swap-odd, so `F` of it has zero fold.
    have hodd : ∀ Q, ((1 / 2 : ℝ) • foldSum μ - μ) (swap Q) = - ((1 / 2 : ℝ) • foldSum μ - μ) Q := by
      intro Q
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, foldSum, swap_swap]; ring
    have hz := (foldSum_eq_zero_iff _).2 (hF _ hodd)
    have hz' := congrFun hz P
    rw [map_sub] at hz'
    simp only [foldSum, Pi.sub_apply, Pi.zero_apply] at hz'
    simp only [foldSumL_apply, foldSum]
    linarith

end Closure

/-! ## 4. Three obstructions -/

/-! ### A. No off-diagonal part from a density -/

section ObstructionA

/-- A positive semidefinite table with a zero on its diagonal has zeros along that row. -/
theorem row_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {i : ι} (hi : A i i = 0) (j : ι) : A i j = 0 := by
  have hB : (A.submatrix ![i, j] ![i, j]).PosSemidef := hA.submatrix _
  have hdet := hB.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hji : A j i = star (A i j) := (hA.1.apply j i).symm
  rw [hi, hji, zero_mul, zero_sub] at hdet
  have hn : A i j * star (A i j) = ((Complex.normSq (A i j) : ℝ) : ℂ) := Complex.mul_conj _
  rw [hn, ← Complex.ofReal_neg, Complex.zero_le_real] at hdet
  have h0 : Complex.normSq (A i j) = 0 := le_antisymm (by linarith) (Complex.normSq_nonneg _)
  exact Complex.normSq_eq_zero.1 h0

/-- **Obstruction A.** A rule `M` from densities on a finite set to square complex tables that
respects sums and scalings, sends every non-negative density to a positive semidefinite table,
and puts the density on the diagonal, gives the diagonal table of the density for every density.
An off-diagonal part is never such a function of the amounts. -/
theorem no_coherence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℂ)
    (hpos : ∀ ρ : ι → ℝ, (∀ i, 0 ≤ ρ i) → (M ρ).PosSemidef)
    (hdiag : ∀ (ρ : ι → ℝ) (i : ι), M ρ i i = (ρ i : ℂ)) (ρ : ι → ℝ) :
    M ρ = Matrix.diagonal fun i => (ρ i : ℂ) := by
  have hbasis : ∀ k i j, i ≠ j → M (Pi.single k (1 : ℝ)) i j = 0 := by
    intro k i j hij
    have hk : (M (Pi.single k (1 : ℝ))).PosSemidef :=
      hpos _ (fun l => by by_cases h : l = k <;> simp [h])
    by_cases hik : i = k
    · have hjk : j ≠ k := fun h => hij (hik.trans h.symm)
      have hjj : M (Pi.single k (1 : ℝ)) j j = 0 := by
        rw [hdiag]; simp [hjk]
      have hz := row_zero_of_diag_zero hk hjj i
      have h2 := hk.1.apply i j
      rw [← h2, hz, star_zero]
    · have hii : M (Pi.single k (1 : ℝ)) i i = 0 := by
        rw [hdiag]; simp [hik]
      exact row_zero_of_diag_zero hk hii j
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hdiag, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hρ : ρ = ∑ k, ρ k • (Pi.single k (1 : ℝ) : ι → ℝ) := by
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hρ, map_sum]
    simp only [map_smul]
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.smul_apply, hbasis k i j hij, smul_zero]

end ObstructionA

/-! ### B. When a reading is a function of the folded density -/

section ObstructionB

variable {X Y : Type*} [Fintype X] [DecidableEq Y]

/-- The finite fold of a density `μ` on `X` along `f : X → Y`: the amount at `y` is the sum of
`μ` over the fibre of `y`. -/
def push (f : X → Y) (μ : X → ℝ) : Y → ℝ := fun y => ∑ x ∈ univ.filter (fun x => f x = y), μ x

/-- The finite fold keeps the total amount, for every density. -/
theorem push_total [Fintype Y] (f : X → Y) (μ : X → ℝ) : ∑ y, push f μ y = ∑ x, μ x :=
  Finset.sum_fiberwise univ f μ

/-- **Obstruction B.** Attach a table `K x` to each place and read a density as
`∑ x, μ x • K x`. That reading is a function of the folded density `push f μ`, through some
tables `Kt` on `Y`, exactly when `K` takes the same value at any two places with the same image
under `f`. -/
theorem reading_factors_iff [Fintype Y] [DecidableEq X] {f : X → Y}
    (hf : Function.Surjective f) (K : X → Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ Kt : Y → Matrix (Fin 2) (Fin 2) ℂ,
        ∀ ρ : X → ℝ, ∑ x, (ρ x : ℂ) • K x = ∑ y, ((push f ρ y : ℝ) : ℂ) • Kt y)
      ↔ ∀ x x', f x = f x' → K x = K x' := by
  constructor
  · rintro ⟨Kt, h⟩ x x' hxx'
    have key : ∀ x, K x = Kt (f x) := by
      intro x
      have hx := h (Pi.single x (1 : ℝ))
      have hl : ∑ x', ((Pi.single x (1 : ℝ) : X → ℝ) x' : ℂ) • K x' = K x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [hb]
        · intro hx'; exact absurd (Finset.mem_univ x) hx'
      have hp : ∀ y, push f (Pi.single x (1 : ℝ)) y = if f x = y then 1 else 0 := by
        intro y
        unfold push
        rw [Finset.sum_filter, Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [hb]
        · intro hx'; exact absurd (Finset.mem_univ x) hx'
      have hr : ∑ y, ((push f (Pi.single x (1 : ℝ)) y : ℝ) : ℂ) • Kt y = Kt (f x) := by
        rw [Finset.sum_eq_single (f x)]
        · rw [hp]; simp
        · intro b _ hb; rw [hp]; simp [Ne.symm hb]
        · intro hx'; exact absurd (Finset.mem_univ (f x)) hx'
      rw [hl, hr] at hx
      exact hx
    rw [key x, key x', hxx']
  · intro hK
    refine ⟨fun y => K (Function.surjInv hf y), fun ρ => ?_⟩
    have hKs : ∀ x, K (Function.surjInv hf (f x)) = K x :=
      fun x => hK _ _ (Function.surjInv_eq hf (f x))
    rw [← Finset.sum_fiberwise Finset.univ f (fun x => (ρ x : ℂ) • K x)]
    apply Finset.sum_congr rfl
    intro y _
    unfold push
    rw [Complex.ofReal_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← (Finset.mem_filter.1 hx).2]
    simp only [hKs]

end ObstructionB

/-! ### C. The table fold that drops one arrow component fails the two-copy test -/

section ObstructionC

/-- The table with total part `s` and arrow the canon Bloch vector `v`:
`[[s + z, x - i y], [x + i y, s - z]]`. -/
def blochTable (s : ℝ) (v : Bloch ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s + v.z : ℂ), v.x - v.y * Complex.I; v.x + v.y * Complex.I, (s - v.z : ℂ)]

/-- The map on two by two tables that keeps the total part and scales the arrow's three
components by `l1`, `l2`, `l3`. -/
def blochDiag (l1 l2 l3 : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(A 0 0 + A 1 1) / 2 + l3 * ((A 0 0 - A 1 1) / 2),
     l1 * ((A 0 1 + A 1 0) / 2) + l2 * ((A 0 1 - A 1 0) / 2);
     l1 * ((A 0 1 + A 1 0) / 2) - l2 * ((A 0 1 - A 1 0) / 2),
     (A 0 0 + A 1 1) / 2 - l3 * ((A 0 0 - A 1 1) / 2)]

/-- On the table of `(s, v)`, `blochDiag l1 l2 l3` gives the table of
`(s, (l1 x, l2 y, l3 z))`. -/
theorem blochDiag_blochTable (l1 l2 l3 s : ℝ) (v : Bloch ℝ) :
    blochDiag l1 l2 l3 (blochTable s v) = blochTable s ⟨l1 * v.x, l2 * v.y, l3 * v.z⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochDiag, blochTable] <;> ring

/-- The average of a table with its transpose. -/
def transposeAvg (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (A + Aᵀ)

theorem transposeAvg_eq (A : Matrix (Fin 2) (Fin 2) ℂ) : transposeAvg A = blochDiag 1 0 1 A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transposeAvg, blochDiag, Matrix.transpose_apply] <;> ring

/-- Averaging with the transpose drops exactly the arrow's `y` component. -/
theorem transposeAvg_blochTable (s : ℝ) (v : Bloch ℝ) :
    transposeAvg (blochTable s v) = blochTable s ⟨v.x, 0, v.z⟩ := by
  rw [transposeAvg_eq, blochDiag_blochTable]; simp

/-- Averaging with the transpose keeps the trace, keeps positive semidefiniteness, and applied
twice equals applied once. -/
theorem transposeAvg_props (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (transposeAvg A).trace = A.trace ∧ transposeAvg (transposeAvg A) = transposeAvg A ∧
      (A.PosSemidef → (transposeAvg A).PosSemidef) := by
  refine ⟨?_, ?_, fun hA => ?_⟩
  · simp [transposeAvg, Matrix.trace_fin_two]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [transposeAvg, Matrix.transpose_apply] <;> ring
  · unfold transposeAvg
    have h2 : (0 : ℂ) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.zero_le_real.2 (by norm_num)
    exact (hA.add hA.transpose).smul h2

/-- The two-copy test (two-positivity): applied to each block of a positive semidefinite two by
two block matrix, the map gives a positive semidefinite block matrix. (Background, not stated or
proved here: every completely positive map passes it; complete positivity is not defined in
this file.) -/
def TwoPositive (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ A B C E : Matrix (Fin 2) (Fin 2) ℂ, (Matrix.fromBlocks A B C E).PosSemidef →
    (Matrix.fromBlocks (Φ A) (Φ B) (Φ C) (Φ E)).PosSemidef

/-- The four tables with a single entry one. -/
def E00 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
def E01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def E10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
def E11 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

theorem omega_form (x : Fin 2 ⊕ Fin 2 → ℂ) :
    star x ⬝ᵥ (Matrix.fromBlocks E00 E01 E10 E11 *ᵥ x)
      = ((Complex.normSq (x (Sum.inl 0) + x (Sum.inr 1)) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks,
      E00, E01, E10, E11, Complex.normSq_apply] <;> ring

/-- The block matrix of the four unit tables is positive semidefinite. -/
theorem omega_posSemidef : (Matrix.fromBlocks E00 E01 E10 E11).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks, E00, E01, E10, E11, Matrix.conjTranspose_apply]
  · rw [omega_form, Complex.zero_le_real]
    exact Complex.normSq_nonneg _

theorem image_form (l1 l2 l3 a b c d : ℝ) :
    star (Sum.elim ![(a : ℂ), (b : ℂ)] ![(c : ℂ), (d : ℂ)]) ⬝ᵥ
        (Matrix.fromBlocks (blochDiag l1 l2 l3 E00) (blochDiag l1 l2 l3 E01)
            (blochDiag l1 l2 l3 E10) (blochDiag l1 l2 l3 E11) *ᵥ
          Sum.elim ![(a : ℂ), (b : ℂ)] ![(c : ℂ), (d : ℂ)])
      = (((1 + l3) / 2 * (a ^ 2 + d ^ 2) + (1 - l3) / 2 * (b ^ 2 + c ^ 2)
            + (l1 + l2) * a * d + (l1 - l2) * b * c : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks,
      blochDiag, E00, E01, E10, E11, pow_two]
  ring

/-- **The two-copy bounds.** A map that keeps the total part, scales the arrow's components by
`l1, l2, l3`, and passes the two-copy test has `|l1 + l2| ≤ 1 + l3` and `|l1 - l2| ≤ 1 - l3`. -/
theorem blochDiag_bounds {l1 l2 l3 : ℝ} (h : TwoPositive (blochDiag l1 l2 l3)) :
    |l1 + l2| ≤ 1 + l3 ∧ |l1 - l2| ≤ 1 - l3 := by
  have hC := (posSemidef_iff_dotProduct_mulVec.1 (h E00 E01 E10 E11 omega_posSemidef)).2
  have h1 := hC (Sum.elim ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)])
  have h2 := hC (Sum.elim ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] ![((0 : ℝ) : ℂ), ((-1 : ℝ) : ℂ)])
  have h3 := hC (Sum.elim ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)])
  have h4 := hC (Sum.elim ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] ![((-1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)])
  rw [image_form, Complex.zero_le_real] at h1 h2 h3 h4
  constructor
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    constructor <;> nlinarith

/-- **Dropping one component blurs the other two.** If the `y` component is dropped (`l2 = 0`)
and the map passes the two-copy test, the other two scalings obey `|l1| + |l3| ≤ 1`: they cannot
both be kept whole. -/
theorem blur_bound {l1 l3 : ℝ} (h : TwoPositive (blochDiag l1 0 l3)) : |l1| + |l3| ≤ 1 := by
  obtain ⟨h1, h2⟩ := blochDiag_bounds h
  rw [add_zero] at h1
  rw [sub_zero] at h2
  rcases abs_cases l3 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

/-- **Obstruction C.** Averaging with the transpose, which drops exactly the `y` component, fails
the two-copy test. (Background, not stated or proved here: so it is not completely positive.) -/
theorem transposeAvg_not_twoPositive : ¬ TwoPositive transposeAvg := by
  intro h
  have h' : TwoPositive (blochDiag 1 0 1) := by
    intro A B C E hABCE
    have := h A B C E hABCE
    rwa [transposeAvg_eq, transposeAvg_eq, transposeAvg_eq, transposeAvg_eq] at this
  have := blur_bound h'
  norm_num at this

end ObstructionC

end

end ObeliskV3M.Folds

#print axioms ObeliskV3M.Folds.oneSided_fibre_eq
#print axioms ObeliskV3M.Folds.foldSum_total
#print axioms ObeliskV3M.Folds.projectable_iff
#print axioms ObeliskV3M.Folds.swapFold_closes_iff
#print axioms ObeliskV3M.Folds.foldSum_closure_iff
#print axioms ObeliskV3M.Folds.no_coherence
#print axioms ObeliskV3M.Folds.reading_factors_iff
#print axioms ObeliskV3M.Folds.transposeAvg_not_twoPositive
