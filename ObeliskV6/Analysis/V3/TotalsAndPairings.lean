/-
Totals and pairings: what the surface sees of a table of pairs, and of a density on cells.

Sources. The mathematics is restated from three modules of the old repository (its `main` was at
commit 3a067ad6), read for the mathematics only:

* `obelisk/theory/proofs/lean/Obelisk/RectangleSplit.lean` (sums on the surface, products in
  the bulk: the rectangle), sections 0, 4 and 5;
* `obelisk/theory/proofs/lean/Obelisk/HiddenInformation.lean` (out and back as a projection),
  the Gibbs inequality and shared information on a full rectangle;
* `obelisk/theory/proofs/lean/Obelisk/OutAndBack.lean` (out and back as a product), statements
  1, 3 and 4 on a full rectangle.

The meaning comes from `canon/fields.md` 3.1 to 3.3 and `Obelisk/Fields.lean`: an outside cell at
angle `θ` is the same information as its ordered pair of surface heights `(a, b)` (`ofPair`,
`pairA`, `pairB`, `pair_ofPair`), with `d = a - b` (`departure_eq_a_sub_b`), and its radial and
vertical setpoints lie on the surface at heights `a` and `b` (`setpoints_on_gamma0`).

How the objects are represented. Two kinds of table appear, and they are kept apart.

* A full table of pairs. `ι` and `κ` are finite index sets for the two surface heights: a row
  `i : ι` is a height `a`, a column `j : κ` a height `b`. A full table `T : ι → κ → ℝ` gives a
  value to every pair `(i, j)`. In the canon (fields 3.1, 3.2) a pair is a cell only when
  `0 ≤ b ≤ a < 1`; with height labels `hA`, `hB`, the point `cell hA hB θ i j = ofPair (hA i)
  (hB j) θ` is a cell exactly when `InPairRange (hA i) (hB j)` (`cell_inCellDomain_iff`), so a
  full table is a density on cells only when every column height is at most every row height
  (`all_cells_iff`). Sections 1 to 5 below are results about full tables of pairs; they are not
  counts or statements for cells in general.
* The triangle of cells. `n` shared heights label both rows and columns; the cells are the pairs
  `(i, j)` with `j ≤ i`, the `n (n + 1) / 2` elements of `TriCell n`, the diagonal included. A
  density on cells is `T : TriCell n → ℝ`. This is the case the canon has.

Row totals `rowTot T i = Σ_j T i j` and column totals `colTot T j = Σ_i T i j` are what lands on
the surface through the radial and through the vertical setpoints, kept as two separate readings.
`mass T` is the total. A product is `prod a b = fun x y => a x * b y`. The independent pairing
`indep T x y = rowTot T x * colTot T y / mass T` is a full table (at mass zero, Lean's `x / 0 = 0`
makes it the zero table); in general it puts mass on pairs that are not cells. A square is
`square i i' j j'`, the full table `+1, -1, -1, +1` at `(i, j), (i, j'), (i', j), (i', j')` and
zero elsewhere.

What is proved.

1. Full tables. The totals map is linear; its kernel is the span of the squares
   (`ker_totals_eq_span_squares`). For nonempty `ι`, `κ` of sizes `m`, `n`: the hidden
   directions of full tables have dimension `(m - 1)(n - 1)` (`finrank_ker_totals`), the totals
   have rank `m + n - 1` (`finrank_range_totals`), the totals that occur are the pairs of profiles
   with equal sums (`range_totals`), and the totals determine a full table exactly when one side
   has at most one element (`totals_injective_iff`).
2. Full tables. For totals with equal nonzero sum exactly one product has them
   (`existsUnique_product`); for totals of sum one it is `r ⊗ c`, and it is non-negative when
   they are (`prod_unique_of_unit_totals`); at mass one `indep T = rowTot T ⊗ colTot T`
   (`indep_eq_prod_of_mass_one`).
3. Full tables. At nonzero mass a table is its independent pairing plus a remainder with all
   totals zero (`split`, `remainder_zeroTotals`), uniquely (`split_unique`); the remainder is zero
   exactly on products (`remainder_eq_zero_iff`) and is a combination of squares
   (`remainder_mem_span_squares`).
4. Full tables. Out and back (`outBack = indep`) is idempotent (`outBack_outBack`; at mass zero
   only through `x / 0 = 0`), keeps the totals at nonzero mass (`totals_outBack`), depends only on
   the totals (`outBack_congr`), and fixes exactly the products (`outBack_eq_self_iff`).
5. Full tables positive at every pair. Shared information `Σ T log (T / indep T)` is
   non-negative and zero exactly on products (`sharedInfo_nonneg`, `sharedInfo_eq_zero_iff`).
   These do not apply to a density on a triangle of cells, which is zero at the non-cells.
6. The triangle of cells, landings kept separate. For `n ≥ 1`: the pairs of landings that occur
   are those with equal sums (`range_triTotals`); the landings have rank `2 n - 1`
   (`finrank_range_triTotals`); `2 · card (TriCell n) = n (n + 1)` (`two_mul_card_triCell`); the
   hidden directions have dimension `(n - 1)(n - 2) / 2`, that is `0, 0, 1, 3, 6` for
   `n = 1, ..., 5` (`two_mul_finrank_ker_triTotals`, `finrank_ker_triTotals`). All in full
   generality in `n`.
7. Canon link: the cell of row `i`, column `j` has pair coordinates `(hA i, hB j)` and departure
   `hA i - hB j` (`cell_pair`); it is a cell exactly in range (`cell_inCellDomain_iff`,
   `all_cells_iff`); its radial setpoint depends only on `i`, its vertical setpoint only on `j`;
   landings are sums of totals (`radialLanding_eq`, `verticalLanding_eq`), so equal totals give
   equal landings (`landings_eq_of_totals_eq`); and a non-negative density supported on cells,
   with weight at two cells in different rows and columns whose four corners are all cells, has a
   different non-negative density supported on cells with the same mass and the same landings
   (`exists_other_density_same_landings`).

What is not covered, and why.

* Every statement of the old modules about change: the tick, its runs, conserving tables,
  sweeps, the records' stepping law, rounds and their iterates, independent stochastic maps on
  the two arms, data processing and the monotone fall of shared information along a run. They
  depend on a chosen law of change (rule 2 of `math/lean-mathlib/README.md`).
* The old `OutAndBack.lean` construction of a product on the triangle `j ≤ i` from its readings
  (cut totals, `fitA`, `fitB`, `Good`), and with it any product, split, out-and-back or shared-
  information statement for densities on the triangle of cells. Section 6 proves only the linear
  counts for the triangle.
* The relation between the triangle and a full table beyond `extend` (zero at non-cells): the
  independent pairing of a triangle density is a full table and generally not a density on
  cells.
* The old Pythagorean identity and the projection inequalities for relative entropy
  (`pythagoras`, `proj_le_same_total`, `maxent_outBack`): left out for length; they are not
  needed for any statement above.
* The two landings are kept as two separate readings. When a row height equals a column height
  the radial setpoint of one cell and the vertical setpoint of another are the same surface
  point; a single measure on the surface that adds the two landings is not formalized.
-/

import Mathlib
import ObeliskV6.Analysis.V3.Canon.Fields
import ObeliskV6.Analysis.V3.Bridge

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/TotalsAndPairings.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


namespace ObeliskV3M.TotalsAndPairings

open Finset ObeliskV3

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Totals -/

/-- The row totals of a table: the mass in each row (each height `a`). -/
def rowTot (T : ι → κ → ℝ) (i : ι) : ℝ := ∑ j, T i j

/-- The column totals of a table: the mass in each column (each height `b`). -/
def colTot (T : ι → κ → ℝ) (j : κ) : ℝ := ∑ i, T i j

/-- The total mass of a table. -/
def mass (T : ι → κ → ℝ) : ℝ := ∑ i, ∑ j, T i j

/-- Every row total and every column total is zero. -/
def ZeroTotals (T : ι → κ → ℝ) : Prop := (∀ i, rowTot T i = 0) ∧ ∀ j, colTot T j = 0

/-- The row totals add up to the mass. -/
theorem sum_rowTot (T : ι → κ → ℝ) : ∑ i, rowTot T i = mass T := rfl

/-- The column totals add up to the mass. -/
theorem sum_colTot (T : ι → κ → ℝ) : ∑ j, colTot T j = mass T := Finset.sum_comm

/-- The totals map, sending a table to its row totals and its column totals. It is linear. -/
def totals : (ι → κ → ℝ) →ₗ[ℝ] (ι → ℝ) × (κ → ℝ) where
  toFun T := (rowTot T, colTot T)
  map_add' T U := by
    ext <;> simp [rowTot, colTot, Finset.sum_add_distrib]
  map_smul' c T := by
    ext <;> simp [rowTot, colTot, Finset.mul_sum]

theorem totals_apply (T : ι → κ → ℝ) : totals T = (rowTot T, colTot T) := rfl

/-- A table is in the kernel of the totals map exactly when all its totals are zero. -/
theorem mem_ker_totals (T : ι → κ → ℝ) : T ∈ LinearMap.ker totals ↔ ZeroTotals T := by
  rw [LinearMap.mem_ker, totals_apply, Prod.mk_eq_zero, ZeroTotals, funext_iff, funext_iff]
  rfl

/-! ### Squares and the kernel -/

section Squares

variable [DecidableEq ι] [DecidableEq κ]

/-- The square on the rows `i, i'` and columns `j, j'`: `+1` at `(i, j)` and `(i', j')`, `-1` at
`(i, j')` and `(i', j)`, zero elsewhere (when `i ≠ i'` and `j ≠ j'`; otherwise it is zero). -/
def square (i i' : ι) (j j' : κ) : ι → κ → ℝ := fun x y =>
  ((if x = i then 1 else 0) - (if x = i' then 1 else 0)) *
    ((if y = j then 1 else 0) - (if y = j' then 1 else 0))

omit [Fintype ι] [Fintype κ] in
/-- The four corners of a square with `i ≠ i'` and `j ≠ j'`. -/
theorem square_corners {i i' : ι} {j j' : κ} (hi : i ≠ i') (hj : j ≠ j') :
    square i i' j j' i j = 1 ∧ square i i' j j' i j' = -1 ∧
      square i i' j j' i' j = -1 ∧ square i i' j j' i' j' = 1 := by
  simp [square, hi, hj, hi.symm, hj.symm]

omit [Fintype ι] [Fintype κ] in
/-- A square is zero away from its two rows. -/
theorem square_eq_zero_of_row {i i' x : ι} (j j' : κ) (hx : x ≠ i) (hx' : x ≠ i') (y : κ) :
    square i i' j j' x y = 0 := by
  simp [square, hx, hx']

omit [Fintype ι] [Fintype κ] in
/-- A square is zero away from its two columns. -/
theorem square_eq_zero_of_col (i i' : ι) {j j' y : κ} (hy : y ≠ j) (hy' : y ≠ j') (x : ι) :
    square i i' j j' x y = 0 := by
  simp [square, hy, hy']

/-- Every square has all totals zero: two tables that differ by a multiple of a square have the
same totals. -/
theorem square_zeroTotals (i i' : ι) (j j' : κ) : ZeroTotals (square i i' j j') := by
  constructor
  · intro x
    simp only [rowTot, square, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_self, mul_zero]
  · intro y
    simp only [colTot, square, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_self, zero_mul]

/-- Every table, expanded on the squares through a fixed corner `(i₀, j₀)`, is itself less its
row totals in column `j₀`, less its column totals in row `i₀`, plus its mass at `(i₀, j₀)`. -/
theorem sum_smul_square (T : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) :
    (∑ i, ∑ j, T i j • square i i₀ j j₀) = fun x y =>
      T x y - (if y = j₀ then rowTot T x else 0) - (if x = i₀ then colTot T y else 0) +
        (if x = i₀ ∧ y = j₀ then mass T else 0) := by
  funext x y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, square]
  have e : ∀ i j, T i j * (((if x = i then (1:ℝ) else 0) - (if x = i₀ then 1 else 0)) *
      ((if y = j then 1 else 0) - (if y = j₀ then 1 else 0))) =
      (if x = i ∧ y = j then T i j else 0) - (if x = i ∧ y = j₀ then T i j else 0) -
        (if x = i₀ ∧ y = j then T i j else 0) + (if x = i₀ ∧ y = j₀ then T i j else 0) := by
    intro i j
    simp only [ite_and]
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [ite_and, rowTot, colTot, mass]
  by_cases h2 : x = i₀ <;> by_cases h4 : y = j₀ <;> simp [h2, h4]

/-- A table with all totals zero is a combination of squares through any fixed corner. -/
theorem eq_sum_squares {T : ι → κ → ℝ} (hT : ZeroTotals T) (i₀ : ι) (j₀ : κ) :
    T = ∑ i, ∑ j, T i j • square i i₀ j j₀ := by
  have hm : mass T = 0 := by rw [← sum_rowTot]; simp [hT.1]
  rw [sum_smul_square]
  funext x y
  simp [hT.1, hT.2, hm]

/-- The set of all squares. -/
def squares : Set (ι → κ → ℝ) := {S | ∃ i i' j j', S = square i i' j j'}

/-- **The kernel of the totals.** A table has all row and column totals zero exactly when it is
a combination of squares. -/
theorem ker_totals_eq_span_squares :
    LinearMap.ker (totals (ι := ι) (κ := κ)) = Submodule.span ℝ squares := by
  apply le_antisymm
  · intro T hT
    rw [mem_ker_totals] at hT
    by_cases hι : Nonempty ι
    · by_cases hκ : Nonempty κ
      · obtain ⟨i₀⟩ := hι
        obtain ⟨j₀⟩ := hκ
        rw [eq_sum_squares hT i₀ j₀]
        exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i₀, j, j₀, rfl⟩)
      · have : T = 0 := funext fun x => funext fun y => (hκ ⟨y⟩).elim
        rw [this]; exact Submodule.zero_mem _
    · have : T = 0 := funext fun x => (hι ⟨x⟩).elim
      rw [this]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, i', j, j', rfl⟩
    exact (mem_ker_totals _).2 (square_zeroTotals i i' j j')

/-- The squares through the corner `(i₀, j₀)` with `i ≠ i₀` and `j ≠ j₀`. -/
def cornerSquare (i₀ : ι) (j₀ : κ) (q : {i // i ≠ i₀} × {j // j ≠ j₀}) : ι → κ → ℝ :=
  square q.1.1 i₀ q.2.1 j₀

omit [Fintype ι] [Fintype κ] in
/-- A square through the corner `(i₀, j₀)`, read away from row `i₀` and column `j₀`, is the
indicator of its own cell. -/
theorem cornerSquare_apply_off (i₀ : ι) (j₀ : κ) (q : {i // i ≠ i₀} × {j // j ≠ j₀}) (x : ι)
    (y : κ) (hx : x ≠ i₀) (hy : y ≠ j₀) :
    cornerSquare i₀ j₀ q x y = if x = q.1.1 ∧ y = q.2.1 then 1 else 0 := by
  simp only [cornerSquare, square, hx, hy, ite_false, sub_zero]
  by_cases h1 : x = q.1.1 <;> by_cases h2 : y = q.2.1 <;> simp [h1, h2]

/-- The squares through a fixed corner, one for each other row and other column, are linearly
independent. -/
theorem cornerSquare_linearIndependent (i₀ : ι) (j₀ : κ) :
    LinearIndependent ℝ (cornerSquare i₀ j₀) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have h := congrFun (congrFun hg q.1.1) q.2.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single q] at h
  · rw [cornerSquare_apply_off i₀ j₀ q _ _ q.1.2 q.2.2] at h
    simpa using h
  · intro q' _ hq'
    rw [cornerSquare_apply_off i₀ j₀ q' _ _ q.1.2 q.2.2]
    have : ¬ (q.1.1 = q'.1.1 ∧ q.2.1 = q'.2.1) := by
      rintro ⟨h1, h2⟩
      exact hq' (Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm))
    simp [this]
  · intro h; exact absurd (Finset.mem_univ q) h

/-- The kernel of the totals is spanned by the squares through one corner. -/
theorem ker_totals_eq_span_cornerSquare (i₀ : ι) (j₀ : κ) :
    LinearMap.ker (totals (ι := ι) (κ := κ)) =
      Submodule.span ℝ (Set.range (cornerSquare i₀ j₀)) := by
  apply le_antisymm
  · intro T hT
    rw [mem_ker_totals] at hT
    rw [eq_sum_squares hT i₀ j₀]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ ?_
    by_cases hi : i = i₀
    · subst hi
      have : square i i j j₀ = 0 := by funext x y; simp [square]
      rw [this]; exact Submodule.zero_mem _
    · by_cases hj : j = j₀
      · subst hj
        have : square i i₀ j j = 0 := by funext x y; simp [square]
        rw [this]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact (mem_ker_totals _).2 (square_zeroTotals _ _ _ _)

/-- **The hidden directions of a full table of pairs.** For nonempty index sets of sizes `m` and
`n`, the full tables with all totals zero form a space of dimension `(m - 1)(n - 1)`. This counts
all `m n` pairs; they are all cells only when every column height is at most every row height
(`all_cells_iff`). For the triangle of cells see `two_mul_finrank_ker_triTotals`. -/
theorem finrank_ker_totals [Nonempty ι] [Nonempty κ] :
    Module.finrank ℝ (LinearMap.ker (totals (ι := ι) (κ := κ))) =
      (Fintype.card ι - 1) * (Fintype.card κ - 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  rw [ker_totals_eq_span_cornerSquare i₀ j₀,
    finrank_span_eq_card (cornerSquare_linearIndependent i₀ j₀), Fintype.card_prod]
  simp [Fintype.card_subtype_compl]

/-- **The independent totals of a full table of pairs.** For nonempty index sets of sizes `m` and
`n`, the totals map on full tables has rank `m + n - 1` (a count over all `m n` pairs, not over
cells in general; see `finrank_range_triTotals` for the triangle of cells). -/
theorem finrank_range_totals [Nonempty ι] [Nonempty κ] :
    Module.finrank ℝ (LinearMap.range (totals (ι := ι) (κ := κ))) =
      Fintype.card ι + Fintype.card κ - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (totals (ι := ι) (κ := κ))
  rw [finrank_ker_totals, Module.finrank_pi_fintype] at h
  simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    Nat.exists_eq_add_one.2 Fintype.card_pos
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card κ = n + 1 :=
    Nat.exists_eq_add_one.2 Fintype.card_pos
  rw [hm, hn] at h ⊢
  simp only [Nat.add_sub_cancel] at h
  have : (m + 1) * (n + 1) = (m + n + 1) + m * n := by ring
  rw [this] at h
  omega

/-- A tool only: a table built on row `i₀` and column `j₀` alone, used to reach any pair of
totals with equal sums. -/
def fillTable (i₀ : ι) (j₀ : κ) (r : ι → ℝ) (c : κ → ℝ) : ι → κ → ℝ := fun x y =>
  (if y = j₀ then r x else 0) + (if x = i₀ then c y - (if y = j₀ then ∑ i, r i else 0) else 0)

/-- For profiles with equal sums, `fillTable i₀ j₀ r c` has row totals `r` and column totals
`c`. -/
theorem totals_fillTable (i₀ : ι) (j₀ : κ) {r : ι → ℝ} {c : κ → ℝ} (h : ∑ i, r i = ∑ j, c j) :
    totals (fillTable i₀ j₀ r c) = (r, c) := by
  rw [totals_apply, Prod.mk.injEq]
  constructor
  · funext x
    simp only [rowTot, fillTable, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    by_cases hx : x = i₀
    · simp [hx, Finset.sum_sub_distrib, h]
    · simp [hx]
  · funext y
    simp only [colTot, fillTable, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    by_cases hy : y = j₀
    · simp [hy]
    · simp [hy]

/-- **The totals that occur** (full table of pairs). A pair of profiles is the pair of totals of
some full table exactly when the two profiles have the same sum. -/
theorem range_totals [Nonempty ι] [Nonempty κ] (r : ι → ℝ) (c : κ → ℝ) :
    (r, c) ∈ LinearMap.range (totals (ι := ι) (κ := κ)) ↔ ∑ i, r i = ∑ j, c j := by
  constructor
  · rintro ⟨T, hT⟩
    rw [totals_apply, Prod.mk.injEq] at hT
    rw [← hT.1, ← hT.2, sum_rowTot, sum_colTot]
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨j₀⟩ := ‹Nonempty κ›
    exact ⟨_, totals_fillTable i₀ j₀ h⟩

/-- **When the totals show everything** (full table of pairs). The totals determine a full table
exactly when one of the two index sets has at most one element. With at least two rows and two
columns, the totals do not show the pairing of a full table. -/
theorem totals_injective_iff :
    Function.Injective (totals (ι := ι) (κ := κ)) ↔
      Fintype.card ι ≤ 1 ∨ Fintype.card κ ≤ 1 := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  by_cases hι : Nonempty ι
  · by_cases hκ : Nonempty κ
    · rw [finrank_ker_totals]
      have h1 : 0 < Fintype.card ι := Fintype.card_pos
      have h2 : 0 < Fintype.card κ := Fintype.card_pos
      rw [Nat.mul_eq_zero]
      omega
    · have : IsEmpty κ := not_nonempty_iff.1 hκ
      have h0 : Fintype.card κ = 0 := Fintype.card_eq_zero
      simp only [h0, zero_le_one, or_true, iff_true]
      exact Module.finrank_zero_of_subsingleton
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    simp only [h0, zero_le_one, true_or, iff_true]
    exact Module.finrank_zero_of_subsingleton

end Squares

/-! ### The triangle of cells

`n` shared heights `h 0 < h 1 < ... < h (n-1)` label both the rows (heights `a`) and the columns
(heights `b`). The pair `(i, j)` is a cell exactly when `j ≤ i` (`b ≤ a`), so the cells are the
`n (n + 1) / 2` pairs of the triangle `TriCell n`, the diagonal `j = i` included. A density on
the cells is a function on `TriCell n`. Its two readings are kept separate: the radial landing of
row `i` is `Σ_{j ≤ i} T (i, j)` and the vertical landing of column `j` is `Σ_{i ≥ j} T (i, j)`. -/

section Triangle

variable (n : ℕ)

/-- The cells of the triangle: index pairs `(i, j)` with `j ≤ i`. -/
abbrev TriCell := {q : Fin n × Fin n // q.2 ≤ q.1}

/-- A density on the cells, read as a full table that is zero at the non-cells `j > i`. -/
def extend : (TriCell n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun T i j := if h : j ≤ i then T ⟨(i, j), h⟩ else 0
  map_add' T U := by
    funext i j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c T := by
    funext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- The two readings of a density on the cells: the radial landings (row totals over `j ≤ i`)
and the vertical landings (column totals over `i ≥ j`). -/
def triTotals : (TriCell n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) := totals.comp (extend n)

/-- The radial landing of row `i` is the sum of the density over the cells `(i, j)`, `j ≤ i`. -/
theorem triTotals_fst (T : TriCell n → ℝ) (i : Fin n) :
    (triTotals n T).1 i = ∑ j, if h : j ≤ i then T ⟨(i, j), h⟩ else 0 := rfl

/-- The vertical landing of column `j` is the sum of the density over the cells `(i, j)`,
`i ≥ j`. -/
theorem triTotals_snd (T : TriCell n → ℝ) (j : Fin n) :
    (triTotals n T).2 j = ∑ i, if h : j ≤ i then T ⟨(i, j), h⟩ else 0 := rfl

/-- A tool only: the values of a full table on the cells. -/
def restrict (R : Fin n → Fin n → ℝ) : TriCell n → ℝ := fun q => R q.1.1 q.1.2

/-- A full table that is zero at the non-cells is the extension of its values on the cells. -/
theorem extend_restrict {R : Fin n → Fin n → ℝ} (hR : ∀ i j, i < j → R i j = 0) :
    extend n (restrict n R) = R := by
  funext i j
  show (if h : j ≤ i then R i j else 0) = R i j
  split_ifs with h
  · rfl
  · exact (hR i j (not_le.1 h)).symm

/-- **The landings that occur on the triangle.** For `n ≥ 1`, a pair of profiles is the pair of
radial and vertical landings of some density on the cells exactly when the two profiles have the
same sum. -/
theorem range_triTotals (hn : 0 < n) (r c : Fin n → ℝ) :
    (r, c) ∈ LinearMap.range (triTotals n) ↔ ∑ i, r i = ∑ j, c j := by
  constructor
  · rintro ⟨T, hT⟩
    have hT' : totals (extend n T) = (r, c) := hT
    rw [totals_apply, Prod.mk.injEq] at hT'
    rw [← hT'.1, ← hT'.2, sum_rowTot, sum_colTot]
  · intro h
    set i₀ : Fin n := ⟨n - 1, by omega⟩
    set j₀ : Fin n := ⟨0, hn⟩
    have hR : ∀ i j, i < j → fillTable i₀ j₀ r c i j = 0 := by
      intro i j hij
      have h1 : j ≠ j₀ := by
        intro e; rw [e] at hij; exact absurd hij (by simp [j₀, Fin.lt_def])
      have h2 : i ≠ i₀ := by
        intro e; rw [e] at hij; rw [Fin.lt_def] at hij; simp [i₀] at hij; omega
      simp [fillTable, h1, h2]
    refine ⟨restrict n (fillTable i₀ j₀ r c), ?_⟩
    show totals (extend n (restrict n (fillTable i₀ j₀ r c))) = (r, c)
    rw [extend_restrict n hR, totals_fillTable i₀ j₀ h]

/-- A tool only: the sum of the first profile less the sum of the second. -/
def sumDiff : (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ i, p.1 i - ∑ j, p.2 j
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Finset.sum_add_distrib]; ring
  map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, RingHom.id_apply]; ring

/-- **The independent landings of the triangle.** For `n ≥ 1` shared heights, the radial and
vertical landings of densities on the cells have rank `2 n - 1`. -/
theorem finrank_range_triTotals (hn : 0 < n) :
    Module.finrank ℝ (LinearMap.range (triTotals n)) = 2 * n - 1 := by
  have he : LinearMap.range (triTotals n) = LinearMap.ker (sumDiff n) := by
    ext p
    rw [LinearMap.mem_ker, show p = (p.1, p.2) from rfl, range_triTotals n hn]
    show _ ↔ ∑ i, p.1 i - ∑ j, p.2 j = 0
    rw [sub_eq_zero]
  have htop : LinearMap.range (sumDiff n) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨(Pi.single ⟨0, hn⟩ t, 0), ?_⟩
    show ∑ i, (Pi.single (⟨0, hn⟩ : Fin n) t : Fin n → ℝ) i - ∑ j, (0 : Fin n → ℝ) j = t
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (sumDiff n)
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [he]
  omega

/-- The triangle has `n (n + 1) / 2` cells: twice their number is `n (n + 1)`. -/
theorem two_mul_card_triCell : 2 * Fintype.card (TriCell n) = n * (n + 1) := by
  rw [Fintype.card_subtype]
  have hrow : ∀ i : Fin n,
      (Finset.univ.filter fun j : Fin n => j ≤ i).card = (i : ℕ) + 1 := by
    intro i
    rw [show (Finset.univ.filter fun j : Fin n => j ≤ i) = Finset.Iic i by ext; simp]
    exact Fin.card_Iic i
  have hcard : (Finset.univ.filter fun q : Fin n × Fin n => q.2 ≤ q.1).card =
      ∑ i : Fin n, ((i : ℕ) + 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hrow i, Finset.card_filter]
  rw [hcard, Fin.sum_univ_eq_sum_range (fun k => k + 1) n]
  clear hrow hcard
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **The hidden directions of the triangle.** For `n ≥ 1` shared heights, the densities on the
cells whose radial and vertical landings are all zero form a space of dimension `d` with
`2 d = (n - 1)(n - 2)`: that is `0, 0, 1, 3, 6` for `n = 1, ..., 5`. -/
theorem two_mul_finrank_ker_triTotals (hn : 0 < n) :
    2 * Module.finrank ℝ (LinearMap.ker (triTotals n)) = (n - 1) * (n - 2) := by
  have h := LinearMap.finrank_range_add_finrank_ker (triTotals n)
  rw [finrank_range_triTotals n hn, Module.finrank_fintype_fun_eq_card] at h
  have hc := two_mul_card_triCell n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 hn
  rcases m with _ | k
  · have hc' : 2 * Fintype.card (TriCell (0 + 1)) = 2 := hc
    have h' : (2 * (0 + 1) - 1) + Module.finrank ℝ (LinearMap.ker (triTotals (0 + 1))) =
        Fintype.card (TriCell (0 + 1)) := h
    have h0 : Module.finrank ℝ (LinearMap.ker (triTotals (0 + 1))) = 0 := by omega
    rw [h0]
  · have e : (k + 1 + 1) * (k + 1 + 1 + 1) = (k + 1) * k + 2 * (2 * (k + 1 + 1) - 1) := by
      rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega]; ring
    rw [e, ← h, mul_add] at hc
    have := Nat.add_left_cancel (hc.trans (Nat.add_comm _ _))
    rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega]
    omega

/-- The hidden directions of the triangle, as a dimension: `(n - 1)(n - 2) / 2`. -/
theorem finrank_ker_triTotals (hn : 0 < n) :
    Module.finrank ℝ (LinearMap.ker (triTotals n)) = (n - 1) * (n - 2) / 2 := by
  rw [← two_mul_finrank_ker_triTotals n hn, Nat.mul_div_cancel_left _ two_pos]

end Triangle

/-! ### Products and the independent pairing -/

/-- The product table `a ⊗ b`. -/
def prod (a : ι → ℝ) (b : κ → ℝ) : ι → κ → ℝ := fun x y => a x * b y

/-- A table is a product when it is `a ⊗ b` for some profiles `a`, `b`. -/
def IsProduct (T : ι → κ → ℝ) : Prop := ∃ (a : ι → ℝ) (b : κ → ℝ), T = prod a b

/-- The independent pairing of a table: row total times column total over the mass. -/
noncomputable def indep (T : ι → κ → ℝ) : ι → κ → ℝ := fun x y => rowTot T x * colTot T y / mass T

omit [Fintype ι] in
/-- The row totals of a product. -/
theorem rowTot_prod (a : ι → ℝ) (b : κ → ℝ) (x : ι) : rowTot (prod a b) x = a x * ∑ j, b j := by
  simp [rowTot, prod, Finset.mul_sum]

omit [Fintype κ] in
/-- The column totals of a product. -/
theorem colTot_prod (a : ι → ℝ) (b : κ → ℝ) (y : κ) : colTot (prod a b) y = (∑ i, a i) * b y := by
  simp [colTot, prod, Finset.sum_mul]

/-- The independent pairing is a product. -/
theorem indep_isProduct (T : ι → κ → ℝ) : IsProduct (indep T) :=
  ⟨fun x => rowTot T x / mass T, colTot T, by funext x y; simp [indep, prod]; ring⟩

/-- At nonzero mass the independent pairing has the table's row totals. -/
theorem rowTot_indep {T : ι → κ → ℝ} (hm : mass T ≠ 0) : rowTot (indep T) = rowTot T := by
  funext x
  simp only [rowTot, indep, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
  rw [show ∑ j, colTot T j = mass T from sum_colTot T, div_self hm, mul_one]

/-- At nonzero mass the independent pairing has the table's column totals. -/
theorem colTot_indep {T : ι → κ → ℝ} (hm : mass T ≠ 0) : colTot (indep T) = colTot T := by
  funext y
  simp only [colTot, indep, mul_comm (rowTot T _), mul_div_assoc, ← Finset.mul_sum,
    ← Finset.sum_div]
  rw [show ∑ i, rowTot T i = mass T from sum_rowTot T, div_self hm, mul_one]

/-- The independent pairing depends on a table only through its totals. -/
theorem indep_congr {T U : ι → κ → ℝ} (hr : rowTot T = rowTot U) (hc : colTot T = colTot U) :
    indep T = indep U := by
  have hm : mass T = mass U := by rw [← sum_rowTot, ← sum_rowTot, hr]
  funext x y; simp only [indep, hr, hc, hm]

/-- A product of nonzero mass is its own independent pairing. -/
theorem indep_eq_self_of_isProduct {T : ι → κ → ℝ} (hT : IsProduct T) (hm : mass T ≠ 0) :
    indep T = T := by
  obtain ⟨a, b, rfl⟩ := hT
  have hmass : mass (prod a b) = (∑ i, a i) * (∑ j, b j) := by
    rw [← sum_rowTot, funext (rowTot_prod a b), ← Finset.sum_mul]
  rw [hmass] at hm
  funext x y
  simp only [indep, rowTot_prod, colTot_prod, hmass]
  simp only [prod]
  rw [div_eq_iff hm]
  ring

/-- **Exactly one product per totals.** For row totals `r` and column totals `c` with the same
nonzero sum `s`, exactly one product table has those totals. -/
theorem existsUnique_product (r : ι → ℝ) (c : κ → ℝ) {s : ℝ} (hr : ∑ i, r i = s)
    (hc : ∑ j, c j = s) (hs : s ≠ 0) :
    ∃! T : ι → κ → ℝ, rowTot T = r ∧ colTot T = c ∧ IsProduct T := by
  refine ⟨fun x y => r x * c y / s, ⟨?_, ?_, ?_⟩, ?_⟩
  · funext x; simp only [rowTot, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hc,
      div_self hs, mul_one]
  · funext y; simp only [colTot, mul_comm (r _), mul_div_assoc, ← Finset.mul_sum,
      ← Finset.sum_div, hr, div_self hs, mul_one]
  · exact ⟨fun x => r x / s, c, by funext x y; simp [prod]; ring⟩
  · rintro U ⟨hUr, hUc, hU⟩
    have hm : mass U = s := by rw [← sum_rowTot, hUr, hr]
    rw [← indep_eq_self_of_isProduct hU (hm ▸ hs)]
    funext x y; simp only [indep, hUr, hUc, hm]

/-- **The product for totals of mass one.** For row totals `r` and column totals `c` that each add
up to one, `r ⊗ c` has those totals, every product with those totals equals it (uniqueness holds
among all products, signed or not), and when `r` and `c` are non-negative it is non-negative. -/
theorem prod_unique_of_unit_totals (r : ι → ℝ) (c : κ → ℝ) (hr : ∑ i, r i = 1)
    (hc : ∑ j, c j = 1) :
    rowTot (prod r c) = r ∧ colTot (prod r c) = c ∧
      (∀ U : ι → κ → ℝ, rowTot U = r → colTot U = c → IsProduct U → U = prod r c) ∧
      ((∀ i, 0 ≤ r i) → (∀ j, 0 ≤ c j) → ∀ x y, 0 ≤ prod r c x y) := by
  obtain ⟨T, _, hu⟩ := existsUnique_product r c hr hc one_ne_zero
  have h1 : rowTot (prod r c) = r := by funext x; rw [rowTot_prod, hc, mul_one]
  have h2 : colTot (prod r c) = c := by funext y; rw [colTot_prod, hr, one_mul]
  have hT : prod r c = T := hu (prod r c) ⟨h1, h2, ⟨r, c, rfl⟩⟩
  refine ⟨h1, h2, fun U hUr hUc hU => (hu U ⟨hUr, hUc, hU⟩).trans hT.symm, ?_⟩
  intro hr0 hc0 x y; exact mul_nonneg (hr0 x) (hc0 y)

/-- At mass one the independent pairing is row total times column total. -/
theorem indep_eq_prod_of_mass_one {T : ι → κ → ℝ} (h : mass T = 1) :
    indep T = prod (rowTot T) (colTot T) := by
  funext x y; simp [indep, prod, h]

/-! ### The split: product plus remainder -/

/-- The remainder: the table less its independent pairing. -/
noncomputable def remainder (T : ι → κ → ℝ) : ι → κ → ℝ := T - indep T

/-- Every table is its independent pairing plus its remainder. -/
theorem split (T : ι → κ → ℝ) : T = indep T + remainder T := by
  simp [remainder]

/-- At nonzero mass the remainder has all totals zero: it is invisible on the surface. -/
theorem remainder_zeroTotals {T : ι → κ → ℝ} (hm : mass T ≠ 0) : ZeroTotals (remainder T) := by
  constructor
  · intro x
    have := congrFun (rowTot_indep hm) x
    simp only [rowTot, remainder, Pi.sub_apply, Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]
  · intro y
    have := congrFun (colTot_indep hm) y
    simp only [colTot, remainder, Pi.sub_apply, Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]

/-- At nonzero mass the remainder is a combination of squares. -/
theorem remainder_mem_span_squares [DecidableEq ι] [DecidableEq κ] {T : ι → κ → ℝ} (hm : mass T ≠ 0) :
    remainder T ∈ Submodule.span ℝ squares := by
  rw [← ker_totals_eq_span_squares, mem_ker_totals]
  exact remainder_zeroTotals hm

/-- **The split is unique.** If a table of nonzero mass is a product plus a table with all totals
zero, the product is its independent pairing and the other part is its remainder. -/
theorem split_unique {T P R : ι → κ → ℝ} (hm : mass T ≠ 0) (hP : IsProduct P)
    (hR : ZeroTotals R) (hT : T = P + R) : P = indep T ∧ R = remainder T := by
  have hr : rowTot P = rowTot T := by
    funext x; rw [hT]; simp [rowTot, Finset.sum_add_distrib, show ∑ j, R x j = 0 from hR.1 x]
  have hc : colTot P = colTot T := by
    funext y; rw [hT]; simp [colTot, Finset.sum_add_distrib, show ∑ i, R i y = 0 from hR.2 y]
  have hmP : mass P ≠ 0 := by rwa [← sum_rowTot, hr, sum_rowTot]
  have hPe : P = indep T := by
    rw [← indep_eq_self_of_isProduct hP hmP]; exact indep_congr hr hc
  refine ⟨hPe, ?_⟩
  rw [remainder, ← hPe, hT]; simp

/-- At nonzero mass the remainder is zero exactly when the table is a product. -/
theorem remainder_eq_zero_iff {T : ι → κ → ℝ} (hm : mass T ≠ 0) :
    remainder T = 0 ↔ IsProduct T := by
  constructor
  · intro h
    rw [remainder, sub_eq_zero] at h
    rw [h]; exact indep_isProduct T
  · intro h
    rw [remainder, indep_eq_self_of_isProduct h hm, sub_self]

/-! ### Out and back -/

/-- Out and back: send a table to its totals and back to the one product with those totals. -/
noncomputable def outBack (T : ι → κ → ℝ) : ι → κ → ℝ := indep T

/-- At mass zero the independent pairing is the zero table (Lean's `x / 0 = 0`). -/
theorem indep_eq_zero_of_mass_eq_zero {T : ι → κ → ℝ} (hm : mass T = 0) : indep T = 0 := by
  funext x y; simp [indep, hm]

/-- **Out and back is a projection**: doing it twice is doing it once. No hypothesis is needed;
at mass zero this holds only because Lean's `x / 0 = 0` makes `outBack T` the zero table. -/
theorem outBack_outBack (T : ι → κ → ℝ) : outBack (outBack T) = outBack T := by
  unfold outBack
  by_cases hm : mass T = 0
  · rw [indep_eq_zero_of_mass_eq_zero hm]
    funext x y; simp [indep, rowTot, colTot, mass]
  · exact indep_congr (rowTot_indep hm) (colTot_indep hm)

/-- At nonzero mass out and back keeps the totals. -/
theorem totals_outBack {T : ι → κ → ℝ} (hm : mass T ≠ 0) : totals (outBack T) = totals T := by
  rw [totals_apply, totals_apply, outBack, rowTot_indep hm, colTot_indep hm]

/-- Out and back depends on a table only through its totals. -/
theorem outBack_congr {T U : ι → κ → ℝ} (h : totals T = totals U) : outBack T = outBack U := by
  rw [totals_apply, totals_apply, Prod.mk.injEq] at h
  exact indep_congr h.1 h.2

/-- At nonzero mass out and back leaves a table unchanged exactly when it is a product. -/
theorem outBack_eq_self_iff {T : ι → κ → ℝ} (hm : mass T ≠ 0) : outBack T = T ↔ IsProduct T := by
  rw [← remainder_eq_zero_iff hm, remainder, sub_eq_zero, outBack, eq_comm]

/-! ### Shared information -/

/-- Shared information of a table: `Σ T log (T / indep T)`, the relative entropy of the table
from its independent pairing. -/
noncomputable def sharedInfo (T : ι → κ → ℝ) : ℝ :=
  ∑ x, ∑ y, T x y * Real.log (T x y / indep T x y)

/-- A positive table on nonempty index sets has a positive independent pairing. -/
theorem indep_pos [Nonempty ι] [Nonempty κ] {T : ι → κ → ℝ} (hT : ∀ x y, 0 < T x y) (x : ι)
    (y : κ) : 0 < indep T x y := by
  have hr : ∀ x, 0 < rowTot T x := fun x => Finset.sum_pos (fun y _ => hT x y) univ_nonempty
  have hc : ∀ y, 0 < colTot T y := fun y => Finset.sum_pos (fun x _ => hT x y) univ_nonempty
  have hm : 0 < mass T := by rw [← sum_rowTot]; exact Finset.sum_pos (fun x _ => hr x) univ_nonempty
  exact div_pos (mul_pos (hr x) (hc y)) hm

/-- A positive table on nonempty index sets has positive mass. -/
theorem mass_pos [Nonempty ι] [Nonempty κ] {T : ι → κ → ℝ} (hT : ∀ x y, 0 < T x y) :
    0 < mass T :=
  Finset.sum_pos (fun x _ => Finset.sum_pos (fun y _ => hT x y) univ_nonempty) univ_nonempty

/-- At nonzero mass the independent pairing has the table's mass. -/
theorem mass_indep {T : ι → κ → ℝ} (hm : mass T ≠ 0) : mass (indep T) = mass T := by
  rw [← sum_rowTot, rowTot_indep hm, sum_rowTot]

/-- A tool only: `s log (s / t) ≥ s - t` for positive `s`, `t`. -/
theorem term_ge {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : s - t ≤ s * Real.log (s / t) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at h
  rw [Real.log_div hs.ne' ht.ne']
  have : s * (t / s - 1) = t - s := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hs.le]

/-- A tool only: `s log (s / t) > s - t` for positive `s ≠ t`. -/
theorem term_gt {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    s - t < s * Real.log (s / t) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hs) (by
    intro h; apply hne; field_simp at h; exact h.symm)
  rw [Real.log_div ht.ne' hs.ne'] at h
  rw [Real.log_div hs.ne' ht.ne']
  have : s * (t / s - 1) = t - s := by field_simp
  nlinarith [mul_lt_mul_of_pos_left h hs]

/-- **Shared information is never negative**, for a full table of pairs that is positive at every
pair. This does not apply to a density on a triangle of cells, which is zero at the non-cells. -/
theorem sharedInfo_nonneg [Nonempty ι] [Nonempty κ] {T : ι → κ → ℝ} (hT : ∀ x y, 0 < T x y) :
    0 ≤ sharedInfo T := by
  have hm := (mass_pos hT).ne'
  have key : ∑ x, ∑ y, (T x y - indep T x y) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have := mass_indep hm
    simp only [mass] at this
    rw [this, sub_self]
  rw [← key]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    term_ge (hT x y) (indep_pos hT x y)

/-- **Shared information is zero exactly on products**, for a full table of pairs that is
positive at every pair (not a density on a triangle of cells). -/
theorem sharedInfo_eq_zero_iff [Nonempty ι] [Nonempty κ] {T : ι → κ → ℝ}
    (hT : ∀ x y, 0 < T x y) : sharedInfo T = 0 ↔ IsProduct T := by
  have hm := (mass_pos hT).ne'
  constructor
  · intro h0
    by_contra hnp
    have hne : indep T ≠ T := fun h => hnp (h ▸ indep_isProduct T)
    obtain ⟨x₀, y₀, hxy⟩ : ∃ x y, T x y ≠ indep T x y := by
      by_contra hc; simp only [not_exists, not_not] at hc; exact hne (funext fun x => funext fun y => (hc x y).symm)
    have key : ∑ x, ∑ y, (T x y - indep T x y) = 0 := by
      simp only [Finset.sum_sub_distrib]
      have := mass_indep hm
      simp only [mass] at this
      rw [this, sub_self]
    have hlt : ∑ x, ∑ y, (T x y - indep T x y) < sharedInfo T := by
      apply Finset.sum_lt_sum
      · exact fun x _ => Finset.sum_le_sum fun y _ => term_ge (hT x y) (indep_pos hT x y)
      · refine ⟨x₀, Finset.mem_univ _, Finset.sum_lt_sum
          (fun y _ => term_ge (hT x₀ y) (indep_pos hT x₀ y)) ⟨y₀, Finset.mem_univ _, ?_⟩⟩
        exact term_gt (hT x₀ y₀) (indep_pos hT x₀ y₀) hxy
    rw [key, h0] at hlt
    exact lt_irrefl _ hlt
  · intro hp
    rw [sharedInfo, indep_eq_self_of_isProduct hp hm]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [div_self (hT x y).ne', Real.log_one, mul_zero]

/-! ### The canon pair coordinates -/

section Canon

/-- A tool only: the canon library's points are compared with classical decidability (a local
instance of this section). -/
@[instance_reducible] noncomputable def ptDecEq (Θ : Type) : DecidableEq (Pt ℝ Θ) := Classical.decEq _

attribute [local instance] ptDecEq

variable {Θ : Type}

/-- The point of row `i` and column `j` at angle `θ`, for height labels `hA` (the radial
setpoint's height `a`) and `hB` (the vertical setpoint's height `b`): the canon point
`ofPair (hA i) (hB j) θ`. It is a cell only when `0 ≤ hB j ≤ hA i < 1`
(`cell_inCellDomain_iff`); for `hB j > hA i` it is not a cell. -/
noncomputable def cell (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) : Pt ℝ Θ := ofPair (hA i) (hB j) θ

omit [Fintype ι] [Fintype κ] in
/-- The cell of row `i`, column `j` has pair coordinates `(hA i, hB j)`, angle `θ`, and
departure `hA i - hB j`. -/
theorem cell_pair (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) :
    pairA (cell hA hB θ i j) = hA i ∧ pairB (cell hA hB θ i j) = hB j ∧
      (cell hA hB θ i j).θ = θ ∧ departure (cell hA hB θ i j) = hA i - hB j := by
  obtain ⟨h1, h2, h3⟩ := pair_ofPair (hA i) (hB j) θ
  refine ⟨h1, h2, h3, ?_⟩
  rw [departure_eq_a_sub_b]
  exact congrArg₂ _ h1 h2

omit [Fintype ι] [Fintype κ] in
/-- With injective height labels, different (row, column) pairs are different cells: a table is a
density on distinct cells. -/
theorem cell_injective {hA : ι → ℝ} {hB : κ → ℝ} (hAi : Function.Injective hA)
    (hBi : Function.Injective hB) (θ : Θ) :
    Function.Injective fun q : ι × κ => cell hA hB θ q.1 q.2 := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have ha := congrArg pairA h
  have hb := congrArg pairB h
  simp only [(cell_pair hA hB θ _ _).1, (cell_pair hA hB θ _ _).2.1] at ha hb
  rw [hAi ha, hBi hb]

omit [Fintype ι] [Fintype κ] in
/-- With labels in the canon range `0 ≤ hB j ≤ hA i < 1`, the cell is in the cell domain and both
its setpoints are on the surface below the apex point. -/
theorem cell_setpoints_on_gamma0 (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ)
    (h : InPairRange (hA i) (hB j)) :
    InCellDomain (cell hA hB θ i j) ∧ InGamma0 (radialSetpoint (cell hA hB θ i j)) ∧
      InGamma0 (verticalSetpoint (cell hA hB θ i j)) :=
  ⟨ofPair_in_cellDomain _ _ _ h, setpoints_on_gamma0 _ (ofPair_in_cellDomain _ _ _ h)⟩

omit [Fintype ι] [Fintype κ] in
omit [Fintype ι] [Fintype κ] in
/-- The pair `(i, j)` is a cell exactly when its heights are in the canon range
`0 ≤ hB j ≤ hA i < 1`; otherwise `cell hA hB θ i j` is a point that is not a cell. -/
theorem cell_inCellDomain_iff (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) :
    InCellDomain (cell hA hB θ i j) ↔ InPairRange (hA i) (hB j) := by
  rw [inCellDomain_iff_pair_in_range, (cell_pair hA hB θ i j).1, (cell_pair hA hB θ i j).2.1]

omit [Fintype ι] [Fintype κ] in
/-- **When a full table of pairs is a density on cells.** Every pair `(i, j)` is a cell exactly
when every column height is non-negative, at most every row height, and every row height is
below one. -/
theorem all_cells_iff (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) :
    (∀ i j, InCellDomain (cell hA hB θ i j)) ↔
      ∀ i j, 0 ≤ hB j ∧ hB j ≤ hA i ∧ hA i < 1 := by
  simp only [cell_inCellDomain_iff, InPairRange]

omit [Fintype ι] [Fintype κ] in
/-- The radial setpoint of the cell of row `i` depends only on `i`: it is the surface point
`(1 - hA i, θ, hA i)`. -/
theorem radialSetpoint_cell (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) :
    radialSetpoint (cell hA hB θ i j) = ⟨1 - hA i, θ, hA i⟩ := rfl

omit [Fintype ι] [Fintype κ] in
/-- The vertical setpoint of the cell of column `j` depends only on `j`: it is the surface point
`(1 - hB j, θ, hB j)`. -/
theorem verticalSetpoint_cell (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (i : ι) (j : κ) :
    verticalSetpoint (cell hA hB θ i j) = ⟨1 - hB j, θ, hB j⟩ := by
  simp [cell, ofPair, verticalSetpoint]

/-- The mass of a density `T` on the cells that lands at the surface point `p` through the
radial setpoints. -/
noncomputable def radialLanding (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ)
    (p : Pt ℝ Θ) : ℝ :=
  ∑ i, ∑ j, if radialSetpoint (cell hA hB θ i j) = p then T i j else 0

/-- The mass of a density `T` on the cells that lands at the surface point `p` through the
vertical setpoints. -/
noncomputable def verticalLanding (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ)
    (p : Pt ℝ Θ) : ℝ :=
  ∑ i, ∑ j, if verticalSetpoint (cell hA hB θ i j) = p then T i j else 0

/-- **The radial landing is made of row totals.** -/
theorem radialLanding_eq (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ) (p : Pt ℝ Θ) :
    radialLanding hA hB θ T p =
      ∑ i, if (⟨1 - hA i, θ, hA i⟩ : Pt ℝ Θ) = p then rowTot T i else 0 := by
  unfold radialLanding
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (⟨1 - hA i, θ, hA i⟩ : Pt ℝ Θ) = p
  · have h' : ∀ j, radialSetpoint (cell hA hB θ i j) = p := fun _ => h
    simp [h', h, rowTot]
  · have h' : ∀ j, ¬ radialSetpoint (cell hA hB θ i j) = p := fun _ => h
    simp [h', h]

/-- **The vertical landing is made of column totals.** -/
theorem verticalLanding_eq (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) (T : ι → κ → ℝ) (p : Pt ℝ Θ) :
    verticalLanding hA hB θ T p =
      ∑ j, if (⟨1 - hB j, θ, hB j⟩ : Pt ℝ Θ) = p then colTot T j else 0 := by
  unfold verticalLanding
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (⟨1 - hB j, θ, hB j⟩ : Pt ℝ Θ) = p
  · have h' : ∀ i, verticalSetpoint (cell hA hB θ i j) = p := fun i =>
      (verticalSetpoint_cell hA hB θ i j).trans h
    simp [h', h, colTot]
  · have h' : ∀ i, ¬ verticalSetpoint (cell hA hB θ i j) = p := fun i hc =>
      h ((verticalSetpoint_cell hA hB θ i j).symm.trans hc)
    simp [h', h]

/-- With injective row labels, the radial landing at a row's setpoint is that row's total. -/
theorem radialLanding_at_row {hA : ι → ℝ} (hAi : Function.Injective hA) (hB : κ → ℝ) (θ : Θ)
    (T : ι → κ → ℝ) (i : ι) :
    radialLanding hA hB θ T ⟨1 - hA i, θ, hA i⟩ = rowTot T i := by
  rw [radialLanding_eq, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    have : (⟨1 - hA i', θ, hA i'⟩ : Pt ℝ Θ) ≠ ⟨1 - hA i, θ, hA i⟩ := by
      intro h; exact hi' (hAi (Pt.mk.inj h).2.2)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Same totals, same landings.** Two densities on the cells with the same row and column totals
land identically on the surface, through both setpoints, at every point. -/
theorem landings_eq_of_totals_eq (hA : ι → ℝ) (hB : κ → ℝ) (θ : Θ) {T U : ι → κ → ℝ}
    (h : totals T = totals U) :
    radialLanding hA hB θ T = radialLanding hA hB θ U ∧
      verticalLanding hA hB θ T = verticalLanding hA hB θ U := by
  rw [totals_apply, totals_apply, Prod.mk.injEq] at h
  refine ⟨funext fun p => ?_, funext fun p => ?_⟩
  · rw [radialLanding_eq, radialLanding_eq, h.1]
  · rw [verticalLanding_eq, verticalLanding_eq, h.2]

/-- **The surface does not show the pairing.** Let `T` be a non-negative density that is zero at
every pair outside the canon range (so it lives on cells), with weight at `(i, j')` and at
`(i', j)`, where `i ≠ i'`, `j ≠ j'`, and all four corners `(i, j), (i, j'), (i', j), (i', j')` are
cells. Then there is another non-negative density `U`, also zero outside the canon range, that
differs from `T` at the cell `(i, j)`, has the same mass and the same full-table independent
pairing, and lands identically on the surface through both setpoints. -/
theorem exists_other_density_same_landings [DecidableEq ι] [DecidableEq κ] (hA : ι → ℝ)
    (hB : κ → ℝ) (θ : Θ) {T : ι → κ → ℝ} (hT : ∀ x y, 0 ≤ T x y)
    (hsupp : ∀ x y, ¬ InPairRange (hA x) (hB y) → T x y = 0) {i i' : ι} {j j' : κ}
    (hi : i ≠ i') (hj : j ≠ j')
    (hcells : ∀ x, (x = i ∨ x = i') → ∀ y, (y = j ∨ y = j') → InPairRange (hA x) (hB y))
    (h1 : 0 < T i j') (h2 : 0 < T i' j) :
    ∃ U : ι → κ → ℝ, (∀ x y, 0 ≤ U x y) ∧
      (∀ x y, ¬ InPairRange (hA x) (hB y) → U x y = 0) ∧ U i j ≠ T i j ∧ mass U = mass T ∧
      indep U = indep T ∧ radialLanding hA hB θ U = radialLanding hA hB θ T ∧
      verticalLanding hA hB θ U = verticalLanding hA hB θ T := by
  set t := min (T i j') (T i' j) with ht
  have htpos : 0 < t := lt_min h1 h2
  set U := T + t • square i i' j j' with hU
  have hsq := square_zeroTotals i i' j j'
  have hrow : rowTot U = rowTot T := by
    funext x; simp [hU, rowTot, Finset.sum_add_distrib, ← Finset.mul_sum,
      show ∑ y, square i i' j j' x y = 0 from hsq.1 x]
  have hcol : colTot U = colTot T := by
    funext y; simp [hU, colTot, Finset.sum_add_distrib, ← Finset.mul_sum,
      show ∑ x, square i i' j j' x y = 0 from hsq.2 y]
  have htot : totals U = totals T := by rw [totals_apply, totals_apply, hrow, hcol]
  obtain ⟨c1, c2, c3, c4⟩ := square_corners hi hj
  refine ⟨U, ?_, ?_, ?_, ?_, indep_congr hrow hcol, (landings_eq_of_totals_eq hA hB θ htot).1,
    (landings_eq_of_totals_eq hA hB θ htot).2⟩
  · intro x y
    have hti : t ≤ T i j' := min_le_left _ _
    have hti' : t ≤ T i' j := min_le_right _ _
    simp only [hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul, square]
    by_cases hx : x = i
    · rw [hx]
      by_cases hy : y = j'
      · rw [hy]; simp [hi, hj.symm]; linarith
      · simp [hi, hy]; split_ifs <;> nlinarith [hT i y]
    · by_cases hx' : x = i'
      · rw [hx']
        by_cases hy : y = j
        · rw [hy]; simp [hi.symm, hj]; linarith
        · simp [hi.symm, hy]; split_ifs <;> nlinarith [hT i' y]
      · simp [hx, hx', hT x y]
  · intro x y hxy
    have hsq0 : square i i' j j' x y = 0 := by
      by_cases hx : x = i ∨ x = i'
      · by_cases hy : y = j ∨ y = j'
        · exact absurd (hcells x hx y hy) hxy
        · push Not at hy
          exact square_eq_zero_of_col i i' hy.1 hy.2 x
      · push Not at hx
        exact square_eq_zero_of_row j j' hx.1 hx.2 y
    simp only [hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq0, mul_zero, add_zero]
    exact hsupp x y hxy
  · simp only [hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c1, mul_one]
    linarith
  · rw [← sum_rowTot, hrow, sum_rowTot]

end Canon

end ObeliskV3M.TotalsAndPairings

#print axioms ObeliskV3M.TotalsAndPairings.ker_totals_eq_span_squares
#print axioms ObeliskV3M.TotalsAndPairings.finrank_ker_totals
#print axioms ObeliskV3M.TotalsAndPairings.finrank_range_totals
#print axioms ObeliskV3M.TotalsAndPairings.totals_injective_iff
#print axioms ObeliskV3M.TotalsAndPairings.prod_unique_of_unit_totals
#print axioms ObeliskV3M.TotalsAndPairings.split_unique
#print axioms ObeliskV3M.TotalsAndPairings.outBack_outBack
#print axioms ObeliskV3M.TotalsAndPairings.sharedInfo_eq_zero_iff
#print axioms ObeliskV3M.TotalsAndPairings.exists_other_density_same_landings
#print axioms ObeliskV3M.TotalsAndPairings.finrank_range_triTotals
#print axioms ObeliskV3M.TotalsAndPairings.two_mul_finrank_ker_triTotals
#print axioms ObeliskV3M.TotalsAndPairings.finrank_ker_triTotals
