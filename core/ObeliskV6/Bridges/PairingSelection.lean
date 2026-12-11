import ObeliskV6.Bridges.PairingGram
import ObeliskV6.Bridges.ChannelMemory
import ObeliskV6.Bridges.PairingIsingRank
import ObeliskV6.Cited.JonesIndex
import Init.Grind.Ordered.Field

/-!
# Join: four-cell loop positivity selects `d² = 2`, `c = 0`, and `𝓘 = 2`

Lean core only. Continues `ObeliskV6.Bridges.PairingGram` and `ObeliskV6.Bridges.ChannelMemory` to
four cells (`8` endpoints, `14` non-crossing pairings) over any ordered field `K`, proving both
directions of the Ising selection theorem on `1 < d < φ = (1 + √5)/2` (`1 < d` and `d² < d + 1`)
with **no external `Cited` hypothesis**:

**The stated choice.** The ordered `2m`-endpoint convention (`2c + s` for setpoint `s` of cell `c`)
and loop-counting bilinear form `⟨p, q⟩ = d ^ loops p q` of `PairingGram`, evaluated over any
ordered field `K` on the `14` non-crossing pairings `ncPairings 8`.

**Proved.**
1. `ncPairings_eight` and `loops_table_eight`: of the `105` pairings of `8` endpoints, `ncPairings 8`
   has `14` non-crossing pairings with explicit `14 × 14` executable loop-count table `loopTable8`.
2. `jw4_quadForm`: for the `14`-component four-strand Jones–Wenzl polynomial vector `jw4Vec d` over
   any commutative ring `R`, the four-cell loop quadratic form evaluates identically to
   `d² · (d² − 1)² · (d² − 2)² · (d² − d − 1) · (d² + d − 1)`.
3. `four_cell_psd_selects_ising`: over any ordered field `K`, if `1 < d`, `d² < d + 1`
   (`1 < d < φ`), and the four-cell loop quadratic form is positive semidefinite
   (`∀ v, 0 ≤ gram4Quad d v`), then **`d² = 2`**, the channel-sign parameter is **`2 / d² − 1 = 0`**
   (anticommutation `XZ + ZX = 0`), and the memory invariant is **`4 / d² = 2`**.
4. `gram4_ising_sos`, `four_cell_ising_psd_iff`, and `gram4_ising_radical_six`: conversely, whenever
   `d² = 2`, `gram4Quad d v` factors as a weighted sum of `8` squares with positive pivots
   `4, 2, 2, 1, 2, 1, 1, 1/2`, so on `1 < d < φ` positive semidefiniteness holds **if and only if
   `d² = 2`**, and at `d² = 2` the form has exact rank `8` and `6`-dimensional radical parametrized
   bijectively by `(x₄, x₈, x₁₀, x₁₁, x₁₂, x₁₃)`.
5. `three_halves_separates_three_from_four_cells`: at `d = 3/2` (`1 < 3/2` and `(3/2)² < 3/2 + 1`,
   `c = −1/9`), the two-cell Gram form (`pivots 9/4, 5/4`) and the three-cell Gram form
   (`pivots 27/8, 15/8, 15/8, 25/24, 3/8`) are strictly positive definite, whereas on four cells the
   integer vector `[108, −72, −50, 60, −40, −72, 48, 60, −40, −90, 60, 60, −50, 15]` gives
   `−2475 / 16 < 0`. Positive composition through three cells permits `d = 3/2`; positive
   composition through four cells excludes it.
6. `gram4_pivots_product`: the `14` rational `LDLᵀ` pivots of `G₄(d)` multiply identically to the
   four-cell Gram determinant polynomial `d¹⁴ (d² − 1)¹³ (d² − 2)⁶ (d⁴ − 3d² + 1)`.
-/

namespace ObeliskV6.Bridges.PairingSelection

open ObeliskV6.Bridges.PairingGram
open Lean.Grind

/-! ## 1. The 14 non-crossing pairings of four cells and their executable loop table -/

/-- The `14` non-crossing pairings of eight endpoints, in the order `PairingGram.ncPairings 8`
lists them. -/
def nc8List : List Pairing :=
  [ [1, 0, 3, 2, 5, 4, 7, 6],
    [1, 0, 3, 2, 7, 6, 5, 4],
    [1, 0, 5, 4, 3, 2, 7, 6],
    [1, 0, 7, 4, 3, 6, 5, 2],
    [1, 0, 7, 6, 5, 4, 3, 2],
    [3, 2, 1, 0, 5, 4, 7, 6],
    [3, 2, 1, 0, 7, 6, 5, 4],
    [5, 2, 1, 4, 3, 0, 7, 6],
    [5, 4, 3, 2, 1, 0, 7, 6],
    [7, 2, 1, 4, 3, 6, 5, 0],
    [7, 2, 1, 6, 5, 4, 3, 0],
    [7, 4, 3, 2, 1, 6, 5, 0],
    [7, 6, 3, 2, 5, 4, 1, 0],
    [7, 6, 5, 4, 3, 2, 1, 0] ]

/-- The `14 × 14` loop-count matrix of `nc8List`. -/
def loopTable8 : List (List Nat) :=
  [ [4, 3, 3, 2, 3, 3, 2, 2, 3, 1, 2, 2, 3, 2],
    [3, 4, 2, 3, 2, 2, 3, 1, 2, 2, 1, 3, 2, 1],
    [3, 2, 4, 3, 2, 2, 1, 3, 2, 2, 1, 1, 2, 3],
    [2, 3, 3, 4, 3, 1, 2, 2, 1, 3, 2, 2, 1, 2],
    [3, 2, 2, 3, 4, 2, 1, 1, 2, 2, 3, 1, 2, 1],
    [3, 2, 2, 1, 2, 4, 3, 3, 2, 2, 3, 1, 2, 1],
    [2, 3, 1, 2, 1, 3, 4, 2, 1, 3, 2, 2, 1, 2],
    [2, 1, 3, 2, 1, 3, 2, 4, 3, 3, 2, 2, 1, 2],
    [3, 2, 2, 1, 2, 2, 1, 3, 4, 2, 1, 3, 2, 1],
    [1, 2, 2, 3, 2, 2, 3, 3, 2, 4, 3, 3, 2, 3],
    [2, 1, 1, 2, 3, 3, 2, 2, 1, 3, 4, 2, 3, 2],
    [2, 3, 1, 2, 1, 1, 2, 2, 3, 3, 2, 4, 3, 2],
    [3, 2, 2, 1, 2, 2, 1, 1, 2, 2, 3, 3, 4, 3],
    [2, 1, 3, 2, 1, 1, 2, 2, 1, 3, 2, 2, 3, 4] ]

theorem ncPairings_eight :
    (pairings 8).length = 105 ∧ ncPairings 8 = nc8List ∧ nc8List.length = 14 := by
  decide +kernel

theorem loops_table_eight : loopTable (ncPairings 8) = loopTable8 := by
  decide +kernel

/-! ## 2. Quadratic forms of the 2-, 3-, and 4-cell loop tables over any commutative ring -/

/-- `14`-coordinates for vectors on `ncPairings 8`. -/
structure Vec14 (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  x5 : R
  x6 : R
  x7 : R
  x8 : R
  x9 : R
  x10 : R
  x11 : R
  x12 : R
  x13 : R
  deriving DecidableEq

/-- `5`-coordinates for vectors on `ncPairings 6`. -/
structure Vec5 (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  deriving DecidableEq

/-- Lookup coordinate `i < 14` of `v : Vec14 R`. -/
def Vec14.get {R : Type} [Zero R] (v : Vec14 R) : Nat → R
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | 4 => v.x4 | 5 => v.x5 | 6 => v.x6
  | 7 => v.x7 | 8 => v.x8 | 9 => v.x9 | 10 => v.x10 | 11 => v.x11 | 12 => v.x12 | 13 => v.x13
  | _ => 0

/-- Lookup coordinate `i < 5` of `v : Vec5 R`. -/
def Vec5.get {R : Type} [Zero R] (v : Vec5 R) : Nat → R
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | 4 => v.x4
  | _ => 0

/-- Generic loop-table quadratic form `∑_{i, j} v_i · d^(T_{i,j}) · v_j` from a `List (List Nat)`. -/
def tableQuad {R : Type} [CommRing R] (T : List (List Nat)) (d : R) (get : Nat → R) : R :=
  (List.range T.length).foldr
    (fun i acc =>
      let row := T.getD i []
      ((List.range row.length).foldr
        (fun j r => get i * (d ^ row.getD j 0) * get j + r) 0) + acc) 0

/-- Two-cell loop Gram quadratic form `vᵀ G₂(d) v` from `PairingGram.loopTable [p₁, p₂]`. -/
def gram2Quad {R : Type} [CommRing R] (d x0 x1 : R) : R :=
  tableQuad (loopTable [p₁, p₂]) d (fun | 0 => x0 | 1 => x1 | _ => 0)

/-- Three-cell loop Gram quadratic form `vᵀ G₃(d) v` from `PairingGram.loopTable (ncPairings 6)`. -/
def gram3Quad {R : Type} [CommRing R] (d : R) (v : Vec5 R) : R :=
  tableQuad (loopTable (ncPairings 6)) d v.get

/-- Four-cell loop Gram quadratic form `vᵀ G₄(d) v` from `PairingGram.loopTable (ncPairings 8)`. -/
def gram4Quad {R : Type} [CommRing R] (d : R) (v : Vec14 R) : R :=
  tableQuad (loopTable (ncPairings 8)) d v.get

/-- Explicit closed-form expansion of `gram4Quad` from `loopTable8`. -/
def gram4Explicit {R : Type} [CommRing R] (d : R) (v : Vec14 R) : R :=
  tableQuad loopTable8 d v.get

theorem gram4Quad_eq_explicit {R : Type} [CommRing R] (d : R) (v : Vec14 R) :
    gram4Quad d v = gram4Explicit d v := by
  unfold gram4Quad gram4Explicit
  rw [loops_table_eight]

/-! ## 3. The four-strand Jones–Wenzl polynomial vector and exact quadratic-form factorization -/

/-- The four-strand Jones–Wenzl polynomial vector `w(d) ∈ ℤ[d]¹⁴` on `ncPairings 8`
(cleared by `d(d² − 1)(d² − 2)`). It is orthogonal to the `13` cup-containing pairings and pairs
against the four-strand identity `[7, 6, 5, 4, 3, 2, 1, 0]` with value
`d (d² − 1) (d² − 2) (d⁴ − 3d² + 1)`. -/
def jw4Vec {R : Type} [CommRing R] (d : R) : Vec14 R :=
  let s := d ^ 2 - 1
  { x0 := d ^ 3
    x1 := -(d ^ 2)
    x2 := -(s ^ 2)
    x3 := d * s
    x4 := -s
    x5 := -(d ^ 2)
    x6 := d
    x7 := d * s
    x8 := -s
    x9 := -(d ^ 2) * s
    x10 := d * s
    x11 := d * s
    x12 := -(s ^ 2)
    x13 := d * s * (d ^ 2 - 2) }

/-- **Exact four-cell Jones–Wenzl quadratic identity over any commutative ring:**
`w(d)ᵀ G₄(d) w(d) = d² (d² − 1)² (d² − 2)² (d² − d − 1) (d² + d − 1)`. -/
theorem jw4_quadForm {R : Type} [CommRing R] (d : R) :
    gram4Quad d (jw4Vec d) =
      d ^ 2 * (d ^ 2 - 1) ^ 2 * (d ^ 2 - 2) ^ 2 * (d ^ 2 - d - 1) * (d ^ 2 + d - 1) := by
  rw [gram4Quad_eq_explicit]
  simp only [gram4Explicit, tableQuad, loopTable8, jw4Vec, Vec14.get, List.length, List.range,
    List.range.loop, List.foldr, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  grind

/-! ## 4. Unconditional four-cell Ising selection on `1 < d < φ` -/

/-- **Unconditional Four-Cell Ising Selection Theorem.**
Over any ordered field `K`, if `1 < d`, `d² < d + 1` (i.e. `1 < d < φ = (1 + √5)/2`), and the
four-cell loop Gram quadratic form `gram4Quad d` is positive semidefinite, then:
* `d ^ 2 = 2` (`d` is the positive square root of `2`),
* the two-channel anticommutator constant `2 / d ^ 2 - 1` vanishes (`c = 0`), and
* the `ChannelMemory` invariant `4 / d ^ 2` equals `2`. -/
theorem four_cell_psd_selects_ising {K : Type}
    [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [OrderedRing K] [IsCharP K 0]
    (d : K) (hd1 : 1 < d) (hdphi : d ^ 2 < d + 1)
    (hpsd : ∀ v : Vec14 K, 0 ≤ gram4Quad d v) :
    d ^ 2 = 2 ∧ 2 / d ^ 2 - 1 = 0 ∧ 4 / d ^ 2 = 2 := by
  have hq : 0 ≤ gram4Quad d (jw4Vec d) := hpsd (jw4Vec d)
  rw [jw4_quadForm] at hq
  have hd_pos : (0 : K) < d := by grind
  have hd2_gt1 : (1 : K) < d * d := by
    have h1 : (1 : K) * 1 < d * 1 := by grind
    have h2 : d * 1 < d * d := OrderedRing.mul_lt_mul_of_pos_left hd1 hd_pos
    grind
  have hs_pos : (0 : K) < d ^ 2 - 1 := by grind
  have hplus_pos : (0 : K) < d ^ 2 + d - 1 := by grind
  have hminus_neg : d ^ 2 - d - 1 < 0 := by grind
  have hsq_pos : (0 : K) < d ^ 2 * (d ^ 2 - 1) ^ 2 := by
    have hA : (0 : K) < d * d := by grind
    have hB : (0 : K) < (d ^ 2 - 1) * (d ^ 2 - 1) :=
      OrderedRing.mul_pos hs_pos hs_pos
    have hAB : (0 : K) < (d * d) * ((d ^ 2 - 1) * (d ^ 2 - 1)) :=
      OrderedRing.mul_pos hA hB
    grind
  have hd2_eq : d ^ 2 = 2 := by
    apply Classical.byContradiction
    intro hne
    have hdiff_ne : d ^ 2 - 2 ≠ 0 := by grind
    have hdiff_sq_pos : (0 : K) < (d ^ 2 - 2) ^ 2 := by
      by_cases hneg : d ^ 2 - 2 < 0
      · have pos : (0 : K) < -(d ^ 2 - 2) := by grind
        have hp := OrderedRing.mul_pos pos pos
        grind
      · have pos : (0 : K) < d ^ 2 - 2 := by grind
        have hp := OrderedRing.mul_pos pos pos
        grind
    have hpos3 : (0 : K) < d ^ 2 * (d ^ 2 - 1) ^ 2 * (d ^ 2 - 2) ^ 2 * (d ^ 2 + d - 1) := by
      have hp1 := OrderedRing.mul_pos hsq_pos hdiff_sq_pos
      have hp2 := OrderedRing.mul_pos hp1 hplus_pos
      grind
    have hneg_all :
        d ^ 2 * (d ^ 2 - 1) ^ 2 * (d ^ 2 - 2) ^ 2 * (d ^ 2 - d - 1) * (d ^ 2 + d - 1) < 0 := by
      have hneg_prod :
          (d ^ 2 * (d ^ 2 - 1) ^ 2 * (d ^ 2 - 2) ^ 2 * (d ^ 2 + d - 1)) * (-(d ^ 2 - d - 1)) > 0 :=
        OrderedRing.mul_pos hpos3 (by grind)
      grind
    grind
  refine ⟨hd2_eq, ?_, ?_⟩
  · rw [hd2_eq]; grind
  · rw [hd2_eq]; grind

/-- Translation to the local channel-sign parameter `c = 2 / d² − 1`: throughout `0 < d`, `c < 1`
(`1 < d`), and `(2 − c)² < 5` (`2 − √5 < c`, equivalent to `d < φ`), four-cell positivity forces
`c = 0` and `d² = 2`. -/
theorem four_cell_c_window_selects_zero {K : Type}
    [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [OrderedRing K] [IsCharP K 0]
    (d c : K) (hd0 : 0 < d) (hc : c = 2 / d ^ 2 - 1)
    (hc_upper : c < 1) (hc_lower : (2 - c) ^ 2 < 5)
    (hpsd : ∀ v : Vec14 K, 0 ≤ gram4Quad d v) :
    c = 0 ∧ d ^ 2 = 2 := by
  have hd2_pos : (0 : K) < d ^ 2 := by
    have := OrderedRing.mul_pos hd0 hd0
    grind
  have hd2_ne : d ^ 2 ≠ 0 := by grind
  have h2mc : 2 - c = (3 * d ^ 2 - 2) / d ^ 2 := by grind
  have hd2_gt1 : (1 : K) < d ^ 2 := by
    have h1mc : (0 : K) < 1 - c := by grind
    have h1mc_eq : 1 - c = 2 * (d ^ 2 - 1) / d ^ 2 := by grind
    have hnum : (0 : K) < 2 * (d ^ 2 - 1) := by
      have hp := OrderedRing.mul_pos h1mc hd2_pos
      grind
    grind
  have hd1 : 1 < d := by
    apply Classical.byContradiction
    intro hle
    have hd_le1 : d ≤ 1 := by grind
    have hmul1 : d * d ≤ d * 1 := OrderedRing.mul_le_mul_of_nonneg_left hd_le1 (by grind)
    grind
  have hd4_neg : d ^ 4 - 3 * d ^ 2 + 1 < 0 := by
    have hsq_lt : ((3 * d ^ 2 - 2) / d ^ 2) ^ 2 < 5 := by
      rw [← h2mc]; exact hc_lower
    have hd4_pos : (0 : K) < d ^ 4 := by
      have := OrderedRing.mul_pos hd2_pos hd2_pos
      grind
    have hmul := OrderedRing.mul_lt_mul_of_pos_right hsq_lt hd4_pos
    have hident : ((3 * d ^ 2 - 2) / d ^ 2) ^ 2 * d ^ 4 = (3 * d ^ 2 - 2) ^ 2 := by grind
    rw [hident] at hmul
    grind
  have hdphi : d ^ 2 < d + 1 := by
    have hplus : (0 : K) < d ^ 2 + d - 1 := by grind
    apply Classical.byContradiction
    intro hge
    have hnn : (0 : K) ≤ d ^ 2 - d - 1 := by grind
    have hprod_nn : (0 : K) ≤ (d ^ 2 - d - 1) * (d ^ 2 + d - 1) :=
      OrderedRing.mul_nonneg hnn (by grind)
    grind
  have hsel := four_cell_psd_selects_ising d hd1 hdphi hpsd
  exact ⟨by rw [hc, hsel.1]; grind, hsel.1⟩

/-! ## 5. Converse at `d² = 2`: exact 8-square factorization, rank 8, and 6-dimensional radical -/

/-- Integer-cleared `8` triangular linear forms (`4 · f_k`), completely division-free so polynomial
identities hold over any `[CommRing R]` with `d ^ 2 = 2`! -/
def isingForms4 {R : Type} [CommRing R] (d : R) (v : Vec14 R) :
    R × R × R × R × R × R × R × R :=
  ( 4 * v.x0 + 2 * d * v.x1 + 2 * d * v.x2 + 2 * v.x3 + 2 * d * v.x4 + 2 * d * v.x5 +
      2 * v.x6 + 2 * v.x7 + 2 * d * v.x8 + d * v.x9 + 2 * v.x10 +
      2 * v.x11 + 2 * d * v.x12 + 2 * v.x13,
    4 * v.x1 + 2 * d * v.x3 + 2 * d * v.x6 + 2 * v.x9 + 2 * d * v.x11,
    4 * v.x2 + 2 * d * v.x3 + 2 * d * v.x7 + 2 * v.x9 + 2 * d * v.x13,
    4 * v.x3 + 4 * d * v.x4 + 2 * d * v.x9 + 4 * v.x10,
    4 * v.x5 + 2 * d * v.x6 + 2 * d * v.x7 + 2 * v.x9 + 2 * d * v.x10,
    4 * v.x6 + 2 * d * v.x9 + 4 * v.x13,
    4 * v.x7 + 4 * d * v.x8 + 2 * d * v.x9 + 4 * v.x11,
    4 * v.x9 + 4 * d * v.x10 + 4 * d * v.x11 + 8 * v.x12 + 4 * d * v.x13 )

theorem gram4_ising_sos_cleared {R : Type} [CommRing R]
    (d : R) (hd : d ^ 2 = 2) (v : Vec14 R) :
    let (F0, F1, F2, F3, F4, F5, F6, F7) := isingForms4 d v
    32 * gram4Explicit d v =
      8 * F0 ^ 2 + 4 * F1 ^ 2 + 4 * F2 ^ 2 + 2 * F3 ^ 2 +
      4 * F4 ^ 2 + 2 * F5 ^ 2 + 2 * F6 ^ 2 + F7 ^ 2 := by
  simp only [isingForms4, gram4Explicit, tableQuad, loopTable8, Vec14.get, List.length, List.range,
    List.range.loop, List.foldr, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  grind

/-- The `8` triangular linear forms on `Vec14 K` diagonalizing `G₄(d)` whenever `d² = 2`. -/
def isingForms {K : Type} [Field K] (d : K) (v : Vec14 K) :
    K × K × K × K × K × K × K × K :=
  ( v.x0 + (d / 2) * v.x1 + (d / 2) * v.x2 + (1 / 2) * v.x3 + (d / 2) * v.x4 + (d / 2) * v.x5 +
      (1 / 2) * v.x6 + (1 / 2) * v.x7 + (d / 2) * v.x8 + (d / 4) * v.x9 + (1 / 2) * v.x10 +
      (1 / 2) * v.x11 + (d / 2) * v.x12 + (1 / 2) * v.x13,
    v.x1 + (d / 2) * v.x3 + (d / 2) * v.x6 + (1 / 2) * v.x9 + (d / 2) * v.x11,
    v.x2 + (d / 2) * v.x3 + (d / 2) * v.x7 + (1 / 2) * v.x9 + (d / 2) * v.x13,
    v.x3 + d * v.x4 + (d / 2) * v.x9 + v.x10,
    v.x5 + (d / 2) * v.x6 + (d / 2) * v.x7 + (1 / 2) * v.x9 + (d / 2) * v.x10,
    v.x6 + (d / 2) * v.x9 + v.x13,
    v.x7 + d * v.x8 + (d / 2) * v.x9 + v.x11,
    v.x9 + d * v.x10 + d * v.x11 + 2 * v.x12 + d * v.x13 )

/-- **Exact rank-8 sum-of-squares decomposition of `G₄(d)` at `d² = 2`:**
the `8` positive pivots are `4, 2, 2, 1, 2, 1, 1, 1/2`. -/
theorem gram4_ising_sos {K : Type} [Field K] [IsCharP K 0]
    (d : K) (hd : d ^ 2 = 2) (v : Vec14 K) :
    let (f0, f1, f2, f3, f4, f5, f6, f7) := isingForms d v
    gram4Quad d v =
      4 * f0 ^ 2 + 2 * f1 ^ 2 + 2 * f2 ^ 2 + f3 ^ 2 +
      2 * f4 ^ 2 + f5 ^ 2 + f6 ^ 2 + (1 / 2) * f7 ^ 2 := by
  rw [gram4Quad_eq_explicit]
  have hc := gram4_ising_sos_cleared d hd v
  rcases hF : isingForms4 d v with ⟨F0, F1, F2, F3, F4, F5, F6, F7⟩
  rcases hf : isingForms d v with ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩
  rw [hF] at hc
  dsimp only at hc ⊢
  have e0 : F0 = 4 * f0 := by
    have := congrArg Prod.fst hF
    have := congrArg Prod.fst hf
    simp only [isingForms4, isingForms] at *; grind
  have e1 : F1 = 4 * f1 := by
    have := congrArg (fun p => p.2.1) hF
    have := congrArg (fun p => p.2.1) hf
    simp only [isingForms4, isingForms] at *; grind
  have e2 : F2 = 4 * f2 := by
    have := congrArg (fun p => p.2.2.1) hF
    have := congrArg (fun p => p.2.2.1) hf
    simp only [isingForms4, isingForms] at *; grind
  have e3 : F3 = 4 * f3 := by
    have := congrArg (fun p => p.2.2.2.1) hF
    have := congrArg (fun p => p.2.2.2.1) hf
    simp only [isingForms4, isingForms] at *; grind
  have e4 : F4 = 4 * f4 := by
    have := congrArg (fun p => p.2.2.2.2.1) hF
    have := congrArg (fun p => p.2.2.2.2.1) hf
    simp only [isingForms4, isingForms] at *; grind
  have e5 : F5 = 4 * f5 := by
    have := congrArg (fun p => p.2.2.2.2.2.1) hF
    have := congrArg (fun p => p.2.2.2.2.2.1) hf
    simp only [isingForms4, isingForms] at *; grind
  have e6 : F6 = 4 * f6 := by
    have := congrArg (fun p => p.2.2.2.2.2.2.1) hF
    have := congrArg (fun p => p.2.2.2.2.2.2.1) hf
    simp only [isingForms4, isingForms] at *; grind
  have e7 : F7 = 4 * f7 := by
    have := congrArg (fun p => p.2.2.2.2.2.2.2) hF
    have := congrArg (fun p => p.2.2.2.2.2.2.2) hf
    simp only [isingForms4, isingForms] at *; grind
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at hc
  grind

theorem sq_nonneg_field {K : Type}
    [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
    (x : K) : 0 ≤ x ^ 2 := by
  by_cases hx : x = 0
  · subst hx; grind
  · by_cases hneg : x < 0
    · have pos : 0 < -x := by grind
      have hp := OrderedRing.mul_pos pos pos
      grind
    · have pos : 0 < x := by grind
      have hp := OrderedRing.mul_pos pos pos
      grind

theorem sq_eq_zero_iff_field {K : Type}
    [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
    (x : K) : x ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    by_cases hneg : x < 0
    · have pos : 0 < -x := by grind
      have hp := OrderedRing.mul_pos pos pos
      grind
    · have pos : 0 < x := by grind
      have hp := OrderedRing.mul_pos pos pos
      grind
  · rintro rfl; grind

/-- **Biconditional four-cell selection on `1 < d < φ`:**
`G₄(d)` is positive semidefinite **if and only if** `d² = 2`. -/
theorem four_cell_ising_psd_iff {K : Type}
    [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [OrderedRing K] [IsCharP K 0]
    (d : K) (hd1 : 1 < d) (hdphi : d ^ 2 < d + 1) :
    (∀ v : Vec14 K, 0 ≤ gram4Quad d v) ↔ d ^ 2 = 2 := by
  constructor
  · intro hpsd
    exact (four_cell_psd_selects_ising d hd1 hdphi hpsd).1
  · intro hd v
    have hc := gram4_ising_sos_cleared d hd v
    rw [← gram4Quad_eq_explicit] at hc
    rcases hF : isingForms4 d v with ⟨F0, F1, F2, F3, F4, F5, F6, F7⟩
    rw [hF] at hc
    dsimp only at hc
    have h0 := sq_nonneg_field F0
    have h1 := sq_nonneg_field F1
    have h2 := sq_nonneg_field F2
    have h3 := sq_nonneg_field F3
    have h4 := sq_nonneg_field F4
    have h5 := sq_nonneg_field F5
    have h6 := sq_nonneg_field F6
    have h7 := sq_nonneg_field F7
    have h32nn : (0 : K) ≤ 32 * gram4Quad d v := by
      rw [hc]
      grind
    apply Classical.byContradiction
    intro hlt
    have hneg : gram4Quad d v < 0 := by grind
    have h32pos : (0 : K) < 32 := by grind
    have h32neg := OrderedRing.mul_neg_of_pos_of_neg h32pos hneg
    grind

/-- Explicit 6-parameter parameterization of the radical `{v | gram4Quad d v = 0}` at `d² = 2`
by the free coordinates `(x₄, x₈, x₁₀, x₁₁, x₁₂, x₁₃)`. -/
def isingRadicalLift {K : Type} [Field K] (d x4 x8 x10 x11 x12 x13 : K) : Vec14 K :=
  let x9 := -(d * x10 + d * x11 + 2 * x12 + d * x13)
  let x7 := -(d * x8 + (d / 2) * x9 + x11)
  let x6 := -((d / 2) * x9 + x13)
  let x5 := -((d / 2) * x6 + (d / 2) * x7 + (1 / 2) * x9 + (d / 2) * x10)
  let x3 := -(d * x4 + (d / 2) * x9 + x10)
  let x2 := -((d / 2) * x3 + (d / 2) * x7 + (1 / 2) * x9 + (d / 2) * x13)
  let x1 := -((d / 2) * x3 + (d / 2) * x6 + (1 / 2) * x9 + (d / 2) * x11)
  let x0 := -((d / 2) * x1 + (d / 2) * x2 + (1 / 2) * x3 + (d / 2) * x4 + (d / 2) * x5 +
      (1 / 2) * x6 + (1 / 2) * x7 + (d / 2) * x8 + (d / 4) * x9 + (1 / 2) * x10 +
      (1 / 2) * x11 + (d / 2) * x12 + (1 / 2) * x13)
  ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩

/-- Over an ordered field with `d² = 2`, `gram4Quad d v = 0` holds **if and only if** `v` lies in
the `6`-parameter subspace `isingRadicalLift d v.x4 v.x8 v.x10 v.x11 v.x12 v.x13` (confirming rank
`14 − 6 = 8`). -/
theorem gram4_ising_radical_six {K : Type}
    [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [OrderedRing K] [IsCharP K 0]
    (d : K) (hd : d ^ 2 = 2) (v : Vec14 K) :
    gram4Quad d v = 0 ↔ v = isingRadicalLift d v.x4 v.x8 v.x10 v.x11 v.x12 v.x13 := by
  have hc := gram4_ising_sos_cleared d hd v
  rw [← gram4Quad_eq_explicit] at hc
  constructor
  · intro hz
    rcases hF : isingForms4 d v with ⟨F0, F1, F2, F3, F4, F5, F6, F7⟩
    rw [hF] at hc
    dsimp only at hc
    have h0 := sq_nonneg_field F0
    have h1 := sq_nonneg_field F1
    have h2 := sq_nonneg_field F2
    have h3 := sq_nonneg_field F3
    have h4 := sq_nonneg_field F4
    have h5 := sq_nonneg_field F5
    have h6 := sq_nonneg_field F6
    have h7 := sq_nonneg_field F7
    have h32z :
        8 * F0 ^ 2 + 4 * F1 ^ 2 + 4 * F2 ^ 2 + 2 * F3 ^ 2 +
        4 * F4 ^ 2 + 2 * F5 ^ 2 + 2 * F6 ^ 2 + F7 ^ 2 = 0 := by
      rw [← hc, hz]; grind
    have s0 : F0 ^ 2 = 0 := by grind
    have s1 : F1 ^ 2 = 0 := by grind
    have s2 : F2 ^ 2 = 0 := by grind
    have s3 : F3 ^ 2 = 0 := by grind
    have s4 : F4 ^ 2 = 0 := by grind
    have s5 : F5 ^ 2 = 0 := by grind
    have s6 : F6 ^ 2 = 0 := by grind
    have s7 : F7 ^ 2 = 0 := by grind
    have z0 : F0 = 0 := (sq_eq_zero_iff_field F0).mp s0
    have z1 : F1 = 0 := (sq_eq_zero_iff_field F1).mp s1
    have z2 : F2 = 0 := (sq_eq_zero_iff_field F2).mp s2
    have z3 : F3 = 0 := (sq_eq_zero_iff_field F3).mp s3
    have z4 : F4 = 0 := (sq_eq_zero_iff_field F4).mp s4
    have z5 : F5 = 0 := (sq_eq_zero_iff_field F5).mp s5
    have z6 : F6 = 0 := (sq_eq_zero_iff_field F6).mp s6
    have z7 : F7 = 0 := (sq_eq_zero_iff_field F7).mp s7
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩ := v
    have e0 : 4 * x0 + 2 * d * x1 + 2 * d * x2 + 2 * x3 + 2 * d * x4 + 2 * d * x5 +
        2 * x6 + 2 * x7 + 2 * d * x8 + d * x9 + 2 * x10 + 2 * x11 + 2 * d * x12 + 2 * x13 = 0 := by
      have := congrArg Prod.fst hF; dsimp [isingForms4] at this; rw [this, z0]
    have e1 : 4 * x1 + 2 * d * x3 + 2 * d * x6 + 2 * x9 + 2 * d * x11 = 0 := by
      have := congrArg (fun p => p.2.1) hF; dsimp [isingForms4] at this; rw [this, z1]
    have e2 : 4 * x2 + 2 * d * x3 + 2 * d * x7 + 2 * x9 + 2 * d * x13 = 0 := by
      have := congrArg (fun p => p.2.2.1) hF; dsimp [isingForms4] at this; rw [this, z2]
    have e3 : 4 * x3 + 4 * d * x4 + 2 * d * x9 + 4 * x10 = 0 := by
      have := congrArg (fun p => p.2.2.2.1) hF; dsimp [isingForms4] at this; rw [this, z3]
    have e4 : 4 * x5 + 2 * d * x6 + 2 * d * x7 + 2 * x9 + 2 * d * x10 = 0 := by
      have := congrArg (fun p => p.2.2.2.2.1) hF; dsimp [isingForms4] at this; rw [this, z4]
    have e5 : 4 * x6 + 2 * d * x9 + 4 * x13 = 0 := by
      have := congrArg (fun p => p.2.2.2.2.2.1) hF; dsimp [isingForms4] at this; rw [this, z5]
    have e6 : 4 * x7 + 4 * d * x8 + 2 * d * x9 + 4 * x11 = 0 := by
      have := congrArg (fun p => p.2.2.2.2.2.2.1) hF; dsimp [isingForms4] at this; rw [this, z6]
    have e7 : 4 * x9 + 4 * d * x10 + 4 * d * x11 + 8 * x12 + 4 * d * x13 = 0 := by
      have := congrArg (fun p => p.2.2.2.2.2.2.2) hF; dsimp [isingForms4] at this; rw [this, z7]
    have rx9 : x9 = -(d * x10 + d * x11 + 2 * x12 + d * x13) := by
      clear hc hF hz h0 h1 h2 h3 h4 h5 h6 h7 h32z s0 s1 s2 s3 s4 s5 s6 s7 z0 z1 z2 z3 z4 z5 z6 z7
        e0 e1 e2 e3 e4 e5 e6
      grind
    have rx7 : x7 = -(d * x8 + (d / 2) * x9 + x11) := by
      clear hc hF hz h0 h1 h2 h3 h4 h5 h6 h7 h32z s0 s1 s2 s3 s4 s5 s6 s7 z0 z1 z2 z3 z4 z5 z6 z7
        e0 e1 e2 e3 e4 e5 e7 rx9
      grind
    have rx6 : x6 = -((d / 2) * x9 + x13) := by
      clear hc hF hz h0 h1 h2 h3 h4 h5 h6 h7 h32z s0 s1 s2 s3 s4 s5 s6 s7 z0 z1 z2 z3 z4 z5 z6 z7
        e0 e1 e2 e3 e4 e6 e7 rx9 rx7
      grind
    have rx5 : x5 = -((d / 2) * x6 + (d / 2) * x7 + (1 / 2) * x9 + (d / 2) * x10) := by
      clear hc hF hz h0 h1 h2 h3 h4 h5 h6 h7 h32z s0 s1 s2 s3 s4 s5 s6 s7 z0 z1 z2 z3 z4 z5 z6 z7
        e0 e1 e2 e3 e5 e6 e7 rx9 rx7 rx6
      grind
    have rx3 : x3 = -(d * x4 + (d / 2) * x9 + x10) := by
      clear hc hF hz h0 h1 h2 h3 h4 h5 h6 h7 h32z s0 s1 s2 s3 s4 s5 s6 s7 z0 z1 z2 z3 z4 z5 z6 z7
        e0 e1 e2 e4 e5 e6 e7 rx9 rx7 rx6 rx5
      grind
    have rx2 : x2 = -((d / 2) * x3 + (d / 2) * x7 + (1 / 2) * x9 + (d / 2) * x13) := by
      clear hc hF hz h0 h1 h2 h3 h4 h5 h6 h7 h32z s0 s1 s2 s3 s4 s5 s6 s7 z0 z1 z2 z3 z4 z5 z6 z7
        e0 e1 e3 e4 e5 e6 e7 rx9 rx7 rx6 rx5 rx3
      grind
    have rx1 : x1 = -((d / 2) * x3 + (d / 2) * x6 + (1 / 2) * x9 + (d / 2) * x11) := by
      clear hc hF hz h0 h1 h2 h3 h4 h5 h6 h7 h32z s0 s1 s2 s3 s4 s5 s6 s7 z0 z1 z2 z3 z4 z5 z6 z7
        e0 e2 e3 e4 e5 e6 e7 rx9 rx7 rx6 rx5 rx3 rx2
      grind
    have rx0 : x0 = -((d / 2) * x1 + (d / 2) * x2 + (1 / 2) * x3 + (d / 2) * x4 + (d / 2) * x5 +
        (1 / 2) * x6 + (1 / 2) * x7 + (d / 2) * x8 + (d / 4) * x9 + (1 / 2) * x10 +
        (1 / 2) * x11 + (d / 2) * x12 + (1 / 2) * x13) := by
      clear hc hF hz h0 h1 h2 h3 h4 h5 h6 h7 h32z s0 s1 s2 s3 s4 s5 s6 s7 z0 z1 z2 z3 z4 z5 z6 z7
        e1 e2 e3 e4 e5 e6 e7 rx9 rx7 rx6 rx5 rx3 rx2 rx1
      grind
    dsimp only [isingRadicalLift]
    rw [← rx9, ← rx7, ← rx6, ← rx5, ← rx3, ← rx2, ← rx1, ← rx0]
  · intro hv
    rw [hv]
    let u := isingRadicalLift d v.x4 v.x8 v.x10 v.x11 v.x12 v.x13
    change gram4Quad d u = 0
    have hcu := gram4_ising_sos_cleared d hd u
    rw [← gram4Quad_eq_explicit] at hcu
    rcases hFu : isingForms4 d u with ⟨F0, F1, F2, F3, F4, F5, F6, F7⟩
    rw [hFu] at hcu
    dsimp only at hcu
    have z7 : F7 = 0 := by
      have h := congrArg (fun p => p.2.2.2.2.2.2.2) hFu
      clear hc hv hcu hFu
      dsimp only [isingForms4, u, isingRadicalLift] at h
      rw [← h]; grind
    have z6 : F6 = 0 := by
      have h := congrArg (fun p => p.2.2.2.2.2.2.1) hFu
      clear hc hv hcu hFu z7
      dsimp only [isingForms4, u, isingRadicalLift] at h
      rw [← h]; grind
    have z5 : F5 = 0 := by
      have h := congrArg (fun p => p.2.2.2.2.2.1) hFu
      clear hc hv hcu hFu z7 z6
      dsimp only [isingForms4, u, isingRadicalLift] at h
      rw [← h]; grind
    have z4 : F4 = 0 := by
      have h := congrArg (fun p => p.2.2.2.2.1) hFu
      clear hc hv hcu hFu z7 z6 z5
      dsimp only [isingForms4, u, isingRadicalLift] at h
      rw [← h]; grind
    have z3 : F3 = 0 := by
      have h := congrArg (fun p => p.2.2.2.1) hFu
      clear hc hv hcu hFu z7 z6 z5 z4
      dsimp only [isingForms4, u, isingRadicalLift] at h
      rw [← h]; grind
    have z2 : F2 = 0 := by
      have h := congrArg (fun p => p.2.2.1) hFu
      clear hc hv hcu hFu z7 z6 z5 z4 z3
      dsimp only [isingForms4, u, isingRadicalLift] at h
      rw [← h]; grind
    have z1 : F1 = 0 := by
      have h := congrArg (fun p => p.2.1) hFu
      clear hc hv hcu hFu z7 z6 z5 z4 z3 z2
      dsimp only [isingForms4, u, isingRadicalLift] at h
      rw [← h]; grind
    have z0 : F0 = 0 := by
      have h := congrArg Prod.fst hFu
      clear hc hv hcu hFu z7 z6 z5 z4 z3 z2 z1
      dsimp only [isingForms4, u, isingRadicalLift] at h
      rw [← h]; grind
    rw [z0, z1, z2, z3, z4, z5, z6, z7] at hcu
    clear hc hv hFu z0 z1 z2 z3 z4 z5 z6 z7
    grind

/-! ## 6. Why the fourth cell matters: `d = 3/2` passes two and three cells, fails four cells -/

/-- The `14`-component integer vector `32 · w(3/2)` witnessing `vᵀ G₄(3/2) v = −2475/16 < 0`. -/
def witnessThreeHalves : Vec14 Rat :=
  ⟨108, -72, -50, 60, -40, -72, 48, 60, -40, -90, 60, 60, -50, 15⟩

/-- At `d = 3/2` (`c = −1/9`), the two-cell Gram quadratic form has exact positive pivots `9/4`
and `5/4`. -/
theorem three_halves_gram2_sos (x0 x1 : Rat) :
    gram2Quad (3 / 2) x0 x1 = (9 / 4) * (x0 + (2 / 3) * x1) ^ 2 + (5 / 4) * x1 ^ 2 := by
  simp only [gram2Quad, tableQuad, loopTable_four, List.length, List.range, List.range.loop,
    List.foldr, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  grind

/-- At `d = 3/2`, the three-cell Gram quadratic form has exact positive pivots
`27/8, 15/8, 15/8, 25/24, 3/8`. -/
theorem three_halves_gram3_sos (v : Vec5 Rat) :
    gram3Quad (3 / 2) v =
      (27 / 8) * (v.x0 + (2 / 3) * v.x1 + (2 / 3) * v.x2 + (4 / 9) * v.x3 + (2 / 3) * v.x4) ^ 2 +
      (15 / 8) * (v.x1 + (2 / 3) * v.x3) ^ 2 +
      (15 / 8) * (v.x2 + (2 / 3) * v.x3) ^ 2 +
      (25 / 24) * (v.x3 + (6 / 5) * v.x4) ^ 2 +
      (3 / 8) * v.x4 ^ 2 := by
  simp only [gram3Quad, tableQuad, loops_table_six, Vec5.get, List.length, List.range,
    List.range.loop, List.foldr, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  grind

/-- **Exact separation between three-cell and four-cell positivity at `d = 3/2`:**
* `1 < 3/2` and `(3/2)² < 3/2 + 1` (`d = 3/2` lies strictly in `(1, φ)`),
* `G₂(3/2)` is strictly positive definite (`0 ≤ gram2Quad (3/2) x0 x1`, vanishing iff `x0 = x1 = 0`),
* `G₃(3/2)` is strictly positive definite (`0 ≤ gram3Quad (3/2) v`, vanishing iff `v = 0`),
* `G₄(3/2)` takes the negative value `−2475 / 16` on `witnessThreeHalves`. -/
theorem three_halves_separates_three_from_four_cells :
    ((1 : Rat) < 3 / 2 ∧ (3 / 2 : Rat) ^ 2 < 3 / 2 + 1 ∧ gramC (3 / 2) = -1 / 9) ∧
    (∀ x0 x1 : Rat, 0 ≤ gram2Quad (3 / 2) x0 x1 ∧
      (gram2Quad (3 / 2) x0 x1 = 0 ↔ x0 = 0 ∧ x1 = 0)) ∧
    (∀ v : Vec5 Rat, 0 ≤ gram3Quad (3 / 2) v ∧
      (gram3Quad (3 / 2) v = 0 ↔ v = ⟨0, 0, 0, 0, 0⟩)) ∧
    gram4Quad (3 / 2) witnessThreeHalves = -2475 / 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by grind, by grind, ?_⟩
    rw [gramC_eq (3 / 2) (by grind)]
    grind
  · intro x0 x1
    rw [three_halves_gram2_sos]
    have h0 := sq_nonneg_field (x0 + (2 / 3) * x1)
    have h1 := sq_nonneg_field x1
    have hnn : (0 : Rat) ≤ (9 / 4) * (x0 + (2 / 3) * x1) ^ 2 + (5 / 4) * x1 ^ 2 := by
      have : (0 : Rat) ≤ 9 * (x0 + (2 / 3) * x1) ^ 2 + 5 * x1 ^ 2 := by grind
      grind
    refine ⟨hnn, ?_⟩
    constructor
    · intro hz
      have h4z : 9 * (x0 + (2 / 3) * x1) ^ 2 + 5 * x1 ^ 2 = 0 := by grind
      have z1 : x1 = 0 := (sq_eq_zero_iff_field x1).mp (by grind)
      have z0 : x0 + (2 / 3) * x1 = 0 := (sq_eq_zero_iff_field (x0 + (2 / 3) * x1)).mp (by grind)
      grind
    · rintro ⟨rfl, rfl⟩; grind
  · intro v
    rw [three_halves_gram3_sos]
    generalize hg0 : v.x0 + (2 / 3) * v.x1 + (2 / 3) * v.x2 + (4 / 9) * v.x3 + (2 / 3) * v.x4 = g0
    generalize hg1 : v.x1 + (2 / 3) * v.x3 = g1
    generalize hg2 : v.x2 + (2 / 3) * v.x3 = g2
    generalize hg3 : v.x3 + (6 / 5) * v.x4 = g3
    generalize hg4 : v.x4 = g4
    have h0 := sq_nonneg_field g0
    have h1 := sq_nonneg_field g1
    have h2 := sq_nonneg_field g2
    have h3 := sq_nonneg_field g3
    have h4 := sq_nonneg_field g4
    have h24 : (0 : Rat) ≤ 81 * g0 ^ 2 + 45 * g1 ^ 2 + 45 * g2 ^ 2 + 25 * g3 ^ 2 + 9 * g4 ^ 2 := by
      grind
    refine ⟨by grind, ?_⟩
    constructor
    · intro hz
      have h24z : 81 * g0 ^ 2 + 45 * g1 ^ 2 + 45 * g2 ^ 2 + 25 * g3 ^ 2 + 9 * g4 ^ 2 = 0 := by
        grind
      have s0 : g0 ^ 2 = 0 := by
        clear hg0 hg1 hg2 hg3 hg4 hz; grind
      have s1 : g1 ^ 2 = 0 := by
        clear hg0 hg1 hg2 hg3 hg4 hz; grind
      have s2 : g2 ^ 2 = 0 := by
        clear hg0 hg1 hg2 hg3 hg4 hz; grind
      have s3 : g3 ^ 2 = 0 := by
        clear hg0 hg1 hg2 hg3 hg4 hz; grind
      have s4 : g4 ^ 2 = 0 := by
        clear hg0 hg1 hg2 hg3 hg4 hz; grind
      have z0 : g0 = 0 := (sq_eq_zero_iff_field g0).mp s0
      have z1 : g1 = 0 := (sq_eq_zero_iff_field g1).mp s1
      have z2 : g2 = 0 := (sq_eq_zero_iff_field g2).mp s2
      have z3 : g3 = 0 := (sq_eq_zero_iff_field g3).mp s3
      have z4 : g4 = 0 := (sq_eq_zero_iff_field g4).mp s4
      subst z0 z1 z2 z3 z4
      obtain ⟨x0, x1, x2, x3, x4⟩ := v
      simp only [Vec5.mk.injEq] at hg0 hg1 hg2 hg3 hg4 ⊢
      grind
    · rintro rfl
      subst hg0 hg1 hg2 hg3 hg4
      grind
  · rw [gram4Quad_eq_explicit]
    simp only [gram4Explicit, tableQuad, loopTable8, witnessThreeHalves, Vec14.get, List.length,
      List.range, List.range.loop, List.foldr, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    grind

/-! ## 7. Product of the 14 rational `LDLᵀ` pivots equals the four-cell determinant polynomial -/

/-- Product of the `14` rational `LDLᵀ` pivots of `G₄(d)` equals
`d¹⁴ (d² − 1)¹³ (d² − 2)⁶ (d⁴ − 3d² + 1)` whenever `d ≠ 0` and `d² ≠ 1`. -/
theorem gram4_pivots_product {K : Type} [Field K] [IsCharP K 0]
    (d : K) (hd0 : d ≠ 0) (hd1 : d ^ 2 - 1 ≠ 0) :
    let s := d ^ 2 - 1
    (d ^ 4) *
      (d ^ 2 * s) *
      (d ^ 2 * s) *
      (s ^ 2) *
      (d ^ 2 * (d ^ 2 - 2)) *
      (d ^ 2 * s) *
      (s ^ 2) *
      (s ^ 2) *
      (d ^ 2 * (d ^ 2 - 2)) *
      (s ^ 3 / d ^ 2) *
      (s * (d ^ 2 - 2)) *
      (s * (d ^ 2 - 2)) *
      (d ^ 2 * (d ^ 2 - 2) ^ 2 / s) *
      (d ^ 4 - 3 * d ^ 2 + 1) =
    d ^ 14 * (d ^ 2 - 1) ^ 13 * (d ^ 2 - 2) ^ 6 * (d ^ 4 - 3 * d ^ 2 + 1) := by
  dsimp only
  have hd2 : d ^ 2 ≠ 0 := by grind
  have h1 : (d ^ 2 - 1) ^ 3 / d ^ 2 * (d ^ 2 * ((d ^ 2 - 2) ^ 2) / (d ^ 2 - 1)) =
      (d ^ 2 - 1) ^ 2 * (d ^ 2 - 2) ^ 2 := by grind
  have hclears :
      ((d ^ 4) *
        (d ^ 2 * (d ^ 2 - 1)) *
        (d ^ 2 * (d ^ 2 - 1)) *
        ((d ^ 2 - 1) ^ 2) *
        (d ^ 2 * (d ^ 2 - 2)) *
        (d ^ 2 * (d ^ 2 - 1)) *
        ((d ^ 2 - 1) ^ 2) *
        ((d ^ 2 - 1) ^ 2) *
        (d ^ 2 * (d ^ 2 - 2)) *
        ((d ^ 2 - 1) ^ 3 / d ^ 2) *
        ((d ^ 2 - 1) * (d ^ 2 - 2)) *
        ((d ^ 2 - 1) * (d ^ 2 - 2)) *
        (d ^ 2 * (d ^ 2 - 2) ^ 2 / (d ^ 2 - 1)) *
        (d ^ 4 - 3 * d ^ 2 + 1)) * (d ^ 2 * (d ^ 2 - 1)) =
      (d ^ 14 * (d ^ 2 - 1) ^ 13 * (d ^ 2 - 2) ^ 6 * (d ^ 4 - 3 * d ^ 2 + 1)) *
        (d ^ 2 * (d ^ 2 - 1)) := by
    have hstep1 :
        ((d ^ 2 - 1) ^ 3 / d ^ 2) * d ^ 2 = (d ^ 2 - 1) ^ 3 := by grind
    have hstep2 :
        (d ^ 2 * (d ^ 2 - 2) ^ 2 / (d ^ 2 - 1)) * (d ^ 2 - 1) = d ^ 2 * (d ^ 2 - 2) ^ 2 := by grind
    calc
      ((d ^ 4) *
        (d ^ 2 * (d ^ 2 - 1)) *
        (d ^ 2 * (d ^ 2 - 1)) *
        ((d ^ 2 - 1) ^ 2) *
        (d ^ 2 * (d ^ 2 - 2)) *
        (d ^ 2 * (d ^ 2 - 1)) *
        ((d ^ 2 - 1) ^ 2) *
        ((d ^ 2 - 1) ^ 2) *
        (d ^ 2 * (d ^ 2 - 2)) *
        ((d ^ 2 - 1) ^ 3 / d ^ 2) *
        ((d ^ 2 - 1) * (d ^ 2 - 2)) *
        ((d ^ 2 - 1) * (d ^ 2 - 2)) *
        (d ^ 2 * (d ^ 2 - 2) ^ 2 / (d ^ 2 - 1)) *
        (d ^ 4 - 3 * d ^ 2 + 1)) * (d ^ 2 * (d ^ 2 - 1))
        = (d ^ 4) *
            (d ^ 2 * (d ^ 2 - 1)) *
            (d ^ 2 * (d ^ 2 - 1)) *
            ((d ^ 2 - 1) ^ 2) *
            (d ^ 2 * (d ^ 2 - 2)) *
            (d ^ 2 * (d ^ 2 - 1)) *
            ((d ^ 2 - 1) ^ 2) *
            ((d ^ 2 - 1) ^ 2) *
            (d ^ 2 * (d ^ 2 - 2)) *
            (((d ^ 2 - 1) ^ 3 / d ^ 2) * d ^ 2) *
            ((d ^ 2 - 1) * (d ^ 2 - 2)) *
            ((d ^ 2 - 1) * (d ^ 2 - 2)) *
            ((d ^ 2 * (d ^ 2 - 2) ^ 2 / (d ^ 2 - 1)) * (d ^ 2 - 1)) *
            (d ^ 4 - 3 * d ^ 2 + 1) := by grind
      _ = (d ^ 14 * (d ^ 2 - 1) ^ 13 * (d ^ 2 - 2) ^ 6 * (d ^ 4 - 3 * d ^ 2 + 1)) *
            (d ^ 2 * (d ^ 2 - 1)) := by
            rw [hstep1, hstep2]
            grind
  have hdenom : d ^ 2 * (d ^ 2 - 1) ≠ 0 := by grind
  grind

end ObeliskV6.Bridges.PairingSelection
