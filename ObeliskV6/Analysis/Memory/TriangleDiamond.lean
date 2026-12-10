import Mathlib
import Obelisk.Readings.Dynamics.MemoryCost

/-!
# No triangle in the square holds the diamond above contrast `2/3`

Mathlib, over `ℚ`. Continues `Obelisk.Readings.Dynamics.Closure` (`triangle_holds_diamond`: the
triangle `(−1, −1), (1, −1/3), (−1/3, 1)` holds the diamond at `λ = 2/3`) and uses the response
means of `Obelisk.Readings.Dynamics.MemoryCost` (`Holds`). The reading is the static response table
of four preparations `±X, ±Z` at contrast `λ` read by two probes: a classical model with `n` states
gives each state a pair of response means in the square `[−1, 1]²` and prepares each diamond point
`(±λ, 0), (0, ±λ)` as a mixture of the states.

**Proved.**
* `triangle_bound`: three states in the square whose mixtures give the four diamond points force
  `λ ≤ 2/3`.
* `three_states_iff`: for `0 ≤ λ`, three states carry the four preparations exactly when
  `λ ≤ 2/3` (the converse by the triangle of `Closure`, shrunk toward its centre point).

**The proof.** The three states are not collinear (`MemoryCost.diamond_nondegenerate`), and every
diamond point is a mixture of them, so every diamond point lies on the inner side of each edge: its
signed area against the edge is its weight times the triangle's signed area (`area0`, `area1`,
`area2`); after ordering the vertices this is `Inside`. Each of the four extreme directions
`±x, ±y` is reached by some vertex; three vertices and four directions force one vertex to be
extreme in two adjacent directions (the two opposite ones would need `λ ≤ −λ`). A quarter turn of
the plane keeps the square, the diamond and every signed area (`inside_rot`), and a cyclic
relabelling keeps `Inside` (`inside_cycle`), so that vertex can be taken first and lowest in both
coordinates. Then four exact rational certificates (`core_x2_y3`, `core_x3_y2`, `core_x2_y2`,
`core_x3_y3`, one for each way the other two vertices share the remaining directions) write
`λ (2/3 − λ)` as a sum of products of the hypotheses with nonnegative rational coefficients
(`ring` checks each identity). The coefficients were found by linear programming and are exact.

This is the threshold of the boundary-memory report BM-001: with all retained state counted, the
classical memory cost of the four-preparation table is three states exactly up to contrast `2/3`
and four above (four always suffice: `MemoryCost.four_states_suffice` holds the diamond at every
`λ ≤ 1`).
-/

namespace ObeliskV6.Analysis.Memory.TriangleDiamond

open Obelisk Obelisk.Readings.Dynamics Obelisk.Readings.Dynamics.MemoryCost

/-- The determinant of two plane vectors. -/
def det2 (u w : ℚ × ℚ) : ℚ := u.1 * w.2 - u.2 * w.1

/-- `u − w`. -/
def sub2 (u w : ℚ × ℚ) : ℚ × ℚ := (u.1 - w.1, u.2 - w.2)

/-- `d` is on the inner side of the three edges of `u v w`. -/
def Edges (u v w d : ℚ × ℚ) : Prop :=
  0 ≤ det2 (sub2 v d) (sub2 w d) ∧ 0 ≤ det2 (sub2 w d) (sub2 u d) ∧ 0 ≤ det2 (sub2 u d) (sub2 v d)

/-- The four diamond points at contrast `l` are inside the triangle `u v w`. -/
def Inside (l : ℚ) (u v w : ℚ × ℚ) : Prop :=
  Edges u v w (l, 0) ∧ Edges u v w (-l, 0) ∧ Edges u v w (0, l) ∧ Edges u v w (0, -l)

/-- Three points in the square. -/
def Box (a1 b1 a2 b2 a3 b3 : ℚ) : Prop :=
  -1 ≤ a1 ∧ a1 ≤ 1 ∧ -1 ≤ b1 ∧ b1 ≤ 1 ∧ -1 ≤ a2 ∧ a2 ≤ 1 ∧ -1 ≤ b2 ∧ b2 ≤ 1 ∧
    -1 ≤ a3 ∧ a3 ≤ 1 ∧ -1 ≤ b3 ∧ b3 ≤ 1

/-! ## 1. The four certificates -/

set_option maxHeartbeats 4000000 in
private theorem core_x2_y3 (a1 b1 a2 b2 a3 b3 l : ℚ) (hl : 1 / 2 ≤ l)
    (box : Box a1 b1 a2 b2 a3 b3) (hin : Inside l (a1, b1) (a2, b2) (a3, b3))
    (ha1 : a1 ≤ -l) (hb1 : b1 ≤ -l) (hx : l ≤ a2) (hy : l ≤ b3) :
    0 ≤ l * (2 / 3 - l) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := box
  obtain ⟨⟨i1_px, i2_px, i3_px⟩, ⟨i1_mx, i2_mx, i3_mx⟩, ⟨i1_py, i2_py, i3_py⟩, ⟨i1_my, i2_my, i3_my⟩⟩ := hin
  have h_T1mx : 0 ≤ ((a2 - -l) * (b3 - 0) - (b2 - 0) * (a3 - -l)) := i1_mx.trans_eq (by simp only [det2, sub2])
  have h_T1my : 0 ≤ ((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0)) := i1_my.trans_eq (by simp only [det2, sub2])
  have h_T1px : 0 ≤ ((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l)) := i1_px.trans_eq (by simp only [det2, sub2])
  have h_T1py : 0 ≤ ((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0)) := i1_py.trans_eq (by simp only [det2, sub2])
  have h_T2mx : 0 ≤ ((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l)) := i2_mx.trans_eq (by simp only [det2, sub2])
  have h_T2my : 0 ≤ ((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0)) := i2_my.trans_eq (by simp only [det2, sub2])
  have h_T2px : 0 ≤ ((a3 - l) * (b1 - 0) - (b3 - 0) * (a1 - l)) := i2_px.trans_eq (by simp only [det2, sub2])
  have h_T2py : 0 ≤ ((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0)) := i2_py.trans_eq (by simp only [det2, sub2])
  have h_T3mx : 0 ≤ ((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l)) := i3_mx.trans_eq (by simp only [det2, sub2])
  have h_T3my : 0 ≤ ((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)) := i3_my.trans_eq (by simp only [det2, sub2])
  have h_T3px : 0 ≤ ((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l)) := i3_px.trans_eq (by simp only [det2, sub2])
  have h_T3py : 0 ≤ ((a1 - 0) * (b2 - l) - (b1 - l) * (a2 - 0)) := i3_py.trans_eq (by simp only [det2, sub2])
  have h_ga1 : 0 ≤ -l - a1 := by linarith
  have h_gb1 : 0 ≤ -l - b1 := by linarith
  have h_h2l : 0 ≤ 2 * l - 1 := by linarith
  have h_hl : 0 ≤ l := by linarith
  have h_m1a2 : 0 ≤ 1 - a2 := by linarith
  have h_m1a3 : 0 ≤ 1 - a3 := by linarith
  have h_m1b2 : 0 ≤ 1 - b2 := by linarith
  have h_m1b3 : 0 ≤ 1 - b3 := by linarith
  have h_p1a1 : 0 ≤ 1 + a1 := by linarith
  have h_p1a2 : 0 ≤ 1 + a2 := by linarith
  have h_p1a3 : 0 ≤ 1 + a3 := by linarith
  have h_p1b1 : 0 ≤ 1 + b1 := by linarith
  have h_p1b2 : 0 ≤ 1 + b2 := by linarith
  have h_p1b3 : 0 ≤ 1 + b3 := by linarith
  have h_xa2 : 0 ≤ a2 - l := by linarith
  have h_yb3 : 0 ≤ b3 - l := by linarith
  have hs : 0 ≤ (51353 / 11999040 : ℚ) * ((1 + b2) * (((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0)))) + (224209 / 4499640 : ℚ) * ((2 * l - 1) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (43903 / 1499880 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l)))) + (1461 / 249980 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l)))) + (2053 / 51720 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (1598 / 187485 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (9953 / 1499880 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b1) * (1 + a2)) + (4529 / 1499880 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b1) * (1 - a3)) + (2071 / 99992 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b1) * (1 + b3)) + (199 / 68960 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - a2) * (1 - b2)) + (199 / 68960 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a2) * (1 - b2)) + (14165 / 1199904 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a2) * (2 * l - 1)) + (1063 / 51720 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a2) * (-l - a1)) + (73 / 999920 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - b2) * (1 - a3)) + (91 / 13920 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - a3) * (1 - b3)) + (73 / 1999840 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - a3) * (2 * l - 1)) + (130673 / 11999040 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a3) * (1 - b3)) + (52231 / 11999040 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a3) * (1 + b3)) + (38899 / 2999760 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - b3) * (2 * l - 1)) + (139343 / 5999520 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b3) * (2 * l - 1)) + (2417 / 51720 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b3) * (-l - a1)) + (4529 / 2999760 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (l) * (2 * l - 1)) + (2659 / 599952 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (2 * l - 1) * (-l - b1)) + (1461 / 249980 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (-l - a1) * (-l - b1)) + (1598 / 187485 : ℚ) * ((((a3 - l) * (b1 - 0) - (b3 - 0) * (a1 - l))) * (1 - a2) * (-l - b1)) + (1461 / 499960 : ℚ) * ((((a3 - l) * (b1 - 0) - (b3 - 0) * (a1 - l))) * (1 - b3) * (a2 - l)) + (1461 / 249980 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + a1) * (1 - b2)) + (1461 / 499960 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 - b3) * (1 - b3)) + (35429 / 1499880 : ℚ) * ((((a2 - -l) * (b3 - 0) - (b2 - 0) * (a3 - -l))) * (1 + a1) * (1 + b1)) + (7 / 696 : ℚ) * ((((a2 - -l) * (b3 - 0) - (b2 - 0) * (a3 - -l))) * (1 - a2) * (-l - a1)) + (26189 / 2999760 : ℚ) * ((((a2 - -l) * (b3 - 0) - (b2 - 0) * (a3 - -l))) * (1 - b3) * (-l - b1)) + (39101 / 1124910 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b1) * (1 + a2)) + (73 / 374970 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b1) * (1 - a3)) + (13657 / 4499640 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b1) * (a2 - l)) + (4237 / 749940 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (1 + a2)) + (3253 / 187485 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (1 + b2)) + (3521 / 599952 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (1 - b3)) + (33779 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (l)) + (31751 / 2249820 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (2 * l - 1)) + (1169 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + a2) * (1 - b2)) + (74411 / 2249820 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + a2) * (2 * l - 1)) + (4529 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - b2) * (1 + a3)) + (35941 / 2999760 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - b2) * (1 + b3)) + (28453 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b2) * (2 * l - 1)) + (4237 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a3) * (2 * l - 1)) + (16391 / 749940 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b3) * (2 * l - 1)) + (42443 / 2249820 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (l) * (2 * l - 1)) + (42443 / 2249820 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (2 * l - 1) * (-l - b1)) + (4237 / 749940 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 + b1) * (a2 - l)) + (1843 / 1499880 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 - a2) * (b3 - l)) + (16973 / 999920 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 - b3) * (a2 - l)) + (5435 / 599952 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 - b3) * (b3 - l)) + (26371 / 1499880 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 - b3) * (-l - a1)) + (7871 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a1) * (1 + a2)) + (8401 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a1) * (1 - b2)) + (28691 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a1) * (1 + b3)) + (13951 / 2999760 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a2) * (2 * l - 1)) + (11067 / 499960 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a2) * (-l - b1)) + (16729 / 5999520 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 - b2) * (1 - a3)) + (28369 / 3999680 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 - b2) * (2 * l - 1)) + (17167 / 5999520 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + b2) * (1 - a3)) + (5703 / 399968 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + b2) * (l)) + (35357 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + b3) * (2 * l - 1)) + (64139 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + b3) * (-l - b1)) + (8401 / 5999520 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (2 * l - 1) * (2 * l - 1)) + (1125 / 199984 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (2 * l - 1) * (-l - a1)) + (4237 / 749940 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (-l - a1) * (-l - b1)) + (4237 / 749940 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + b1) * (1 - a3)) + (4237 / 1499880 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 - a2) * (1 - a2)) + (4237 / 1499880 : ℚ) * ((((a1 - 0) * (b2 - l) - (b1 - l) * (a2 - 0))) * (1 - a2) * (b3 - l)) + (1 / 348 : ℚ) * ((((a1 - 0) * (b2 - l) - (b1 - l) * (a2 - 0))) * (1 - a2) * (-l - b1)) + (1461 / 249980 : ℚ) * ((((a1 - 0) * (b2 - l) - (b1 - l) * (a2 - 0))) * (1 - b3) * (-l - a1)) + (15487 / 499960 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 + a1) * (1 + b1)) + (1817 / 749940 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 - a2) * (-l - a1)) + (557 / 187485 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 - a2) * (-l - b1)) + (44123 / 2999760 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 - b3) * (-l - a1)) + (2009 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 - b3) * (-l - b1)) + (1461 / 249980 : ℚ) * ((((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0))) * (1 + a1) * (b3 - l)) + (64 / 6465 : ℚ) * ((((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0))) * (1 - a2) * (b3 - l)) + (29659 / 1499880 : ℚ) * ((((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0))) * (1 - a2) * (-l - b1)) + (1114 / 187485 : ℚ) * ((((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0))) * (1 - b3) * (a2 - l)) + (2009 / 749940 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a1) * (1 - b2)) + (881 / 38790 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a1) * (1 + b3)) + (102713 / 4499640 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a1) * (b3 - l)) + (1 / 348 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + b1) * (1 - a3)) + (5 / 13792 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - a2) * (1 + a3)) + (58817 / 2999760 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - a2) * (1 - b3)) + (14773 / 5999520 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (1 - a3)) + (16661 / 1499880 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (1 - b3)) + (48671 / 2999760 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (2 * l - 1)) + (1461 / 499960 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - b2) * (2 * l - 1)) + (8401 / 1499880 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + b2) * (1 - a3)) + (14093 / 1999840 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - a3) * (1 + b3)) + (17733 / 1999840 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a3) * (1 - b3)) + (1598 / 62495 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a3) * (2 * l - 1)) + (1461 / 249980 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - b3) * (1 + b3)) + (6611 / 749940 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + b3) * (2 * l - 1)) + (35137 / 2249820 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (l) * (2 * l - 1)) + (35137 / 2249820 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (2 * l - 1) * (-l - a1)) + (9 / 464 : ℚ) * ((1 + a1) * (1 + b1) * (1 + b3)) + (261631 / 5999520 : ℚ) * ((1 + a1) * (1 - a2) * (2 * l - 1)) + (23961 / 3999680 : ℚ) * ((1 + a1) * (1 + a2) * (1 + a3)) + (3031 / 499960 : ℚ) * ((1 + a1) * (1 + a2) * (1 - b3)) + (18029 / 1199904 : ℚ) * ((1 + a1) * (1 - b2) * (1 - a3)) + (18029 / 1199904 : ℚ) * ((1 + a1) * (1 + b2) * (1 + a3)) + (35137 / 1499880 : ℚ) * ((1 + a1) * (1 + b2) * (-l - a1)) + (1 / 174 : ℚ) * ((1 + a1) * (1 - a3) * (-l - b1)) + (37403 / 5999520 : ℚ) * ((1 + a1) * (1 + a3) * (2 * l - 1)) + (35321 / 2999760 : ℚ) * ((1 + a1) * (1 - b3) * (-l - b1)) + (71261 / 749940 : ℚ) * ((1 + a1) * (2 * l - 1) * (a2 - l)) + (35137 / 1499880 : ℚ) * ((1 + a1) * (2 * l - 1) * (-l - a1)) + (51783 / 3999680 : ℚ) * ((1 + b1) * (1 - a2) * (1 + b3)) + (615367 / 5999520 : ℚ) * ((1 + b1) * (1 - a2) * (2 * l - 1)) + (35137 / 1499880 : ℚ) * ((1 + b1) * (1 - a2) * (-l - a1)) + (14829 / 3999680 : ℚ) * ((1 + b1) * (1 + a2) * (1 + b2)) + (184271 / 7999360 : ℚ) * ((1 + b1) * (1 + a2) * (1 - b3)) + (20761 / 1199904 : ℚ) * ((1 + b1) * (1 - b2) * (1 - a3)) + (13865 / 1199904 : ℚ) * ((1 + b1) * (1 + b2) * (1 + a3)) + (10007 / 5999520 : ℚ) * ((1 + b1) * (1 + b2) * (2 * l - 1)) + (1 / 174 : ℚ) * ((1 + b1) * (1 + a3) * (-l - a1)) + (46753 / 1499880 : ℚ) * ((1 + b1) * (1 + a3) * (-l - b1)) + (32033 / 1999840 : ℚ) * ((1 + b1) * (2 * l - 1) * (a2 - l)) + (342353 / 5999520 : ℚ) * ((1 + b1) * (2 * l - 1) * (b3 - l)) + (19 / 696 : ℚ) * ((1 + b1) * (2 * l - 1) * (-l - a1)) + (46753 / 1499880 : ℚ) * ((1 + b1) * (2 * l - 1) * (-l - b1)) + (27431 / 5999520 : ℚ) * ((1 - a2) * (1 - a2) * (1 + b3)) + (2867 / 499960 : ℚ) * ((1 - a2) * (1 + a2) * (1 - b2)) + (31169 / 3999680 : ℚ) * ((1 - a2) * (1 + a2) * (1 + b2)) + (22537 / 11999040 : ℚ) * ((1 - a2) * (1 - b2) * (1 - a3)) + (30173 / 5999520 : ℚ) * ((1 - a2) * (1 - b2) * (1 + b3)) + (8233 / 3999680 : ℚ) * ((1 - a2) * (1 - b2) * (a2 - l)) + (14829 / 3999680 : ℚ) * ((1 - a2) * (1 - b2) * (-l - b1)) + (5 / 1856 : ℚ) * ((1 - a2) * (1 + b2) * (1 + a3)) + (10891 / 1999840 : ℚ) * ((1 - a2) * (1 + b2) * (1 + b3)) + (48959 / 3999680 : ℚ) * ((1 - a2) * (1 - a3) * (b3 - l)) + (23961 / 3999680 : ℚ) * ((1 - a2) * (1 - a3) * (-l - a1)) + (50893 / 1499880 : ℚ) * ((1 - a2) * (1 - a3) * (-l - b1)) + (52243 / 5999520 : ℚ) * ((1 - a2) * (1 + a3) * (1 + b3)) + (38993 / 4799616 : ℚ) * ((1 - a2) * (1 - b3) * (1 + b3)) + (29827 / 2999760 : ℚ) * ((1 - a2) * (1 + b3) * (-l - a1)) + (16519 / 1499880 : ℚ) * ((1 - a2) * (2 * l - 1) * (a2 - l)) + (8057 / 74994 : ℚ) * ((1 - a2) * (2 * l - 1) * (-l - b1)) + (40229 / 11999040 : ℚ) * ((1 + a2) * (1 - b2) * (1 - b3)) + (43337 / 3999680 : ℚ) * ((1 + a2) * (1 + b2) * (1 - b3)) + (42391 / 11999040 : ℚ) * ((1 + a2) * (1 + a3) * (1 - b3)) + (8467 / 7999360 : ℚ) * ((1 + a2) * (1 - b3) * (b3 - l)) + (863479 / 23998080 : ℚ) * ((1 + a2) * (1 - b3) * (-l - b1)) + (42391 / 5999520 : ℚ) * ((1 - b2) * (1 - a3) * (1 - b3)) + (15797 / 1999840 : ℚ) * ((1 - b2) * (1 - b3) * (a2 - l)) + (86561 / 2999760 : ℚ) * ((1 - b2) * (1 - b3) * (-l - a1)) + (304373 / 5999520 : ℚ) * ((1 - b3) * (1 - b3) * (2 * l - 1)) + (439507 / 11999040 : ℚ) * ((1 - b3) * (2 * l - 1) * (a2 - l)) + (239643 / 3999680 : ℚ) * ((1 - b3) * (2 * l - 1) * (b3 - l)) + (105013 / 2999760 : ℚ) * ((1 - b3) * (2 * l - 1) * (-l - a1)) :=
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h_p1b2 h_T1py)) (mul_nonneg (by norm_num) (mul_nonneg h_h2l h_T3my))) (mul_nonneg (by norm_num) (mul_nonneg h_T3px h_T2mx))) (mul_nonneg (by norm_num) (mul_nonneg h_T2mx h_T2mx))) (mul_nonneg (by norm_num) (mul_nonneg h_T2py h_T3my))) (mul_nonneg (by norm_num) (mul_nonneg h_T3my h_T3my))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1b1) h_p1a2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1b1) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1b1) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_m1a2) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1a2) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1a2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_m1b2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_m1a3) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_m1a3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1a3) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1a3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_m1b3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1b3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_p1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_hl) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1px h_ga1) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2px h_m1a2) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2px h_m1b3) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_p1a1) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_m1b3) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1mx h_p1a1) h_p1b1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1mx h_m1a2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1mx h_m1b3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1b1) h_p1a2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1b1) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1b1) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1a2) h_p1a2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1a2) h_p1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1a2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1a2) h_hl))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1a2) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1b2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1a3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1b3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_hl) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3mx h_p1b1) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3mx h_m1a2) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3mx h_m1b3) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3mx h_m1b3) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3mx h_m1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1a1) h_p1a2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1a1) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1a1) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1a2) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_m1b2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_m1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1b2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1b2) h_hl))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1b3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_p1b3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_h2l) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_h2l) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1py h_ga1) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_p1b1) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_m1a2) h_m1a2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3py h_m1a2) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3py h_m1a2) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3py h_m1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1my h_p1a1) h_p1b1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1my h_m1a2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1my h_m1a2) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1my h_m1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T1my h_m1b3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2my h_p1a1) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2my h_m1a2) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2my h_m1a2) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2my h_m1b3) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a1) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a1) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a1) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1b1) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_m1a2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_m1a2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_m1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1b2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_m1a3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a3) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_m1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1b3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_hl) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_h2l) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1b1) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_m1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1a2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1a2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_m1b2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1b2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_m1a3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1a3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_m1b3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_h2l) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_h2l) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_m1a2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_m1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_m1a2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a2) h_p1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_m1b2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_h2l) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_h2l) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_h2l) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1a2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a2) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a2) h_p1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1b2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1b2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1b2) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1b2) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1b2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1a3) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1a3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1a3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_h2l) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_m1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1a3) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_m1b3) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_m1b3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_m1a3) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_m1b3) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_m1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b3 h_m1b3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b3 h_h2l) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b3 h_h2l) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b3 h_h2l) h_ga1)))
  have e : (51353 / 11999040 : ℚ) * ((1 + b2) * (((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0)))) + (224209 / 4499640 : ℚ) * ((2 * l - 1) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (43903 / 1499880 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l)))) + (1461 / 249980 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l)))) + (2053 / 51720 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (1598 / 187485 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (9953 / 1499880 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b1) * (1 + a2)) + (4529 / 1499880 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b1) * (1 - a3)) + (2071 / 99992 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b1) * (1 + b3)) + (199 / 68960 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - a2) * (1 - b2)) + (199 / 68960 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a2) * (1 - b2)) + (14165 / 1199904 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a2) * (2 * l - 1)) + (1063 / 51720 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a2) * (-l - a1)) + (73 / 999920 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - b2) * (1 - a3)) + (91 / 13920 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - a3) * (1 - b3)) + (73 / 1999840 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - a3) * (2 * l - 1)) + (130673 / 11999040 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a3) * (1 - b3)) + (52231 / 11999040 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + a3) * (1 + b3)) + (38899 / 2999760 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 - b3) * (2 * l - 1)) + (139343 / 5999520 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b3) * (2 * l - 1)) + (2417 / 51720 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (1 + b3) * (-l - a1)) + (4529 / 2999760 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (l) * (2 * l - 1)) + (2659 / 599952 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (2 * l - 1) * (-l - b1)) + (1461 / 249980 : ℚ) * ((((a2 - l) * (b3 - 0) - (b2 - 0) * (a3 - l))) * (-l - a1) * (-l - b1)) + (1598 / 187485 : ℚ) * ((((a3 - l) * (b1 - 0) - (b3 - 0) * (a1 - l))) * (1 - a2) * (-l - b1)) + (1461 / 499960 : ℚ) * ((((a3 - l) * (b1 - 0) - (b3 - 0) * (a1 - l))) * (1 - b3) * (a2 - l)) + (1461 / 249980 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + a1) * (1 - b2)) + (1461 / 499960 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 - b3) * (1 - b3)) + (35429 / 1499880 : ℚ) * ((((a2 - -l) * (b3 - 0) - (b2 - 0) * (a3 - -l))) * (1 + a1) * (1 + b1)) + (7 / 696 : ℚ) * ((((a2 - -l) * (b3 - 0) - (b2 - 0) * (a3 - -l))) * (1 - a2) * (-l - a1)) + (26189 / 2999760 : ℚ) * ((((a2 - -l) * (b3 - 0) - (b2 - 0) * (a3 - -l))) * (1 - b3) * (-l - b1)) + (39101 / 1124910 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b1) * (1 + a2)) + (73 / 374970 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b1) * (1 - a3)) + (13657 / 4499640 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b1) * (a2 - l)) + (4237 / 749940 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (1 + a2)) + (3253 / 187485 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (1 + b2)) + (3521 / 599952 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (1 - b3)) + (33779 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (l)) + (31751 / 2249820 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (2 * l - 1)) + (1169 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + a2) * (1 - b2)) + (74411 / 2249820 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + a2) * (2 * l - 1)) + (4529 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - b2) * (1 + a3)) + (35941 / 2999760 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - b2) * (1 + b3)) + (28453 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b2) * (2 * l - 1)) + (4237 / 1499880 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a3) * (2 * l - 1)) + (16391 / 749940 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b3) * (2 * l - 1)) + (42443 / 2249820 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (l) * (2 * l - 1)) + (42443 / 2249820 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (2 * l - 1) * (-l - b1)) + (4237 / 749940 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 + b1) * (a2 - l)) + (1843 / 1499880 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 - a2) * (b3 - l)) + (16973 / 999920 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 - b3) * (a2 - l)) + (5435 / 599952 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 - b3) * (b3 - l)) + (26371 / 1499880 : ℚ) * ((((a1 - -l) * (b2 - 0) - (b1 - 0) * (a2 - -l))) * (1 - b3) * (-l - a1)) + (7871 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a1) * (1 + a2)) + (8401 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a1) * (1 - b2)) + (28691 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a1) * (1 + b3)) + (13951 / 2999760 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a2) * (2 * l - 1)) + (11067 / 499960 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + a2) * (-l - b1)) + (16729 / 5999520 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 - b2) * (1 - a3)) + (28369 / 3999680 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 - b2) * (2 * l - 1)) + (17167 / 5999520 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + b2) * (1 - a3)) + (5703 / 399968 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + b2) * (l)) + (35357 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + b3) * (2 * l - 1)) + (64139 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (1 + b3) * (-l - b1)) + (8401 / 5999520 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (2 * l - 1) * (2 * l - 1)) + (1125 / 199984 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (2 * l - 1) * (-l - a1)) + (4237 / 749940 : ℚ) * ((((a2 - 0) * (b3 - l) - (b2 - l) * (a3 - 0))) * (-l - a1) * (-l - b1)) + (4237 / 749940 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + b1) * (1 - a3)) + (4237 / 1499880 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 - a2) * (1 - a2)) + (4237 / 1499880 : ℚ) * ((((a1 - 0) * (b2 - l) - (b1 - l) * (a2 - 0))) * (1 - a2) * (b3 - l)) + (1 / 348 : ℚ) * ((((a1 - 0) * (b2 - l) - (b1 - l) * (a2 - 0))) * (1 - a2) * (-l - b1)) + (1461 / 249980 : ℚ) * ((((a1 - 0) * (b2 - l) - (b1 - l) * (a2 - 0))) * (1 - b3) * (-l - a1)) + (15487 / 499960 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 + a1) * (1 + b1)) + (1817 / 749940 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 - a2) * (-l - a1)) + (557 / 187485 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 - a2) * (-l - b1)) + (44123 / 2999760 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 - b3) * (-l - a1)) + (2009 / 1499880 : ℚ) * ((((a2 - 0) * (b3 - -l) - (b2 - -l) * (a3 - 0))) * (1 - b3) * (-l - b1)) + (1461 / 249980 : ℚ) * ((((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0))) * (1 + a1) * (b3 - l)) + (64 / 6465 : ℚ) * ((((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0))) * (1 - a2) * (b3 - l)) + (29659 / 1499880 : ℚ) * ((((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0))) * (1 - a2) * (-l - b1)) + (1114 / 187485 : ℚ) * ((((a3 - 0) * (b1 - -l) - (b3 - -l) * (a1 - 0))) * (1 - b3) * (a2 - l)) + (2009 / 749940 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a1) * (1 - b2)) + (881 / 38790 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a1) * (1 + b3)) + (102713 / 4499640 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a1) * (b3 - l)) + (1 / 348 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + b1) * (1 - a3)) + (5 / 13792 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - a2) * (1 + a3)) + (58817 / 2999760 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - a2) * (1 - b3)) + (14773 / 5999520 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (1 - a3)) + (16661 / 1499880 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (1 - b3)) + (48671 / 2999760 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (2 * l - 1)) + (1461 / 499960 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - b2) * (2 * l - 1)) + (8401 / 1499880 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + b2) * (1 - a3)) + (14093 / 1999840 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - a3) * (1 + b3)) + (17733 / 1999840 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a3) * (1 - b3)) + (1598 / 62495 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a3) * (2 * l - 1)) + (1461 / 249980 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 - b3) * (1 + b3)) + (6611 / 749940 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + b3) * (2 * l - 1)) + (35137 / 2249820 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (l) * (2 * l - 1)) + (35137 / 2249820 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (2 * l - 1) * (-l - a1)) + (9 / 464 : ℚ) * ((1 + a1) * (1 + b1) * (1 + b3)) + (261631 / 5999520 : ℚ) * ((1 + a1) * (1 - a2) * (2 * l - 1)) + (23961 / 3999680 : ℚ) * ((1 + a1) * (1 + a2) * (1 + a3)) + (3031 / 499960 : ℚ) * ((1 + a1) * (1 + a2) * (1 - b3)) + (18029 / 1199904 : ℚ) * ((1 + a1) * (1 - b2) * (1 - a3)) + (18029 / 1199904 : ℚ) * ((1 + a1) * (1 + b2) * (1 + a3)) + (35137 / 1499880 : ℚ) * ((1 + a1) * (1 + b2) * (-l - a1)) + (1 / 174 : ℚ) * ((1 + a1) * (1 - a3) * (-l - b1)) + (37403 / 5999520 : ℚ) * ((1 + a1) * (1 + a3) * (2 * l - 1)) + (35321 / 2999760 : ℚ) * ((1 + a1) * (1 - b3) * (-l - b1)) + (71261 / 749940 : ℚ) * ((1 + a1) * (2 * l - 1) * (a2 - l)) + (35137 / 1499880 : ℚ) * ((1 + a1) * (2 * l - 1) * (-l - a1)) + (51783 / 3999680 : ℚ) * ((1 + b1) * (1 - a2) * (1 + b3)) + (615367 / 5999520 : ℚ) * ((1 + b1) * (1 - a2) * (2 * l - 1)) + (35137 / 1499880 : ℚ) * ((1 + b1) * (1 - a2) * (-l - a1)) + (14829 / 3999680 : ℚ) * ((1 + b1) * (1 + a2) * (1 + b2)) + (184271 / 7999360 : ℚ) * ((1 + b1) * (1 + a2) * (1 - b3)) + (20761 / 1199904 : ℚ) * ((1 + b1) * (1 - b2) * (1 - a3)) + (13865 / 1199904 : ℚ) * ((1 + b1) * (1 + b2) * (1 + a3)) + (10007 / 5999520 : ℚ) * ((1 + b1) * (1 + b2) * (2 * l - 1)) + (1 / 174 : ℚ) * ((1 + b1) * (1 + a3) * (-l - a1)) + (46753 / 1499880 : ℚ) * ((1 + b1) * (1 + a3) * (-l - b1)) + (32033 / 1999840 : ℚ) * ((1 + b1) * (2 * l - 1) * (a2 - l)) + (342353 / 5999520 : ℚ) * ((1 + b1) * (2 * l - 1) * (b3 - l)) + (19 / 696 : ℚ) * ((1 + b1) * (2 * l - 1) * (-l - a1)) + (46753 / 1499880 : ℚ) * ((1 + b1) * (2 * l - 1) * (-l - b1)) + (27431 / 5999520 : ℚ) * ((1 - a2) * (1 - a2) * (1 + b3)) + (2867 / 499960 : ℚ) * ((1 - a2) * (1 + a2) * (1 - b2)) + (31169 / 3999680 : ℚ) * ((1 - a2) * (1 + a2) * (1 + b2)) + (22537 / 11999040 : ℚ) * ((1 - a2) * (1 - b2) * (1 - a3)) + (30173 / 5999520 : ℚ) * ((1 - a2) * (1 - b2) * (1 + b3)) + (8233 / 3999680 : ℚ) * ((1 - a2) * (1 - b2) * (a2 - l)) + (14829 / 3999680 : ℚ) * ((1 - a2) * (1 - b2) * (-l - b1)) + (5 / 1856 : ℚ) * ((1 - a2) * (1 + b2) * (1 + a3)) + (10891 / 1999840 : ℚ) * ((1 - a2) * (1 + b2) * (1 + b3)) + (48959 / 3999680 : ℚ) * ((1 - a2) * (1 - a3) * (b3 - l)) + (23961 / 3999680 : ℚ) * ((1 - a2) * (1 - a3) * (-l - a1)) + (50893 / 1499880 : ℚ) * ((1 - a2) * (1 - a3) * (-l - b1)) + (52243 / 5999520 : ℚ) * ((1 - a2) * (1 + a3) * (1 + b3)) + (38993 / 4799616 : ℚ) * ((1 - a2) * (1 - b3) * (1 + b3)) + (29827 / 2999760 : ℚ) * ((1 - a2) * (1 + b3) * (-l - a1)) + (16519 / 1499880 : ℚ) * ((1 - a2) * (2 * l - 1) * (a2 - l)) + (8057 / 74994 : ℚ) * ((1 - a2) * (2 * l - 1) * (-l - b1)) + (40229 / 11999040 : ℚ) * ((1 + a2) * (1 - b2) * (1 - b3)) + (43337 / 3999680 : ℚ) * ((1 + a2) * (1 + b2) * (1 - b3)) + (42391 / 11999040 : ℚ) * ((1 + a2) * (1 + a3) * (1 - b3)) + (8467 / 7999360 : ℚ) * ((1 + a2) * (1 - b3) * (b3 - l)) + (863479 / 23998080 : ℚ) * ((1 + a2) * (1 - b3) * (-l - b1)) + (42391 / 5999520 : ℚ) * ((1 - b2) * (1 - a3) * (1 - b3)) + (15797 / 1999840 : ℚ) * ((1 - b2) * (1 - b3) * (a2 - l)) + (86561 / 2999760 : ℚ) * ((1 - b2) * (1 - b3) * (-l - a1)) + (304373 / 5999520 : ℚ) * ((1 - b3) * (1 - b3) * (2 * l - 1)) + (439507 / 11999040 : ℚ) * ((1 - b3) * (2 * l - 1) * (a2 - l)) + (239643 / 3999680 : ℚ) * ((1 - b3) * (2 * l - 1) * (b3 - l)) + (105013 / 2999760 : ℚ) * ((1 - b3) * (2 * l - 1) * (-l - a1)) = l * (2 / 3 - l) := by ring
  rw [← e]; exact hs

set_option maxHeartbeats 4000000 in
private theorem core_x3_y2 (a1 b1 a2 b2 a3 b3 l : ℚ) (hl : 1 / 2 ≤ l)
    (box : Box a1 b1 a2 b2 a3 b3) (hin : Inside l (a1, b1) (a2, b2) (a3, b3))
    (ha1 : a1 ≤ -l) (hb1 : b1 ≤ -l) (hx : l ≤ a3) (hy : l ≤ b2) :
    0 ≤ l * (2 / 3 - l) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := box
  obtain ⟨⟨i1_px, i2_px, i3_px⟩, ⟨i1_mx, i2_mx, i3_mx⟩, ⟨i1_py, i2_py, i3_py⟩, ⟨i1_my, i2_my, i3_my⟩⟩ := hin
  have h_T2mx : 0 ≤ ((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l)) := i2_mx.trans_eq (by simp only [det2, sub2])
  have h_T2py : 0 ≤ ((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0)) := i2_py.trans_eq (by simp only [det2, sub2])
  have h_T3my : 0 ≤ ((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)) := i3_my.trans_eq (by simp only [det2, sub2])
  have h_T3px : 0 ≤ ((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l)) := i3_px.trans_eq (by simp only [det2, sub2])
  have h_ga1 : 0 ≤ -l - a1 := by linarith
  have h_gb1 : 0 ≤ -l - b1 := by linarith
  have h_h2l : 0 ≤ 2 * l - 1 := by linarith
  have h_hl : 0 ≤ l := by linarith
  have h_m1a2 : 0 ≤ 1 - a2 := by linarith
  have h_m1a3 : 0 ≤ 1 - a3 := by linarith
  have h_m1b2 : 0 ≤ 1 - b2 := by linarith
  have h_m1b3 : 0 ≤ 1 - b3 := by linarith
  have h_p1a1 : 0 ≤ 1 + a1 := by linarith
  have h_p1a2 : 0 ≤ 1 + a2 := by linarith
  have h_p1a3 : 0 ≤ 1 + a3 := by linarith
  have h_p1b1 : 0 ≤ 1 + b1 := by linarith
  have h_p1b2 : 0 ≤ 1 + b2 := by linarith
  have h_p1b3 : 0 ≤ 1 + b3 := by linarith
  have h_xa3 : 0 ≤ a3 - l := by linarith
  have h_yb2 : 0 ≤ b2 - l := by linarith
  have hs : 0 ≤ (1661 / 5640192 : ℚ) * ((1 + a2) * (((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l)))) + (47675 / 22560768 : ℚ) * ((1 + a3) * (1 + a3)) + (513121 / 45121536 : ℚ) * ((1 + a3) * (1 - b3)) + (13007 / 1114112 : ℚ) * ((1 + a3) * (((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0)))) + (1565 / 417792 : ℚ) * ((1 + b3) * (((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0)))) + (1915 / 663552 : ℚ) * ((1 + b3) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (5356259 / 225607680 : ℚ) * ((2 * l - 1) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (2845 / 705024 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + b2) * (1 - a3)) + (2845 / 705024 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + b2) * (1 + a3)) + (351925 / 180486144 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 - a3) * (1 + b3)) + (119303 / 11280384 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + a3) * (1 - b3)) + (251197 / 20054016 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + a3) * (1 + b3)) + (8305 / 30081024 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 - b3) * (2 * l - 1)) + (8305 / 15040512 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + b3) * (l)) + (15020281 / 451215360 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (2 * l - 1)) + (15020281 / 451215360 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + a2) * (2 * l - 1)) + (1661 / 7520256 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + a2) * (1 - b3)) + (1661 / 7520256 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + a2) * (1 + b3)) + (2845 / 470016 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + b2) * (1 - b3)) + (2845 / 470016 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + b2) * (1 + b3)) + (121915 / 30081024 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 - a3) * (2 * l - 1)) + (121915 / 15040512 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + a3) * (l)) + (11627 / 45121536 : ℚ) * ((1 + a1) * (1 + a2) * (1 + b3)) + (3423217 / 112803840 : ℚ) * ((1 + a1) * (1 - b2) * (2 * l - 1)) + (29569 / 3760128 : ℚ) * ((1 + a1) * (1 - a3) * (2 * l - 1)) + (327313 / 22560768 : ℚ) * ((1 + a1) * (1 + a3) * (1 + b3)) + (1565 / 417792 : ℚ) * ((1 + a1) * (1 + b3) * (1 + b3)) + (1661 / 5640192 : ℚ) * ((1 + b1) * (1 + a2) * (1 + a2)) + (2845 / 352512 : ℚ) * ((1 + b1) * (1 + a2) * (1 + b2)) + (286751 / 22560768 : ℚ) * ((1 + b1) * (1 + a2) * (1 + a3)) + (65575 / 15040512 : ℚ) * ((1 + b1) * (1 + a2) * (1 + b3)) + (3672743 / 112803840 : ℚ) * ((1 + b1) * (1 - a3) * (2 * l - 1)) + (33083 / 6684672 : ℚ) * ((1 - a2) * (1 - a2) * (1 + b2)) + (1661 / 11280384 : ℚ) * ((1 - a2) * (1 + a2) * (1 - b2)) + (919817 / 180486144 : ℚ) * ((1 - a2) * (1 + a2) * (1 + b2)) + (507481 / 90243072 : ℚ) * ((1 - a2) * (1 - b2) * (1 + a3)) + (191497 / 180486144 : ℚ) * ((1 - a2) * (1 - b2) * (1 + b3)) + (1039621 / 90243072 : ℚ) * ((1 - a2) * (1 + b2) * (1 + a3)) + (10837 / 7520256 : ℚ) * ((1 - a2) * (1 - a3) * (1 - a3)) + (6685 / 835584 : ℚ) * ((1 - a2) * (1 + a3) * (-l - b1)) + (121915 / 45121536 : ℚ) * ((1 - a2) * (1 + b3) * (-l - b1)) + (1661 / 15040512 : ℚ) * ((1 - a2) * (2 * l - 1) * (a3 - l)) + (2723807 / 112803840 : ℚ) * ((1 - a2) * (2 * l - 1) * (-l - b1)) + (8341 / 6684672 : ℚ) * ((1 + a2) * (1 - b2) * (1 - b3)) + (383 / 165888 : ℚ) * ((1 + a2) * (1 + b2) * (1 - b3)) + (1661 / 5640192 : ℚ) * ((1 + a2) * (1 + b2) * (-l - a1)) + (10837 / 7520256 : ℚ) * ((1 + a2) * (1 + a3) * (a3 - l)) + (44345 / 7520256 : ℚ) * ((1 + a2) * (1 + a3) * (b2 - l)) + (8305 / 45121536 : ℚ) * ((1 + a2) * (1 - b3) * (-l - a1)) + (1661 / 5640192 : ℚ) * ((1 + a2) * (2 * l - 1) * (b2 - l)) + (1661 / 7520256 : ℚ) * ((1 + a2) * (2 * l - 1) * (-l - a1)) + (162863 / 45121536 : ℚ) * ((1 - b2) * (1 - b2) * (1 - b3)) + (14243 / 2654208 : ℚ) * ((1 - b2) * (1 - a3) * (1 - a3)) + (1565 / 835584 : ℚ) * ((1 - b2) * (1 - b3) * (1 + b3)) + (1233485 / 270729216 : ℚ) * ((1 - b2) * (2 * l - 1) * (b2 - l)) + (19217 / 45121536 : ℚ) * ((1 + b2) * (1 + b2) * (1 - b3)) + (2845 / 705024 : ℚ) * ((1 + b2) * (1 + b2) * (1 + b3)) + (2845 / 352512 : ℚ) * ((1 + b2) * (1 + b2) * (-l - a1)) + (14243 / 2654208 : ℚ) * ((1 + b2) * (1 + a3) * (1 + a3)) + (119303 / 5640192 : ℚ) * ((1 + b2) * (1 + a3) * (-l - a1)) + (2845 / 235008 : ℚ) * ((1 + b2) * (1 + a3) * (-l - b1)) + (127843 / 20054016 : ℚ) * ((1 + b2) * (1 - b3) * (1 - b3)) + (165403 / 20054016 : ℚ) * ((1 + b2) * (1 - b3) * (1 + b3)) + (14225 / 2820096 : ℚ) * ((1 + b2) * (1 - b3) * (-l - a1)) + (60852497 / 676823040 : ℚ) * ((1 + b2) * (2 * l - 1) * (a3 - l)) + (201085 / 15925248 : ℚ) * ((1 + b2) * (2 * l - 1) * (b2 - l)) + (2845 / 705024 : ℚ) * ((1 + b2) * (2 * l - 1) * (-l - b1)) + (38342537 / 676823040 : ℚ) * ((1 - a3) * (2 * l - 1) * (b2 - l)) + (29569 / 1880064 : ℚ) * ((1 + a3) * (1 + a3) * (-l - b1)) + (27515 / 22560768 : ℚ) * ((1 + a3) * (1 - b3) * (-l - a1)) + (1565 / 417792 : ℚ) * ((1 + a3) * (1 + b3) * (-l - b1)) + (29569 / 1880064 : ℚ) * ((1 + a3) * (2 * l - 1) * (a3 - l)) + (594479 / 11280384 : ℚ) * ((1 + a3) * (2 * l - 1) * (-l - b1)) + (3265 / 7520256 : ℚ) * ((1 - b3) * (2 * l - 1) * (b2 - l)) + (8050453 / 112803840 : ℚ) * ((1 - b3) * (2 * l - 1) * (-l - a1)) + (141505 / 45121536 : ℚ) * ((1 + b3) * (2 * l - 1) * (a3 - l)) + (47105 / 22560768 : ℚ) * ((1 + b3) * (2 * l - 1) * (-l - b1)) + (34709911 / 338411520 : ℚ) * ((l) * (2 * l - 1) * (b2 - l)) + (3061 / 55296 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (2 * l - 1)) + (6728609 / 676823040 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (a3 - l)) + (898123 / 56401920 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (-l - a1)) + (1893107 / 56401920 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (-l - b1)) :=
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h_p1a2 h_T3px)) (mul_nonneg (by norm_num) (mul_nonneg h_p1a3 h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg h_p1a3 h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg h_p1a3 h_T2py))) (mul_nonneg (by norm_num) (mul_nonneg h_p1b3 h_T2py))) (mul_nonneg (by norm_num) (mul_nonneg h_p1b3 h_T3my))) (mul_nonneg (by norm_num) (mul_nonneg h_h2l h_T3my))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_p1b2) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_p1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_m1a3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_p1a3) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_p1a3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_m1b3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_p1b3) h_hl))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_p1a2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_p1a2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_p1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_p1b2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_m1a3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_p1a3) h_hl))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1a2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_m1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_m1a3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1a3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a2) h_p1a2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a2) h_p1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_m1a3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1a2) h_p1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a2) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a2) h_p1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1b2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1a3) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1b3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_m1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1b2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1a3) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1a3) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_m1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_h2l) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_m1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_m1a3) h_m1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_m1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_p1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_p1b2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_p1b2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_p1a3) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_p1a3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_p1a3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_m1b3) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_m1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_m1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a3 h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_p1a3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_m1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_p1b3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b3 h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b3 h_h2l) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b3 h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b3 h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_hl h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_h2l h_h2l) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_h2l h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_h2l h_h2l) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_h2l h_h2l) h_gb1)))
  have e : (1661 / 5640192 : ℚ) * ((1 + a2) * (((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l)))) + (47675 / 22560768 : ℚ) * ((1 + a3) * (1 + a3)) + (513121 / 45121536 : ℚ) * ((1 + a3) * (1 - b3)) + (13007 / 1114112 : ℚ) * ((1 + a3) * (((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0)))) + (1565 / 417792 : ℚ) * ((1 + b3) * (((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0)))) + (1915 / 663552 : ℚ) * ((1 + b3) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (5356259 / 225607680 : ℚ) * ((2 * l - 1) * (((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)))) + (2845 / 705024 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + b2) * (1 - a3)) + (2845 / 705024 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + b2) * (1 + a3)) + (351925 / 180486144 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 - a3) * (1 + b3)) + (119303 / 11280384 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + a3) * (1 - b3)) + (251197 / 20054016 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + a3) * (1 + b3)) + (8305 / 30081024 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 - b3) * (2 * l - 1)) + (8305 / 15040512 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + b3) * (l)) + (15020281 / 451215360 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - a2) * (2 * l - 1)) + (15020281 / 451215360 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + a2) * (2 * l - 1)) + (1661 / 7520256 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + a2) * (1 - b3)) + (1661 / 7520256 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + a2) * (1 + b3)) + (2845 / 470016 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + b2) * (1 - b3)) + (2845 / 470016 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + b2) * (1 + b3)) + (121915 / 30081024 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 - a3) * (2 * l - 1)) + (121915 / 15040512 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + a3) * (l)) + (11627 / 45121536 : ℚ) * ((1 + a1) * (1 + a2) * (1 + b3)) + (3423217 / 112803840 : ℚ) * ((1 + a1) * (1 - b2) * (2 * l - 1)) + (29569 / 3760128 : ℚ) * ((1 + a1) * (1 - a3) * (2 * l - 1)) + (327313 / 22560768 : ℚ) * ((1 + a1) * (1 + a3) * (1 + b3)) + (1565 / 417792 : ℚ) * ((1 + a1) * (1 + b3) * (1 + b3)) + (1661 / 5640192 : ℚ) * ((1 + b1) * (1 + a2) * (1 + a2)) + (2845 / 352512 : ℚ) * ((1 + b1) * (1 + a2) * (1 + b2)) + (286751 / 22560768 : ℚ) * ((1 + b1) * (1 + a2) * (1 + a3)) + (65575 / 15040512 : ℚ) * ((1 + b1) * (1 + a2) * (1 + b3)) + (3672743 / 112803840 : ℚ) * ((1 + b1) * (1 - a3) * (2 * l - 1)) + (33083 / 6684672 : ℚ) * ((1 - a2) * (1 - a2) * (1 + b2)) + (1661 / 11280384 : ℚ) * ((1 - a2) * (1 + a2) * (1 - b2)) + (919817 / 180486144 : ℚ) * ((1 - a2) * (1 + a2) * (1 + b2)) + (507481 / 90243072 : ℚ) * ((1 - a2) * (1 - b2) * (1 + a3)) + (191497 / 180486144 : ℚ) * ((1 - a2) * (1 - b2) * (1 + b3)) + (1039621 / 90243072 : ℚ) * ((1 - a2) * (1 + b2) * (1 + a3)) + (10837 / 7520256 : ℚ) * ((1 - a2) * (1 - a3) * (1 - a3)) + (6685 / 835584 : ℚ) * ((1 - a2) * (1 + a3) * (-l - b1)) + (121915 / 45121536 : ℚ) * ((1 - a2) * (1 + b3) * (-l - b1)) + (1661 / 15040512 : ℚ) * ((1 - a2) * (2 * l - 1) * (a3 - l)) + (2723807 / 112803840 : ℚ) * ((1 - a2) * (2 * l - 1) * (-l - b1)) + (8341 / 6684672 : ℚ) * ((1 + a2) * (1 - b2) * (1 - b3)) + (383 / 165888 : ℚ) * ((1 + a2) * (1 + b2) * (1 - b3)) + (1661 / 5640192 : ℚ) * ((1 + a2) * (1 + b2) * (-l - a1)) + (10837 / 7520256 : ℚ) * ((1 + a2) * (1 + a3) * (a3 - l)) + (44345 / 7520256 : ℚ) * ((1 + a2) * (1 + a3) * (b2 - l)) + (8305 / 45121536 : ℚ) * ((1 + a2) * (1 - b3) * (-l - a1)) + (1661 / 5640192 : ℚ) * ((1 + a2) * (2 * l - 1) * (b2 - l)) + (1661 / 7520256 : ℚ) * ((1 + a2) * (2 * l - 1) * (-l - a1)) + (162863 / 45121536 : ℚ) * ((1 - b2) * (1 - b2) * (1 - b3)) + (14243 / 2654208 : ℚ) * ((1 - b2) * (1 - a3) * (1 - a3)) + (1565 / 835584 : ℚ) * ((1 - b2) * (1 - b3) * (1 + b3)) + (1233485 / 270729216 : ℚ) * ((1 - b2) * (2 * l - 1) * (b2 - l)) + (19217 / 45121536 : ℚ) * ((1 + b2) * (1 + b2) * (1 - b3)) + (2845 / 705024 : ℚ) * ((1 + b2) * (1 + b2) * (1 + b3)) + (2845 / 352512 : ℚ) * ((1 + b2) * (1 + b2) * (-l - a1)) + (14243 / 2654208 : ℚ) * ((1 + b2) * (1 + a3) * (1 + a3)) + (119303 / 5640192 : ℚ) * ((1 + b2) * (1 + a3) * (-l - a1)) + (2845 / 235008 : ℚ) * ((1 + b2) * (1 + a3) * (-l - b1)) + (127843 / 20054016 : ℚ) * ((1 + b2) * (1 - b3) * (1 - b3)) + (165403 / 20054016 : ℚ) * ((1 + b2) * (1 - b3) * (1 + b3)) + (14225 / 2820096 : ℚ) * ((1 + b2) * (1 - b3) * (-l - a1)) + (60852497 / 676823040 : ℚ) * ((1 + b2) * (2 * l - 1) * (a3 - l)) + (201085 / 15925248 : ℚ) * ((1 + b2) * (2 * l - 1) * (b2 - l)) + (2845 / 705024 : ℚ) * ((1 + b2) * (2 * l - 1) * (-l - b1)) + (38342537 / 676823040 : ℚ) * ((1 - a3) * (2 * l - 1) * (b2 - l)) + (29569 / 1880064 : ℚ) * ((1 + a3) * (1 + a3) * (-l - b1)) + (27515 / 22560768 : ℚ) * ((1 + a3) * (1 - b3) * (-l - a1)) + (1565 / 417792 : ℚ) * ((1 + a3) * (1 + b3) * (-l - b1)) + (29569 / 1880064 : ℚ) * ((1 + a3) * (2 * l - 1) * (a3 - l)) + (594479 / 11280384 : ℚ) * ((1 + a3) * (2 * l - 1) * (-l - b1)) + (3265 / 7520256 : ℚ) * ((1 - b3) * (2 * l - 1) * (b2 - l)) + (8050453 / 112803840 : ℚ) * ((1 - b3) * (2 * l - 1) * (-l - a1)) + (141505 / 45121536 : ℚ) * ((1 + b3) * (2 * l - 1) * (a3 - l)) + (47105 / 22560768 : ℚ) * ((1 + b3) * (2 * l - 1) * (-l - b1)) + (34709911 / 338411520 : ℚ) * ((l) * (2 * l - 1) * (b2 - l)) + (3061 / 55296 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (2 * l - 1)) + (6728609 / 676823040 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (a3 - l)) + (898123 / 56401920 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (-l - a1)) + (1893107 / 56401920 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (-l - b1)) = l * (2 / 3 - l) := by ring
  rw [← e]; exact hs

set_option maxHeartbeats 4000000 in
private theorem core_x2_y2 (a1 b1 a2 b2 a3 b3 l : ℚ) (hl : 1 / 2 ≤ l)
    (box : Box a1 b1 a2 b2 a3 b3) (hin : Inside l (a1, b1) (a2, b2) (a3, b3))
    (ha1 : a1 ≤ -l) (hb1 : b1 ≤ -l) (hx : l ≤ a2) (hy : l ≤ b2) :
    0 ≤ l * (2 / 3 - l) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := box
  obtain ⟨⟨i1_px, i2_px, i3_px⟩, ⟨i1_mx, i2_mx, i3_mx⟩, ⟨i1_py, i2_py, i3_py⟩, ⟨i1_my, i2_my, i3_my⟩⟩ := hin
  have h_T3my : 0 ≤ ((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0)) := i3_my.trans_eq (by simp only [det2, sub2])
  have h_T3px : 0 ≤ ((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l)) := i3_px.trans_eq (by simp only [det2, sub2])
  have h_ga1 : 0 ≤ -l - a1 := by linarith
  have h_gb1 : 0 ≤ -l - b1 := by linarith
  have h_h2l : 0 ≤ 2 * l - 1 := by linarith
  have h_hl : 0 ≤ l := by linarith
  have h_m1a2 : 0 ≤ 1 - a2 := by linarith
  have h_m1a3 : 0 ≤ 1 - a3 := by linarith
  have h_m1b2 : 0 ≤ 1 - b2 := by linarith
  have h_m1b3 : 0 ≤ 1 - b3 := by linarith
  have h_p1a1 : 0 ≤ 1 + a1 := by linarith
  have h_p1a2 : 0 ≤ 1 + a2 := by linarith
  have h_p1a3 : 0 ≤ 1 + a3 := by linarith
  have h_p1b1 : 0 ≤ 1 + b1 := by linarith
  have h_p1b2 : 0 ≤ 1 + b2 := by linarith
  have h_p1b3 : 0 ≤ 1 + b3 := by linarith
  have h_xa2 : 0 ≤ a2 - l := by linarith
  have h_yb2 : 0 ≤ b2 - l := by linarith
  have hs : 0 ≤ (11 / 1224 : ℚ) * ((1 - a2) * (1 - a3)) + (335 / 5508 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 - b2) * (2 * l - 1)) + (335 / 5508 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + b2) * (2 * l - 1)) + (103 / 5508 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (1 - b3)) + (103 / 5508 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (1 + b3)) + (103 / 5508 : ℚ) * ((1 + a1) * (1 - a2) * (2 * l - 1)) + (1733 / 44064 : ℚ) * ((1 + a1) * (1 + a2) * (1 + a2)) + (103 / 11016 : ℚ) * ((1 + a1) * (1 + a2) * (1 - b2)) + (58 / 1377 : ℚ) * ((1 + a1) * (1 - b2) * (2 * l - 1)) + (103 / 5508 : ℚ) * ((1 + b1) * (1 + a2) * (1 + a2)) + (335 / 2754 : ℚ) * ((1 + b1) * (2 * l - 1) * (a2 - l)) + (29 / 1224 : ℚ) * ((1 - a2) * (1 - a2) * (l)) + (257 / 22032 : ℚ) * ((1 - a2) * (1 + a2) * (1 - b2)) + (343 / 14688 : ℚ) * ((1 - a2) * (1 + a2) * (1 + b2)) + (103 / 5508 : ℚ) * ((1 - a2) * (1 + a2) * (-l - b1)) + (11 / 2448 : ℚ) * ((1 - a2) * (1 - b2) * (1 + a3)) + (11 / 2448 : ℚ) * ((1 - a2) * (1 + b2) * (1 + a3)) + (515 / 44064 : ℚ) * ((1 + a2) * (1 + a2) * (b2 - l)) + (1733 / 44064 : ℚ) * ((1 + a2) * (1 + a2) * (-l - a1)) + (103 / 3672 : ℚ) * ((1 + a2) * (1 + b2) * (-l - a1)) + (169 / 7344 : ℚ) * ((1 + a2) * (2 * l - 1) * (a2 - l)) + (103 / 7344 : ℚ) * ((1 + a2) * (2 * l - 1) * (b2 - l)) + (29 / 1377 : ℚ) * ((1 - b2) * (2 * l - 1) * (b2 - l)) + (29 / 1377 : ℚ) * ((1 + b2) * (2 * l - 1) * (b2 - l)) + (73 / 918 : ℚ) * ((1 + b2) * (2 * l - 1) * (-l - a1)) + (277 / 1377 : ℚ) * ((l) * (2 * l - 1) * (b2 - l)) + (82 / 1377 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (2 * l - 1)) + (1 / 54 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (a2 - l)) :=
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h_m1a2 h_m1a3)) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_m1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3px h_p1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T3my h_p1a2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_m1a2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1a2) h_p1a2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1a2) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_m1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a2) h_p1a2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_h2l) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1a2) h_hl))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a2) h_m1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a2) h_p1b2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1a2) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_m1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a2 h_p1b2) h_p1a3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1a2) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1a2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1b2) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_h2l) h_xa2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_h2l) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_hl h_h2l) h_yb2))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_h2l h_h2l) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_h2l h_h2l) h_xa2)))
  have e : (11 / 1224 : ℚ) * ((1 - a2) * (1 - a3)) + (335 / 5508 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 - b2) * (2 * l - 1)) + (335 / 5508 : ℚ) * ((((a1 - l) * (b2 - 0) - (b1 - 0) * (a2 - l))) * (1 + b2) * (2 * l - 1)) + (103 / 5508 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (1 - b3)) + (103 / 5508 : ℚ) * ((((a1 - 0) * (b2 - -l) - (b1 - -l) * (a2 - 0))) * (1 + a2) * (1 + b3)) + (103 / 5508 : ℚ) * ((1 + a1) * (1 - a2) * (2 * l - 1)) + (1733 / 44064 : ℚ) * ((1 + a1) * (1 + a2) * (1 + a2)) + (103 / 11016 : ℚ) * ((1 + a1) * (1 + a2) * (1 - b2)) + (58 / 1377 : ℚ) * ((1 + a1) * (1 - b2) * (2 * l - 1)) + (103 / 5508 : ℚ) * ((1 + b1) * (1 + a2) * (1 + a2)) + (335 / 2754 : ℚ) * ((1 + b1) * (2 * l - 1) * (a2 - l)) + (29 / 1224 : ℚ) * ((1 - a2) * (1 - a2) * (l)) + (257 / 22032 : ℚ) * ((1 - a2) * (1 + a2) * (1 - b2)) + (343 / 14688 : ℚ) * ((1 - a2) * (1 + a2) * (1 + b2)) + (103 / 5508 : ℚ) * ((1 - a2) * (1 + a2) * (-l - b1)) + (11 / 2448 : ℚ) * ((1 - a2) * (1 - b2) * (1 + a3)) + (11 / 2448 : ℚ) * ((1 - a2) * (1 + b2) * (1 + a3)) + (515 / 44064 : ℚ) * ((1 + a2) * (1 + a2) * (b2 - l)) + (1733 / 44064 : ℚ) * ((1 + a2) * (1 + a2) * (-l - a1)) + (103 / 3672 : ℚ) * ((1 + a2) * (1 + b2) * (-l - a1)) + (169 / 7344 : ℚ) * ((1 + a2) * (2 * l - 1) * (a2 - l)) + (103 / 7344 : ℚ) * ((1 + a2) * (2 * l - 1) * (b2 - l)) + (29 / 1377 : ℚ) * ((1 - b2) * (2 * l - 1) * (b2 - l)) + (29 / 1377 : ℚ) * ((1 + b2) * (2 * l - 1) * (b2 - l)) + (73 / 918 : ℚ) * ((1 + b2) * (2 * l - 1) * (-l - a1)) + (277 / 1377 : ℚ) * ((l) * (2 * l - 1) * (b2 - l)) + (82 / 1377 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (2 * l - 1)) + (1 / 54 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (a2 - l)) = l * (2 / 3 - l) := by ring
  rw [← e]; exact hs

set_option maxHeartbeats 4000000 in
private theorem core_x3_y3 (a1 b1 a2 b2 a3 b3 l : ℚ) (hl : 1 / 2 ≤ l)
    (box : Box a1 b1 a2 b2 a3 b3) (hin : Inside l (a1, b1) (a2, b2) (a3, b3))
    (ha1 : a1 ≤ -l) (hb1 : b1 ≤ -l) (hx : l ≤ a3) (hy : l ≤ b3) :
    0 ≤ l * (2 / 3 - l) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := box
  obtain ⟨⟨i1_px, i2_px, i3_px⟩, ⟨i1_mx, i2_mx, i3_mx⟩, ⟨i1_py, i2_py, i3_py⟩, ⟨i1_my, i2_my, i3_my⟩⟩ := hin
  have h_T2mx : 0 ≤ ((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l)) := i2_mx.trans_eq (by simp only [det2, sub2])
  have h_T2py : 0 ≤ ((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0)) := i2_py.trans_eq (by simp only [det2, sub2])
  have h_ga1 : 0 ≤ -l - a1 := by linarith
  have h_gb1 : 0 ≤ -l - b1 := by linarith
  have h_h2l : 0 ≤ 2 * l - 1 := by linarith
  have h_hl : 0 ≤ l := by linarith
  have h_m1a2 : 0 ≤ 1 - a2 := by linarith
  have h_m1a3 : 0 ≤ 1 - a3 := by linarith
  have h_m1b2 : 0 ≤ 1 - b2 := by linarith
  have h_m1b3 : 0 ≤ 1 - b3 := by linarith
  have h_p1a1 : 0 ≤ 1 + a1 := by linarith
  have h_p1a2 : 0 ≤ 1 + a2 := by linarith
  have h_p1a3 : 0 ≤ 1 + a3 := by linarith
  have h_p1b1 : 0 ≤ 1 + b1 := by linarith
  have h_p1b2 : 0 ≤ 1 + b2 := by linarith
  have h_p1b3 : 0 ≤ 1 + b3 := by linarith
  have h_xa3 : 0 ≤ a3 - l := by linarith
  have h_yb3 : 0 ≤ b3 - l := by linarith
  have hs : 0 ≤ (103 / 5508 : ℚ) * ((1 + b1) * (1 + b3)) + (11 / 1224 : ℚ) * ((1 - a2) * (1 - b3)) + (103 / 5508 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - b2) * (1 + b3)) + (103 / 5508 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b2) * (1 + b3)) + (335 / 5508 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 - b2) * (2 * l - 1)) + (335 / 5508 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + b2) * (2 * l - 1)) + (103 / 2754 : ℚ) * ((1 + a1) * (1 + b3) * (1 + b3)) + (335 / 2754 : ℚ) * ((1 + a1) * (2 * l - 1) * (b3 - l)) + (58 / 1377 : ℚ) * ((1 + b1) * (1 - a3) * (2 * l - 1)) + (25 / 1377 : ℚ) * ((1 + b1) * (1 + a3) * (1 + b3)) + (103 / 5508 : ℚ) * ((1 + b1) * (1 - b3) * (2 * l - 1)) + (11 / 2448 : ℚ) * ((1 + a2) * (1 - b2) * (1 - b3)) + (11 / 2448 : ℚ) * ((1 + a2) * (1 + b2) * (1 - b3)) + (257 / 22032 : ℚ) * ((1 - b2) * (1 - b3) * (1 + b3)) + (103 / 5508 : ℚ) * ((1 - b2) * (1 + b3) * (-l - a1)) + (257 / 22032 : ℚ) * ((1 + b2) * (1 - b3) * (1 + b3)) + (103 / 5508 : ℚ) * ((1 + b2) * (1 + b3) * (-l - a1)) + (29 / 1377 : ℚ) * ((1 - a3) * (2 * l - 1) * (a3 - l)) + (53 / 11016 : ℚ) * ((1 + a3) * (1 - b3) * (1 + b3)) + (1 / 18 : ℚ) * ((1 + a3) * (1 + b3) * (-l - b1)) + (29 / 1377 : ℚ) * ((1 + a3) * (2 * l - 1) * (a3 - l)) + (73 / 918 : ℚ) * ((1 + a3) * (2 * l - 1) * (-l - b1)) + (29 / 1224 : ℚ) * ((1 - b3) * (1 - b3) * (l)) + (53 / 11016 : ℚ) * ((1 + b3) * (1 + b3) * (a3 - l)) + (1 / 36 : ℚ) * ((1 + b3) * (2 * l - 1) * (a3 - l)) + (1 / 108 : ℚ) * ((1 + b3) * (2 * l - 1) * (b3 - l)) + (277 / 1377 : ℚ) * ((l) * (2 * l - 1) * (a3 - l)) + (82 / 1377 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (2 * l - 1)) + (1 / 54 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (b3 - l)) :=
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h_p1b1 h_p1b3)) (mul_nonneg (by norm_num) (mul_nonneg h_m1a2 h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_m1b2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2mx h_p1b2) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_m1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_T2py h_p1b2) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_p1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a1 h_h2l) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_m1a3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_p1a3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b1 h_m1b3) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_m1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a2 h_p1b2) h_m1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_m1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b2 h_p1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_m1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b2 h_p1b3) h_ga1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1a3 h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_m1b3) h_p1b3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_p1b3) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1a3 h_h2l) h_gb1))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_m1b3 h_m1b3) h_hl))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b3 h_p1b3) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b3 h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_p1b3 h_h2l) h_yb3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_hl h_h2l) h_xa3))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_h2l h_h2l) h_h2l))) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_h2l h_h2l) h_yb3)))
  have e : (103 / 5508 : ℚ) * ((1 + b1) * (1 + b3)) + (11 / 1224 : ℚ) * ((1 - a2) * (1 - b3)) + (103 / 5508 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 - b2) * (1 + b3)) + (103 / 5508 : ℚ) * ((((a3 - -l) * (b1 - 0) - (b3 - 0) * (a1 - -l))) * (1 + b2) * (1 + b3)) + (335 / 5508 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 - b2) * (2 * l - 1)) + (335 / 5508 : ℚ) * ((((a3 - 0) * (b1 - l) - (b3 - l) * (a1 - 0))) * (1 + b2) * (2 * l - 1)) + (103 / 2754 : ℚ) * ((1 + a1) * (1 + b3) * (1 + b3)) + (335 / 2754 : ℚ) * ((1 + a1) * (2 * l - 1) * (b3 - l)) + (58 / 1377 : ℚ) * ((1 + b1) * (1 - a3) * (2 * l - 1)) + (25 / 1377 : ℚ) * ((1 + b1) * (1 + a3) * (1 + b3)) + (103 / 5508 : ℚ) * ((1 + b1) * (1 - b3) * (2 * l - 1)) + (11 / 2448 : ℚ) * ((1 + a2) * (1 - b2) * (1 - b3)) + (11 / 2448 : ℚ) * ((1 + a2) * (1 + b2) * (1 - b3)) + (257 / 22032 : ℚ) * ((1 - b2) * (1 - b3) * (1 + b3)) + (103 / 5508 : ℚ) * ((1 - b2) * (1 + b3) * (-l - a1)) + (257 / 22032 : ℚ) * ((1 + b2) * (1 - b3) * (1 + b3)) + (103 / 5508 : ℚ) * ((1 + b2) * (1 + b3) * (-l - a1)) + (29 / 1377 : ℚ) * ((1 - a3) * (2 * l - 1) * (a3 - l)) + (53 / 11016 : ℚ) * ((1 + a3) * (1 - b3) * (1 + b3)) + (1 / 18 : ℚ) * ((1 + a3) * (1 + b3) * (-l - b1)) + (29 / 1377 : ℚ) * ((1 + a3) * (2 * l - 1) * (a3 - l)) + (73 / 918 : ℚ) * ((1 + a3) * (2 * l - 1) * (-l - b1)) + (29 / 1224 : ℚ) * ((1 - b3) * (1 - b3) * (l)) + (53 / 11016 : ℚ) * ((1 + b3) * (1 + b3) * (a3 - l)) + (1 / 36 : ℚ) * ((1 + b3) * (2 * l - 1) * (a3 - l)) + (1 / 108 : ℚ) * ((1 + b3) * (2 * l - 1) * (b3 - l)) + (277 / 1377 : ℚ) * ((l) * (2 * l - 1) * (a3 - l)) + (82 / 1377 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (2 * l - 1)) + (1 / 54 : ℚ) * ((2 * l - 1) * (2 * l - 1) * (b3 - l)) = l * (2 / 3 - l) := by ring
  rw [← e]; exact hs

/-- The lowest-leftmost case. -/
theorem bound_minmin (a1 b1 a2 b2 a3 b3 l : ℚ) (hl : 1 / 2 ≤ l)
    (box : Box a1 b1 a2 b2 a3 b3) (hin : Inside l (a1, b1) (a2, b2) (a3, b3))
    (ha1 : a1 ≤ -l) (hb1 : b1 ≤ -l) (hx : l ≤ a2 ∨ l ≤ a3) (hy : l ≤ b2 ∨ l ≤ b3) :
    0 ≤ l * (2 / 3 - l) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact core_x2_y2 a1 b1 a2 b2 a3 b3 l hl box hin ha1 hb1 hx hy
  · exact core_x2_y3 a1 b1 a2 b2 a3 b3 l hl box hin ha1 hb1 hx hy
  · exact core_x3_y2 a1 b1 a2 b2 a3 b3 l hl box hin ha1 hb1 hx hy
  · exact core_x3_y3 a1 b1 a2 b2 a3 b3 l hl box hin ha1 hb1 hx hy

/-! ## 2. A quarter turn and a cyclic relabelling keep `Inside` -/

/-- The quarter turn `(x, y) ↦ (−y, x)`. -/
def rot (u : ℚ × ℚ) : ℚ × ℚ := (-u.2, u.1)

theorem inside_rot (l : ℚ) (u v w : ℚ × ℚ) (h : Inside l u v w) :
    Inside l (rot u) (rot v) (rot w) := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, ⟨h10, h11, h12⟩⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact h10.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h11.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h12.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h7.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h8.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h9.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h1.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h2.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h3.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h4.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h5.trans_eq (by simp only [det2, sub2, rot]; ring)
  · exact h6.trans_eq (by simp only [det2, sub2, rot]; ring)

theorem inside_cycle (l : ℚ) (u v w : ℚ × ℚ) (h : Inside l u v w) : Inside l v w u := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, ⟨h10, h11, h12⟩⟩ := h
  exact ⟨⟨h2, h3, h1⟩, ⟨h5, h6, h4⟩, ⟨h8, h9, h7⟩, ⟨h11, h12, h10⟩⟩

/-- The square, for a point. -/
def InSq (u : ℚ × ℚ) : Prop := -1 ≤ u.1 ∧ u.1 ≤ 1 ∧ -1 ≤ u.2 ∧ u.2 ≤ 1

theorem insq_rot (u : ℚ × ℚ) (h : InSq u) : InSq (rot u) := by
  obtain ⟨h1, h2, h3, h4⟩ := h; simp only [InSq, rot]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The four extreme directions are reached. -/
structure Roles (l : ℚ) (u v w : ℚ × ℚ) : Prop where
  maxx : l ≤ u.1 ∨ l ≤ v.1 ∨ l ≤ w.1
  minx : u.1 ≤ -l ∨ v.1 ≤ -l ∨ w.1 ≤ -l
  maxy : l ≤ u.2 ∨ l ≤ v.2 ∨ l ≤ w.2
  miny : u.2 ≤ -l ∨ v.2 ≤ -l ∨ w.2 ≤ -l

theorem roles_rot (l : ℚ) (u v w : ℚ × ℚ) (h : Roles l u v w) : Roles l (rot u) (rot v) (rot w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [rot]
  · rcases h4 with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rcases h3 with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · exact h1
  · exact h2

theorem roles_cycle (l : ℚ) (u v w : ℚ × ℚ) (h : Roles l u v w) : Roles l v w u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h1 with h | h | h
    exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
  · rcases h2 with h | h | h
    exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
  · rcases h3 with h | h | h
    exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
  · rcases h4 with h | h | h
    exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]

/-- **The first vertex lowest and leftmost.** -/
theorem bound_first (l : ℚ) (hl : 1 / 2 ≤ l) (u v w : ℚ × ℚ) (hu : InSq u) (hv : InSq v)
    (hw : InSq w) (hin : Inside l u v w) (hr : Roles l u v w) (h1 : u.1 ≤ -l) (h2 : u.2 ≤ -l) :
    0 ≤ l * (2 / 3 - l) := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v; obtain ⟨w1, w2⟩ := w
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu; obtain ⟨hv1, hv2, hv3, hv4⟩ := hv; obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
  simp only at *
  apply bound_minmin u1 u2 v1 v2 w1 w2 l hl ⟨hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4, hw1, hw2, hw3, hw4⟩
    hin h1 h2
  · rcases hr.maxx with h | h | h
    · exfalso; simp only at h; linarith
    · exact Or.inl h
    · exact Or.inr h
  · rcases hr.maxy with h | h | h
    · exfalso; simp only at h; linarith
    · exact Or.inl h
    · exact Or.inr h

/-- **The first vertex extreme in two adjacent directions.** A quarter turn, once, twice or three
times, makes it lowest and leftmost. -/
theorem bound_corner (l : ℚ) (hl : 1 / 2 ≤ l) (u v w : ℚ × ℚ) (hu : InSq u) (hv : InSq v)
    (hw : InSq w) (hin : Inside l u v w) (hr : Roles l u v w)
    (hc : (u.1 ≤ -l ∧ u.2 ≤ -l) ∨ (u.1 ≤ -l ∧ l ≤ u.2) ∨ (l ≤ u.1 ∧ l ≤ u.2) ∨
      (l ≤ u.1 ∧ u.2 ≤ -l)) :
    0 ≤ l * (2 / 3 - l) := by
  have r1 := fun (u v w : ℚ × ℚ) (h : Inside l u v w) => inside_rot l u v w h
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact bound_first l hl u v w hu hv hw hin hr h1 h2
  · -- one quarter turn: `(x, y) ↦ (−y, x)` sends (min x, max y) to (min, min)
    exact bound_first l hl _ _ _ (insq_rot _ hu) (insq_rot _ hv) (insq_rot _ hw) (r1 _ _ _ hin)
      (roles_rot l u v w hr) (by simp only [rot]; linarith) (by simp only [rot]; linarith)
  · exact bound_first l hl _ _ _ (insq_rot _ (insq_rot _ hu)) (insq_rot _ (insq_rot _ hv))
      (insq_rot _ (insq_rot _ hw)) (r1 _ _ _ (r1 _ _ _ hin))
      (roles_rot l _ _ _ (roles_rot l u v w hr)) (by simp only [rot]; linarith)
      (by simp only [rot]; linarith)
  · exact bound_first l hl _ _ _ (insq_rot _ (insq_rot _ (insq_rot _ hu)))
      (insq_rot _ (insq_rot _ (insq_rot _ hv))) (insq_rot _ (insq_rot _ (insq_rot _ hw)))
      (r1 _ _ _ (r1 _ _ _ (r1 _ _ _ hin)))
      (roles_rot l _ _ _ (roles_rot l _ _ _ (roles_rot l u v w hr))) (by simp only [rot]; linarith)
      (by simp only [rot]; linarith)

/-- **The vertex with the least `x` first**: then a vertex is extreme in two adjacent directions. -/
theorem bound_minx (l : ℚ) (hl : 1 / 2 ≤ l) (u v w : ℚ × ℚ) (hu : InSq u) (hv : InSq v)
    (hw : InSq w) (hin : Inside l u v w) (hr : Roles l u v w) (hux : u.1 ≤ -l) :
    0 ≤ l * (2 / 3 - l) := by
  have hc1 := inside_cycle l u v w hin
  have hc2 := inside_cycle l v w u hc1
  have hr1 := roles_cycle l u v w hr
  have hr2 := roles_cycle l v w u hr1
  have hl0 : 0 < l := by linarith
  rcases hr.miny with hy | hy | hy
  · exact bound_corner l hl u v w hu hv hw hin hr (Or.inl ⟨hux, hy⟩)
  · rcases hr.maxy with hY | hY | hY
    · exact bound_corner l hl u v w hu hv hw hin hr (Or.inr (Or.inl ⟨hux, hY⟩))
    · exfalso; linarith
    · rcases hr.maxx with hX | hX | hX
      · exfalso; linarith
      · exact bound_corner l hl v w u hv hw hu hc1 hr1 (Or.inr (Or.inr (Or.inr ⟨hX, hy⟩)))
      · exact bound_corner l hl w u v hw hu hv hc2 hr2 (Or.inr (Or.inr (Or.inl ⟨hX, hY⟩)))
  · rcases hr.maxy with hY | hY | hY
    · exact bound_corner l hl u v w hu hv hw hin hr (Or.inr (Or.inl ⟨hux, hY⟩))
    · rcases hr.maxx with hX | hX | hX
      · exfalso; linarith
      · exact bound_corner l hl v w u hv hw hu hc1 hr1 (Or.inr (Or.inr (Or.inl ⟨hX, hY⟩)))
      · exact bound_corner l hl w u v hw hu hv hc2 hr2 (Or.inr (Or.inr (Or.inr ⟨hX, hy⟩)))
    · exfalso; linarith

/-- **Some vertex is extreme in two adjacent directions**, and the bound follows. -/
theorem bound_inside (l : ℚ) (hl : 1 / 2 ≤ l) (u v w : ℚ × ℚ) (hu : InSq u) (hv : InSq v)
    (hw : InSq w) (hin : Inside l u v w) (hr : Roles l u v w) : 0 ≤ l * (2 / 3 - l) := by
  have hc1 := inside_cycle l u v w hin
  have hc2 := inside_cycle l v w u hc1
  have hr1 := roles_cycle l u v w hr
  have hr2 := roles_cycle l v w u hr1
  rcases hr.minx with hx | hx | hx
  · exact bound_minx l hl u v w hu hv hw hin hr hx
  · exact bound_minx l hl v w u hv hw hu hc1 hr1 hx
  · exact bound_minx l hl w u v hw hu hv hc2 hr2 hx

/-! ## 3. From mixtures to `Inside` -/

/-- The signed area of a mixture against the edge opposite the first state. -/
theorem area0 (x0 x1 x2 z0 z1 z2 w0 w1 w2 : ℚ) (hw : w0 + w1 + w2 = 1) :
    det2 (sub2 (x1, z1) (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2))
      (sub2 (x2, z2) (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2)) =
      w0 * det2 (sub2 (x1, z1) (x0, z0)) (sub2 (x2, z2) (x0, z0)) := by
  obtain rfl : w0 = 1 - w1 - w2 := by linarith
  simp only [det2, sub2]; ring

theorem area1 (x0 x1 x2 z0 z1 z2 w0 w1 w2 : ℚ) (hw : w0 + w1 + w2 = 1) :
    det2 (sub2 (x2, z2) (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2))
      (sub2 (x0, z0) (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2)) =
      w1 * det2 (sub2 (x1, z1) (x0, z0)) (sub2 (x2, z2) (x0, z0)) := by
  obtain rfl : w0 = 1 - w1 - w2 := by linarith
  simp only [det2, sub2]; ring

theorem area2 (x0 x1 x2 z0 z1 z2 w0 w1 w2 : ℚ) (hw : w0 + w1 + w2 = 1) :
    det2 (sub2 (x0, z0) (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2))
      (sub2 (x1, z1) (w0 * x0 + w1 * x1 + w2 * x2, w0 * z0 + w1 * z1 + w2 * z2)) =
      w2 * det2 (sub2 (x1, z1) (x0, z0)) (sub2 (x2, z2) (x0, z0)) := by
  obtain rfl : w0 = 1 - w1 - w2 := by linarith
  simp only [det2, sub2]; ring

/-- A mixture of three states, written out. -/
theorem holds3 (x z : ℕ → ℚ) (v : ℚ × ℚ) (h : Holds 3 x z v) :
    ∃ w0 w1 w2 : ℚ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧
      v = (w0 * x 0 + w1 * x 1 + w2 * x 2, w0 * z 0 + w1 * z 1 + w2 * z 2) := by
  obtain ⟨w, hw, h1, hx, hz⟩ := h
  simp only [sumTo] at h1 hx hz
  refine ⟨w 0, w 1, w 2, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), by linarith, ?_⟩
  ext <;> simp only <;> linarith

/-- The edge facts of one diamond point, for either orientation. -/
theorem edges_of_mix (x z : ℕ → ℚ) (d : ℚ × ℚ) (h : Holds 3 x z d) :
    let Δ := det2 (sub2 (x 1, z 1) (x 0, z 0)) (sub2 (x 2, z 2) (x 0, z 0))
    (0 < Δ → Edges (x 0, z 0) (x 1, z 1) (x 2, z 2) d) ∧
      (Δ < 0 → Edges (x 0, z 0) (x 2, z 2) (x 1, z 1) d) := by
  intro Δ
  obtain ⟨w0, w1, w2, h0, h1, h2, hw, rfl⟩ := holds3 x z d h
  show (0 < det2 (sub2 (x 1, z 1) (x 0, z 0)) (sub2 (x 2, z 2) (x 0, z 0)) → _) ∧
    (det2 (sub2 (x 1, z 1) (x 0, z 0)) (sub2 (x 2, z 2) (x 0, z 0)) < 0 → _)
  have e0 := area0 (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) w0 w1 w2 hw
  have e1 := area1 (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) w0 w1 w2 hw
  have e2 := area2 (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) w0 w1 w2 hw
  have swap : ∀ a b : ℚ × ℚ, det2 a b = -det2 b a := fun a b => by simp only [det2]; ring
  refine ⟨fun hΔ => ⟨?_, ?_, ?_⟩, fun hΔ => ⟨?_, ?_, ?_⟩⟩
  · rw [e0]; exact mul_nonneg h0 hΔ.le
  · rw [e1]; exact mul_nonneg h1 hΔ.le
  · rw [e2]; exact mul_nonneg h2 hΔ.le
  · rw [swap, e0]; have := mul_nonneg h0 (neg_nonneg.2 hΔ.le); linarith
  · rw [swap, e2]; have := mul_nonneg h2 (neg_nonneg.2 hΔ.le); linarith
  · rw [swap, e1]; have := mul_nonneg h1 (neg_nonneg.2 hΔ.le); linarith

/-! ## 4. The threshold -/

/-- A mixture is at most the largest value. -/
theorem le_some (w0 w1 w2 x0 x1 x2 c : ℚ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hw : w0 + w1 + w2 = 1) (h : w0 * x0 + w1 * x1 + w2 * x2 = c) : c ≤ x0 ∨ c ≤ x1 ∨ c ≤ x2 := by
  have m0 : x0 ≤ max x0 (max x1 x2) := le_max_left _ _
  have m1 : x1 ≤ max x0 (max x1 x2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have m2 : x2 ≤ max x0 (max x1 x2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc : c ≤ max x0 (max x1 x2) := by
    have p0 := mul_nonneg h0 (sub_nonneg.2 m0)
    have p1 := mul_nonneg h1 (sub_nonneg.2 m1)
    have p2 := mul_nonneg h2 (sub_nonneg.2 m2)
    have e : c - max x0 (max x1 x2) = -(w0 * (max x0 (max x1 x2) - x0) +
        w1 * (max x0 (max x1 x2) - x1) + w2 * (max x0 (max x1 x2) - x2)) := by
      linear_combination (-1 : ℚ) * h + max x0 (max x1 x2) * hw
    linarith
  rcases le_total x0 (max x1 x2) with hm | hm
  · rcases le_total x1 x2 with hm' | hm'
    · right; right; rw [max_eq_right hm, max_eq_right hm'] at hc; exact hc
    · right; left; rw [max_eq_right hm, max_eq_left hm'] at hc; exact hc
  · left; rw [max_eq_left hm] at hc; exact hc

theorem ge_some (w0 w1 w2 x0 x1 x2 c : ℚ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hw : w0 + w1 + w2 = 1) (h : w0 * x0 + w1 * x1 + w2 * x2 = c) : x0 ≤ c ∨ x1 ≤ c ∨ x2 ≤ c := by
  rcases le_some w0 w1 w2 (-x0) (-x1) (-x2) (-c) h0 h1 h2 hw (by linarith) with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- **No three states in the square hold the diamond above `2/3`.** -/
theorem triangle_bound (l : ℚ) (hl : 0 < l) (x z : ℕ → ℚ)
    (sq : ∀ i, i < 3 → -1 ≤ x i ∧ x i ≤ 1 ∧ -1 ≤ z i ∧ z i ≤ 1)
    (h1 : Holds 3 x z (l, 0)) (h2 : Holds 3 x z (-l, 0)) (h3 : Holds 3 x z (0, l))
    (h4 : Holds 3 x z (0, -l)) : l ≤ 2 / 3 := by
  by_contra hgt
  have hgt : 2 / 3 < l := lt_of_not_ge hgt
  have hl2 : 1 / 2 ≤ l := by linarith
  obtain ⟨a0, a1, a2, ha0, ha1, ha2, ha, hav⟩ := holds3 x z _ h1
  obtain ⟨b0, b1, b2, hb0, hb1, hb2, hb, hbv⟩ := holds3 x z _ h2
  obtain ⟨c0, c1, c2, hc0, hc1, hc2, hc, hcv⟩ := holds3 x z _ h3
  obtain ⟨d0, d1, d2, hd0, hd1, hd2, hd, hdv⟩ := holds3 x z _ h4
  simp only [Prod.mk.injEq] at hav hbv hcv hdv
  -- the triangle is not flat
  have hΔ : det2 (sub2 (x 1, z 1) (x 0, z 0)) (sub2 (x 2, z 2) (x 0, z 0)) ≠ 0 := by
    have key := diamond_nondegenerate (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) l a0 a1 a2 b0 b1 b2
      c0 c1 c2 ha (by linarith) (by linarith) hb (by linarith) (by linarith) hc (by linarith)
      (by linarith)
    have e : det3 1 1 1 (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) =
        det2 (sub2 (x 1, z 1) (x 0, z 0)) (sub2 (x 2, z 2) (x 0, z 0)) := by
      simp only [det3, det2, sub2]; ring
    rw [e] at key
    intro h0
    rw [h0, zero_mul] at key
    nlinarith
  -- the four directions are reached
  have hr : ∀ (p q r : ℕ), (p = 0 ∧ q = 1 ∧ r = 2) →
      Roles l (x p, z p) (x q, z q) (x r, z r) := by
    rintro p q r ⟨rfl, rfl, rfl⟩
    exact ⟨le_some a0 a1 a2 _ _ _ l ha0 ha1 ha2 ha (by linarith),
      ge_some b0 b1 b2 _ _ _ (-l) hb0 hb1 hb2 hb (by linarith),
      le_some c0 c1 c2 _ _ _ l hc0 hc1 hc2 hc (by linarith),
      ge_some d0 d1 d2 _ _ _ (-l) hd0 hd1 hd2 hd (by linarith)⟩
  have R := hr 0 1 2 ⟨rfl, rfl, rfl⟩
  have q0 : InSq (x 0, z 0) := sq 0 (by omega)
  have q1 : InSq (x 1, z 1) := sq 1 (by omega)
  have q2 : InSq (x 2, z 2) := sq 2 (by omega)
  have key : 0 ≤ l * (2 / 3 - l) := by
    rcases lt_or_gt_of_ne hΔ with hneg | hpos
    · have hin : Inside l (x 0, z 0) (x 2, z 2) (x 1, z 1) :=
        ⟨(edges_of_mix x z _ h1).2 hneg, (edges_of_mix x z _ h2).2 hneg,
          (edges_of_mix x z _ h3).2 hneg, (edges_of_mix x z _ h4).2 hneg⟩
      have R' : Roles l (x 0, z 0) (x 2, z 2) (x 1, z 1) := by
        obtain ⟨r1, r2, r3, r4⟩ := R
        refine ⟨?_, ?_, ?_, ?_⟩
        · rcases r1 with h | h | h
          exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
        · rcases r2 with h | h | h
          exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
        · rcases r3 with h | h | h
          exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
        · rcases r4 with h | h | h
          exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
      exact bound_inside l hl2 _ _ _ q0 q2 q1 hin R'
    · have hin : Inside l (x 0, z 0) (x 1, z 1) (x 2, z 2) :=
        ⟨(edges_of_mix x z _ h1).1 hpos, (edges_of_mix x z _ h2).1 hpos,
          (edges_of_mix x z _ h3).1 hpos, (edges_of_mix x z _ h4).1 hpos⟩
      exact bound_inside l hl2 _ _ _ q0 q1 q2 hin R
  nlinarith

/-- The attaining triangle `(−1, −1), (1, −1/3), (−1/3, 1)`, as functions on the states. -/
def triX (i : ℕ) : ℚ := if i = 0 then -1 else if i = 1 then 1 else -1 / 3
def triZ (i : ℕ) : ℚ := if i = 0 then -1 else if i = 1 then -1 / 3 else 1

/-- The weights `(u, v, w)` as a function on the states. -/
def wt (u v w : ℚ) (i : ℕ) : ℚ := if i = 0 then u else if i = 1 then v else w

private theorem holds_wt (u v w : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u + v + w = 1)
    (d : ℚ × ℚ) (hx : -u + v - w / 3 = d.1) (hz : -u - v / 3 + w = d.2) :
    Holds 3 triX triZ d := by
  refine ⟨wt u v w, fun i hi => ?_, ?_, ?_, ?_⟩
  · simp only [wt]; split_ifs <;> assumption
  · simp only [sumTo, wt]; norm_num; linarith
  · simp only [sumTo, wt, triX]; norm_num; linarith
  · simp only [sumTo, wt, triZ]; norm_num; linarith

/-- **Three states carry the four preparations exactly when `λ ≤ 2/3`.** -/
theorem three_states_iff (l : ℚ) (hl : 0 ≤ l) :
    (∃ x z : ℕ → ℚ, (∀ i, i < 3 → -1 ≤ x i ∧ x i ≤ 1 ∧ -1 ≤ z i ∧ z i ≤ 1) ∧
      Holds 3 x z (l, 0) ∧ Holds 3 x z (-l, 0) ∧ Holds 3 x z (0, l) ∧ Holds 3 x z (0, -l)) ↔
      l ≤ 2 / 3 := by
  constructor
  · rintro ⟨x, z, sq, h1, h2, h3, h4⟩
    rcases hl.lt_or_eq with hl | rfl
    · exact triangle_bound l hl x z sq h1 h2 h3 h4
    · norm_num
  · intro h
    -- shrink the attaining triangle's weights toward those of the centre `(1/4, 3/8, 3/8)`
    set t := 3 * l / 2 with ht
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 1 := by linarith
    refine ⟨triX, triZ, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [triX, triZ]; split_ifs <;> norm_num
    · exact holds_wt (1 / 4 * (1 - t)) (3 / 4 * t + 3 / 8 * (1 - t)) (1 / 4 * t + 3 / 8 * (1 - t))
        (by nlinarith) (by nlinarith) (by nlinarith) (by ring) _ (by simp only; linarith)
        (by simp only; linarith)
    · exact holds_wt (1 / 2 * t + 1 / 4 * (1 - t)) (3 / 8 * (1 - t)) (1 / 2 * t + 3 / 8 * (1 - t))
        (by nlinarith) (by nlinarith) (by nlinarith) (by ring) _ (by simp only; linarith)
        (by simp only; linarith)
    · exact holds_wt (1 / 4 * (1 - t)) (1 / 4 * t + 3 / 8 * (1 - t)) (3 / 4 * t + 3 / 8 * (1 - t))
        (by nlinarith) (by nlinarith) (by nlinarith) (by ring) _ (by simp only; linarith)
        (by simp only; linarith)
    · exact holds_wt (1 / 2 * t + 1 / 4 * (1 - t)) (1 / 2 * t + 3 / 8 * (1 - t)) (3 / 8 * (1 - t))
        (by nlinarith) (by nlinarith) (by nlinarith) (by ring) _ (by simp only; linarith)
        (by simp only; linarith)

end ObeliskV6.Analysis.Memory.TriangleDiamond
