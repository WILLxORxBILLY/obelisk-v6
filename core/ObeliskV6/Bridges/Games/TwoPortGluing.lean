import ObeliskV6.Bridges.Information.CrossRatioOdds

/-!
# Games — gluing at `m` shared ports adds `m − 1` cycles, and two-port holonomy splits `log 2`

Lean core only. Rational arithmetic.

**The stated choice:** representing a two-port structure by its binary relative polarity
`S ∈ {±1}` between the two ports with mean `c` (`law c s = (1 + c s)/2`), and gluing two
structures independently at one shared port (`series`) or conditioned on polarity agreement at two
shared ports (`parallel`).

**Gluing along ports.** Two connected structures glued at `m` shared vertices have cycle rank
`b₁(X) + b₁(Y) + (m − 1)` (`glue_rank`, the vertex–edge count behind Mayer–Vietoris): gluing along
one port adds nothing, along two ports one new cycle, one new relational bit.

**The two compositions.**
* `series`: in series (one shared port) independent polarities multiply: the composite polarity
  `S_X S_Y` has mean `c_X c_Y`.
* `agree_prob`, `parallel`: in parallel (two shared ports) the two polarities must agree; they do with
  probability `(1 + c_X c_Y)/2`, and given that they do, the common polarity has mean
  `c_X ⊕ c_Y = (c_X + c_Y)/(1 + c_X c_Y)`.
* `oplus_comm`, `oplus_assoc`: `⊕` is commutative and associative (it is the addition of rapidities,
  `tanh(a + b)`).

**Duality exchanges them.** `D(c) = (1 − c)/(1 + c)`.
* `dual_dual`: `D(D c) = c`.
* `dual_series`: `D(c_X c_Y) = D(c_X) ⊕ D(c_Y)`; `dual_parallel`: `D(c_X ⊕ c_Y) = D(c_X) D(c_Y)`.
  Series and parallel composition are exchanged by `D`, which on one edge (`c = tanh J`) is the
  Kramers–Wannier map `e^{−2J}`.

**The new bit and its split.** The new cycle's holonomy (`0` when the two constituents' polarities
agree, `ℓ` otherwise) has the law `Q(0) = (1 + c)/2`, `Q(ℓ) = (1 − c)/2`, `c = c_X c_Y`, derived from the
gluing law (`holo_total`, `holo_diff`). Its Fourier dual on `L = ℤ/2` gives the trivial character
`P(L⊥) = Q(L)/(2 Q(0)) = 1/(1 + c)` (`dual_orthogonality`). For `0 ≤ c ≤ 1` these are the largest
weights (`maxima`), so the min-entropies are `H∞(Q) = −log Q(0)` and `H∞(P) = −log P(L⊥)`, and
* `one_bit`: `Q(0) · P(L⊥) = 1/2`: **`H∞(Q) + H∞(P) = log 2`, split between the defined operational
  ratio `1/Q(0) = 2/(1 + c)` and spectral ratio `1/P(L⊥) = 1 + c`, whose product is `2` by
  definition of `holo0` and `dualTriv`.**
The balance point where the two increments are equal, `c = √2 − 1` (the self-dual point of `D`),
has no solution over `ℚ` and is stated over `ℝ` in `ObeliskV6.Analysis.Games.TwoPortGluingReal`.
-/

namespace ObeliskV6.Bridges.Games.TwoPortGluing

/-- The cycle rank of a connected graph, `E − V + 1`. -/
def rank (E V : Int) : Int := E - V + 1

/-- **Gluing two connected graphs at `m` shared vertices** (edges disjoint) adds `m − 1` cycles. -/
theorem glue_rank (E₁ V₁ E₂ V₂ m : Int) :
    rank (E₁ + E₂) (V₁ + V₂ - m) = rank E₁ V₁ + rank E₂ V₂ + (m - 1) := by
  unfold rank; omega

/-- `±1` as a rational. -/
def sg (b : Bool) : Rat := if b then -1 else 1

/-- The law of a polarity with mean `c`. -/
def law (c : Rat) (s : Bool) : Rat := (1 + c * sg s) / 2

theorem law_mean (c : Rat) : law c false * 1 + law c true * (-1) = c := by
  simp [law, sg]; grind

/-- **Series**: the product of two independent polarities has mean `c_X c_Y`. -/
theorem series (cx cy : Rat) :
    (law cx false * law cy false + law cx true * law cy true) -
      (law cx false * law cy true + law cx true * law cy false) = cx * cy := by
  simp [law, sg]; grind

/-- **The two polarities agree** with probability `(1 + c_X c_Y)/2`. -/
theorem agree_prob (cx cy : Rat) :
    law cx false * law cy false + law cx true * law cy true = (1 + cx * cy) / 2 := by
  simp [law, sg]; grind

/-- Rapidity addition. -/
def oplus (a b : Rat) : Rat := (a + b) / (1 + a * b)

theorem ne_of_pos {x : Rat} (h : 0 < x) : x ≠ 0 := fun e => by rw [e] at h; exact Rat.lt_irrefl h

/-- **Parallel**: given agreement, the common polarity has mean `c_X ⊕ c_Y`. -/
theorem parallel (cx cy : Rat) (h : 0 < 1 + cx * cy) :
    (law cx false * law cy false - law cx true * law cy true) /
      (law cx false * law cy false + law cx true * law cy true) = oplus cx cy := by
  rw [agree_prob]
  have hx : law cx false * law cy false - law cx true * law cy true = (cx + cy) / 2 := by
    simp [law, sg]; grind
  rw [hx]
  unfold oplus
  have h1 := ne_of_pos h
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have : (1 + cx * cy) * (1 + cx * cy)⁻¹ = 1 := Rat.mul_inv_cancel _ h1
  have h2 : (2 : Rat) * 2⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
  grind

theorem oplus_comm (a b : Rat) : oplus a b = oplus b a := by
  unfold oplus; rw [Rat.add_comm a b, Rat.mul_comm a b]

/-- `⊕` is associative wherever the denominators are positive. -/
theorem oplus_assoc (a b c : Rat) (hab : 0 < 1 + a * b) (hbc : 0 < 1 + b * c)
    (h3 : 0 < 1 + a * b + b * c + c * a) :
    oplus (oplus a b) c = oplus a (oplus b c) := by
  unfold oplus
  have e1 := ne_of_pos hab
  have e2 := ne_of_pos hbc
  have e3 := ne_of_pos h3
  -- both sides equal (a + b + c + abc) / (1 + ab + bc + ca)
  have lhs : (a + b) / (1 + a * b) + c = (a + b + c + a * b * c) / (1 + a * b) := by
    rw [Rat.div_def, Rat.div_def]
    have : (1 + a * b) * (1 + a * b)⁻¹ = 1 := Rat.mul_inv_cancel _ e1
    grind
  have lhs' : 1 + (a + b) / (1 + a * b) * c = (1 + a * b + b * c + c * a) / (1 + a * b) := by
    rw [Rat.div_def, Rat.div_def]
    have : (1 + a * b) * (1 + a * b)⁻¹ = 1 := Rat.mul_inv_cancel _ e1
    grind
  have rhs : a + (b + c) / (1 + b * c) = (a + b + c + a * b * c) / (1 + b * c) := by
    rw [Rat.div_def, Rat.div_def]
    have : (1 + b * c) * (1 + b * c)⁻¹ = 1 := Rat.mul_inv_cancel _ e2
    grind
  have rhs' : 1 + a * ((b + c) / (1 + b * c)) = (1 + a * b + b * c + c * a) / (1 + b * c) := by
    rw [Rat.div_def, Rat.div_def]
    have : (1 + b * c) * (1 + b * c)⁻¹ = 1 := Rat.mul_inv_cancel _ e2
    grind
  rw [lhs, lhs', rhs, rhs']
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def,
    Rat.inv_mul_rev, Rat.inv_inv, Rat.inv_mul_rev, Rat.inv_inv]
  have i1 : (1 + a * b) * (1 + a * b)⁻¹ = 1 := Rat.mul_inv_cancel _ e1
  have i2 : (1 + b * c) * (1 + b * c)⁻¹ = 1 := Rat.mul_inv_cancel _ e2
  grind

/-! ## Duality -/

/-- `D(c) = (1 − c)/(1 + c)`. -/
def dual (c : Rat) : Rat := (1 - c) / (1 + c)

theorem dual_pos_den (c : Rat) (h : 0 < 1 + c) : 0 < 1 + dual c := by
  unfold dual
  have e := ne_of_pos h
  have : 1 + (1 - c) / (1 + c) = 2 / (1 + c) := by
    rw [Rat.div_def, Rat.div_def]
    have : (1 + c) * (1 + c)⁻¹ = 1 := Rat.mul_inv_cancel _ e
    grind
  rw [this, Rat.div_def]
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr h)

theorem dual_dual (c : Rat) (h : 0 < 1 + c) : dual (dual c) = c := by
  unfold dual
  have e := ne_of_pos h
  have i : (1 + c) * (1 + c)⁻¹ = 1 := Rat.mul_inv_cancel _ e
  have n1 : 1 - (1 - c) / (1 + c) = 2 * c / (1 + c) := by
    rw [Rat.div_def, Rat.div_def]; grind
  have d1 : 1 + (1 - c) / (1 + c) = 2 / (1 + c) := by
    rw [Rat.div_def, Rat.div_def]; grind
  rw [n1, d1, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have h2 : (2 : Rat) * 2⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
  grind

/-- **Duality turns series into parallel.** -/
theorem dual_series (a b : Rat) (ha : 0 < 1 + a) (hb : 0 < 1 + b) (hab : 0 < 1 + a * b) :
    dual (a * b) = oplus (dual a) (dual b) := by
  unfold dual oplus
  have ea := ne_of_pos ha
  have eb := ne_of_pos hb
  have eab := ne_of_pos hab
  have ia : (1 + a) * (1 + a)⁻¹ = 1 := Rat.mul_inv_cancel _ ea
  have ib : (1 + b) * (1 + b)⁻¹ = 1 := Rat.mul_inv_cancel _ eb
  have iab : (1 + a * b) * (1 + a * b)⁻¹ = 1 := Rat.mul_inv_cancel _ eab
  have num : (1 - a) / (1 + a) + (1 - b) / (1 + b) =
      (2 - 2 * (a * b)) * ((1 + a)⁻¹ * (1 + b)⁻¹) := by
    rw [Rat.div_def, Rat.div_def]; grind
  have den : 1 + (1 - a) / (1 + a) * ((1 - b) / (1 + b)) =
      (2 + 2 * (a * b)) * ((1 + a)⁻¹ * (1 + b)⁻¹) := by
    rw [Rat.div_def, Rat.div_def]; grind
  rw [num, den, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_mul_rev, Rat.inv_inv,
    Rat.inv_inv]
  have e2 : (2 + 2 * (a * b)) ≠ 0 := by
    intro h0; have : (2 : Rat) * (1 + a * b) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h | h
    · exact absurd h (by decide)
    · exact eab h
  have i2 : (2 + 2 * (a * b)) * (2 + 2 * (a * b))⁻¹ = 1 := Rat.mul_inv_cancel _ e2
  have i3 : (2 + 2 * (a * b))⁻¹ = (1 + a * b)⁻¹ * 2⁻¹ := by
    rw [show (2 + 2 * (a * b)) = 2 * (1 + a * b) by grind, Rat.inv_mul_rev]
  rw [i3]
  have h2 : (2 : Rat) * 2⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
  grind

/-- **Duality turns parallel into series.** -/
theorem dual_parallel (a b : Rat) (ha : 0 < 1 + a) (hb : 0 < 1 + b) (hab : 0 < 1 + a * b) :
    dual (oplus a b) = dual a * dual b := by
  have h1 : 0 < 1 + dual a := dual_pos_den a ha
  have h2 : 0 < 1 + dual b := dual_pos_den b hb
  -- 1 + D(a)D(b) = 2(1 + ab)/((1 + a)(1 + b)) > 0
  have h12 : 0 < 1 + dual a * dual b := by
    unfold dual
    have ia : (1 + a) * (1 + a)⁻¹ = 1 := Rat.mul_inv_cancel _ (ne_of_pos ha)
    have ib : (1 + b) * (1 + b)⁻¹ = 1 := Rat.mul_inv_cancel _ (ne_of_pos hb)
    have : 1 + (1 - a) / (1 + a) * ((1 - b) / (1 + b)) =
        2 * (1 + a * b) * ((1 + a)⁻¹ * (1 + b)⁻¹) := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [this]
    exact Rat.mul_pos (Rat.mul_pos (by decide) hab)
      (Rat.mul_pos (Rat.inv_pos.mpr ha) (Rat.inv_pos.mpr hb))
  have := dual_series (dual a) (dual b) h1 h2 h12
  rw [dual_dual a ha, dual_dual b hb] at this
  rw [← this, dual_dual _ h12]

/-! ## The new bit and its split -/

/-- The holonomy of the new cycle: `0` when the two constituents' polarities agree. -/
def holo0 (cx cy : Rat) : Rat := law cx false * law cy false + law cx true * law cy true

/-- The holonomy `ℓ`: the polarities disagree. -/
def holoL (cx cy : Rat) : Rat := law cx false * law cy true + law cx true * law cy false

theorem holo_total (cx cy : Rat) : holo0 cx cy + holoL cx cy = 1 := by
  simp [holo0, holoL, law, sg]; grind

theorem holo_diff (cx cy : Rat) : holo0 cx cy - holoL cx cy = cx * cy := by
  simp [holo0, holoL, law, sg]; grind

/-- The Fourier dual of the holonomy law on `L = ℤ/2`, normalised: the trivial character has
weight `Q(0) + Q(ℓ)`, the sign character `Q(0) − Q(ℓ)`. -/
def dualTriv (cx cy : Rat) : Rat :=
  (holo0 cx cy + holoL cx cy) / ((holo0 cx cy + holoL cx cy) + (holo0 cx cy - holoL cx cy))

def dualSign (cx cy : Rat) : Rat :=
  (holo0 cx cy - holoL cx cy) / ((holo0 cx cy + holoL cx cy) + (holo0 cx cy - holoL cx cy))

/-- `P(L⊥) = Q(L) / (|L| Q(0))`: character orthogonality, with `|L| = 2`. -/
theorem dual_orthogonality (cx cy : Rat) (h : 0 < 1 + cx * cy) :
    dualTriv cx cy = (holo0 cx cy + holoL cx cy) / (2 * holo0 cx cy) := by
  unfold dualTriv
  congr 1
  have := holo_total cx cy; have := holo_diff cx cy
  grind

/-- With `0 ≤ c_X c_Y ≤ 1` the largest holonomy probability is `Q(0)` and the largest dual weight is
the trivial character's. -/
theorem maxima (cx cy : Rat) (h0 : 0 ≤ cx * cy) (h1 : cx * cy ≤ 1) :
    holoL cx cy ≤ holo0 cx cy ∧ dualSign cx cy ≤ dualTriv cx cy := by
  have ht := holo_total cx cy
  have hd := holo_diff cx cy
  constructor
  · grind
  · unfold dualSign dualTriv
    rw [ht, hd]
    have hp : 0 < 1 + cx * cy := by grind
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hp))

/-- **The new bit, split**: with `max Q = Q(0)` and `max P = P(trivial)` (`maxima`), the min-entropies
`H∞(Q) = −log Q(0)` (operational) and `H∞(P) = −log P(trivial)` (spectral) satisfy
`(1/Q(0)) · (1/P(trivial)) = 2`: `H∞(Q) + H∞(P) = log 2`, one bit. Derived from the gluing law
(`holo_total`, `holo_diff`) and the Fourier dual, with `Q(0) = (1 + c_X c_Y)/2` and
`P(trivial) = 1/(1 + c_X c_Y)`. -/
theorem one_bit (cx cy : Rat) (h0 : 0 ≤ cx * cy) :
    holo0 cx cy * dualTriv cx cy = 1 / 2 ∧ holo0 cx cy = (1 + cx * cy) / 2 ∧
      dualTriv cx cy = 1 / (1 + cx * cy) := by
  have ht := holo_total cx cy
  have hd := holo_diff cx cy
  have hp : 0 < 1 + cx * cy := by grind
  have hne : (1 + cx * cy) ≠ 0 := ne_of_pos hp
  have hq : holo0 cx cy = (1 + cx * cy) / 2 := by
    rw [Rat.div_def]
    have : (2 : Rat) * 2⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    grind
  have hP : dualTriv cx cy = 1 / (1 + cx * cy) := by
    unfold dualTriv; rw [ht, hd]
  refine ⟨?_, hq, hP⟩
  rw [hq, hP, Rat.div_def, Rat.div_def, Rat.div_def]
  have : (1 + cx * cy) * (1 + cx * cy)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
  grind

/-- `dual c = (1 − c)/(1 + c)` is the binary-response odds `CrossRatioOdds.odds (−c)`. -/
theorem dual_eq_odds_neg (c : Rat) :
    dual c = ObeliskV6.Bridges.Information.CrossRatioOdds.odds (-c) := by
  simp only [dual, ObeliskV6.Bridges.Information.CrossRatioOdds.odds]
  grind

end ObeliskV6.Bridges.Games.TwoPortGluing
