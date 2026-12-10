/-!
# Games — gluing along two ports creates one bit, split between two increments

Lean core only. Rational arithmetic.

A two-port structure is summarised by its relative polarity `S ∈ {±1}` between the two ports, with
mean `c` (`law c s = (1 + c s)/2`).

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

**The new bit and its split.** Conditioning on the constituents' own cycles being trivial, the new
cycle's holonomy `h = S_X S_Y` has `Q(0)/Q(L) = (1 + c)/2`, `c = c_X c_Y`, and the character dual to it
has `P(L⊥) = Q(L)/(2 Q(0)) = 1/(1 + c)`. With `Δ_op = log₂ Q(L)/Q(0)` and `Δ_spec = −log₂ P(L⊥)`:
* `split`: `(Q(L)/Q(0)) · (1/P(L⊥)) = 2`: **`Δ_op + Δ_spec = 1` bit exactly**, for every `c > −1`,
  with `Δ_spec = log₂(1 + c)`.
* `balanced_iff`: the two increments are equal (half a bit each) exactly when `(1 + c)² = 2`, that is
  `c_X c_Y = √2 − 1`: the self-dual point of `D` (`dual_selfdual_iff`: `D(c) = c ⟺ c² + 2c = 1`).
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

/-- The self-dual polarity: `D(c) = c ⟺ c² + 2c = 1`, that is `c = √2 − 1`. -/
theorem dual_selfdual_iff (c : Rat) (h : 0 < 1 + c) : dual c = c ↔ c * c + 2 * c = 1 := by
  unfold dual
  have e := ne_of_pos h
  have i : (1 + c) * (1 + c)⁻¹ = 1 := Rat.mul_inv_cancel _ e
  rw [Rat.div_def]
  constructor
  · intro hd
    have : (1 - c) = c * (1 + c) := by
      calc (1 - c) = (1 - c) * (1 + c)⁻¹ * (1 + c) := by grind
        _ = c * (1 + c) := by rw [hd]
    grind
  · intro hc
    have : 1 - c = c * (1 + c) := by grind
    rw [this]; grind

/-! ## The new bit and its split -/

/-- `Q(L)/Q(0)` for the new cycle: the inverse probability that its holonomy is trivial. -/
def opRatio (c : Rat) : Rat := 2 / (1 + c)

/-- `1/P(L⊥)`, with `P(L⊥) = Q(L)/(2 Q(0))`. -/
def specRatio (c : Rat) : Rat := 1 + c

/-- `P(L⊥) = Q(L) / (|L| Q(0))` with `|L| = 2`: the spectral weight of the sector blind to the new bit. -/
theorem spec_from_op (c : Rat) : 1 / specRatio c = opRatio c / 2 := by
  unfold specRatio opRatio
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul]
  have h2 : (2 : Rat) * 2⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
  grind

/-- **Exactly one bit**: `2^{Δ_op} · 2^{Δ_spec} = 2`. -/
theorem split (c : Rat) (h : 0 < 1 + c) : opRatio c * specRatio c = 2 := by
  unfold opRatio specRatio
  rw [Rat.div_def]
  have : (1 + c)⁻¹ * (1 + c) = 1 := Rat.inv_mul_cancel _ (ne_of_pos h)
  grind

/-- **Half a bit each** exactly when `(1 + c)² = 2`. -/
theorem balanced_iff (c : Rat) (h : 0 < 1 + c) : opRatio c = specRatio c ↔ (1 + c) * (1 + c) = 2 := by
  have hs := split c h
  constructor
  · intro he; rw [he] at hs; exact hs
  · intro hc
    unfold opRatio specRatio
    rw [Rat.div_def, ← hc]
    have : (1 + c) * (1 + c)⁻¹ = 1 := Rat.mul_inv_cancel _ (ne_of_pos h)
    grind

end ObeliskV6.Bridges.Games.TwoPortGluing
