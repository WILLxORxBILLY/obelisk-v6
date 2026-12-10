import Obelisk.Readings.Dynamics.Closure

/-!
# Reading: the classical memory cost of a reusable quarter-turn, against what indivisibility costs

Lean core only, over `ℚ`. Uses the tables of `Dynamics.Divisible` and the memory results of
`Dynamics.Closure`.

**The model.** Four preparations `±X, ±Z` at contrast `λ` are read by two probes `X`, `Z`; a state
is read by its pair of response means `(x, z)` in the square `[−1, 1]²`. A noisy quarter-turn with
retained contrast `r` sends the means `(x, z)` to `turn r (x, z) = (−r z, r x)`. A classical model
with `n` states gives each state a pair of means `(x i, z i)`, carries the turn by one stochastic
table `P` on the states (`Σ_i x i P i j = −r z j`, `Σ_i z i P i j = r x j`), and prepares each of
the four diamond points `(±λ, 0), (0, ±λ)` as a mixture of the states (`TurnModel`). The table `P`
is stochastic and the same at every use: the model is a time-homogeneous chain, so a semigroup.
By linearity the means of any mixture follow `turn r` at every use (`model_tracks_three`), so the
model reproduces every later sequence of turns and probes.

**What indivisibility costs.** The `X` reading of a `±X` preparation after `k` turns is the
symmetric table `sym2 m_k` with `m_k` the first mean of `turn r` applied `k` times to `(λ, 0)`:
`λ, 0, −r² λ, 0, …`. For every `λ ≠ 0` and `r ≠ 0` no table joins the first turn to the second
(`turnX_no_join`, `turnX_indivisible`), so the reading is indivisible, and no stochastic table `P`
gives it as `Pᵏ` applied to the reading at time `0` (`turnX_not_chain`). Independently of that, no
two-state model holds the diamond at any contrast `λ ≠ 0` (`two_states_fail`: two states' means lie
on one line, which cannot pass through `(±λ, 0)` and `(0, λ)`). So at least three states are needed,
at every nonzero contrast.

**What the memory costs.**
* `three_states_bound`: a three-state model of the turn that prepares a diamond of contrast
  `λ ≠ 0` has `3 r² ≤ 1`. Proof: the diamond forces the three states' means to be affinely
  independent (`diamond_nondegenerate`, through the product of determinants), so `P` is similar to
  `1 ⊕ turn r`; then `tr P = 1` and `tr P² = 1 − 2 r²` (`trace_one`, `trace_sq`), while a
  nonnegative `P` has `tr P² ≥ (tr P)² / 3 = 1/3`. No spectral region is cited.
* `three_states_suffice`: for every `0 ≤ r ≤ 1/2` the triangle `(−1, −1), (1, −1/3), (−1/3, 1)` of
  `Closure.triangle_holds_diamond` carries the turn, with the diamond at `λ = 2/3`.
* `four_states_suffice`: for every `0 ≤ r ≤ 1` and `0 ≤ λ ≤ 1` four states carry it: the means
  `(1, 0), (0, 1), (−1, 0), (0, −1)` and the table `r C₄ + (1 − r) U₄`.

**The exact threshold.** `three_states_iff`: for `0 ≤ r`, three states carry the turn (with the
diamond at `λ = 1/2`) exactly when `3 r² ≤ 1`. Up to `r = 1/2` the isosceles triangle
`(0, 1), (∓1, −1/2)` does it (`narrow_suffices`); from `1/2` to `1/√3` the triangle
`(0, 1), (∓1/(2r), −1/2)` does (`wide_suffices`), its base corners reaching the square's sides at
`r = 1/2` and its shape becoming equilateral at `r = 1/√3`.

**The answer.** `cost_is_indivisibility`: for every `r > 0` the `X` reading is indivisible, no
two-state model holds the diamond, and, with the diamond at contrast `1/2`, three states carry the
turn exactly when `3 r² ≤ 1`. So with the diamond at `1/2` a classical model needs three states
exactly when `3 r² ≤ 1`, and four always suffice; above `1/√3` the extra state is the trace bound's.

**Prior work.** The threshold is classical: `P` has eigenvalues `1, ± i r`, and the eigenvalues of
3 × 3 stochastic matrices fill the Dmitriev–Dynkin region (the triangle `1, ω, ω̄` with the segment
`[−1, 1]`; Dmitriev and Dynkin, Izv. Akad. Nauk SSSR Ser. Mat. 10 (1946); Karpelevič, ibid. 15
(1951); Kirkland, Laffey and Šmigoc, "The Karpelevič region revisited", arXiv:2005.02452), which
contains `i r` exactly when `3 r² ≤ 1`, with `⅓ I + ⅔ C₃` on the boundary. What this module adds is
the diamond model with explicit three-state constructions on both sides of `r = 1/2`, a
self-contained trace proof of the bound, and the comparison with the cost indivisibility forces.
-/

namespace Obelisk.Readings.Dynamics.MemoryCost

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open Obelisk.Readings.Dynamics.Closure

/-! ## 1. What indivisibility costs -/

/-- The noisy quarter-turn on the pair of response means. -/
def turn (r : Rat) (v : Rat × Rat) : Rat × Rat := (-r * v.2, r * v.1)

/-- `k` turns. -/
def turns (r : Rat) : Nat → Rat × Rat → Rat × Rat
  | 0, v => v
  | k + 1, v => turn r (turns r k v)

/-- The `X` reading of a `±X` preparation at contrast `λ` after `k` turns. -/
def turnX (l r : Rat) (k : Nat) : ChanceTable := sym2 (turns r k (l, 0)).1

/-- After one turn the mean is `0`, after two it is `−r² λ ≠ 0`: no table joins the first to the
second. -/
theorem turnX_no_join (l r : Rat) (hl : l ≠ 0) (hr : r ≠ 0) :
    ¬ DividesFrom 2 (turnX l r 1) (turnX l r 2) := by
  intro h
  obtain ⟨c, -, -, hc⟩ := (sym2_divides_iff _ _).1 h
  simp only [turns, turn] at hc
  have hz : r * (r * l) = 0 := by grind
  rcases Rat.mul_eq_zero.1 hz with h1 | h1
  · exact hr h1
  · rcases Rat.mul_eq_zero.1 h1 with h2 | h2
    · exact hr h2
    · exact hl h2

/-- **The `X` reading is indivisible at every nonzero contrast.** -/
theorem turnX_indivisible (l r : Rat) (hl : l ≠ 0) (hr : r ≠ 0) : Indivisible 2 (turnX l r) :=
  fun hD => turnX_no_join l r hl hr (hD 1 2 (by decide))

/-- **So it is no chain on its two readings**: no one stochastic table `P` gives the reading at
every time as `Pᵏ` applied to the reading at time `0` (else `P` would join time `1` to time `2`). -/
theorem turnX_not_chain (l r : Rat) (hl : l ≠ 0) (hr : r ≠ 0) :
    ¬ ∃ P, Stochastic 2 P ∧ ∀ k, TEq 2 (turnX l r k) (tmul 2 (iter 2 P k) (turnX l r 0)) := by
  rintro ⟨P, hP, h⟩
  apply turnX_no_join l r hl hr
  refine ⟨P, hP, fun i k hi hk => ?_⟩
  rw [h 2 i k hi hk]
  show tmul 2 (tmul 2 P (iter 2 P 1)) (turnX l r 0) i k = _
  rw [tmul_assoc]
  unfold tmul
  apply sumTo_congr; intro j hj
  rw [h 1 j k hj hk]; rfl

/-! ## 2. A classical model of the turn -/

/-- The point `v` is a mixture of the `n` states' means. -/
def Holds (n : Nat) (x z : Nat → Rat) (v : Rat × Rat) : Prop :=
  ∃ w : Nat → Rat, (∀ i, i < n → 0 ≤ w i) ∧ sumTo n w = 1 ∧
    sumTo n (fun i => w i * x i) = v.1 ∧ sumTo n (fun i => w i * z i) = v.2

/-- **An `n`-state model of the turn** with the four preparations at contrast `λ`: the means lie
in the square, one stochastic table `P` carries the turn, and the diamond is prepared. -/
def TurnModel (n : Nat) (r l : Rat) (x z : Nat → Rat) (P : ChanceTable) : Prop :=
  Stochastic n P ∧
  (∀ i, i < n → -1 ≤ x i ∧ x i ≤ 1 ∧ -1 ≤ z i ∧ z i ≤ 1) ∧
  (∀ j, j < n → sumTo n (fun i => x i * P i j) = -r * z j ∧ sumTo n (fun i => z i * P i j) = r * x j) ∧
  Holds n x z (l, 0) ∧ Holds n x z (-l, 0) ∧ Holds n x z (0, l) ∧ Holds n x z (0, -l)

/-- **The means follow the turn at every use**: for any amounts `p` on three states, the means of
`P p` are `turn r` of the means of `p`. So the model reproduces every later sequence. -/
theorem model_tracks_three (r l : Rat) (x z : Nat → Rat) (P : ChanceTable)
    (h : TurnModel 3 r l x z P) (p : Nat → Rat) :
    (sumTo 3 (fun i => x i * stepV 3 P p i), sumTo 3 (fun i => z i * stepV 3 P p i)) =
      turn r (sumTo 3 (fun j => x j * p j), sumTo 3 (fun j => z j * p j)) := by
  obtain ⟨-, -, hg, -⟩ := h
  obtain ⟨gx0, gz0⟩ := hg 0 (by omega)
  obtain ⟨gx1, gz1⟩ := hg 1 (by omega)
  obtain ⟨gx2, gz2⟩ := hg 2 (by omega)
  simp only [sumTo, stepV, turn] at *
  refine Prod.ext ?_ ?_ <;> simp only <;> grind

/-- **No two-state model.** Two states' means lie on one line, and a line through `(λ, 0)` and
`(−λ, 0)` misses `(0, λ)` when `λ ≠ 0`. -/
theorem two_states_fail (r l : Rat) (hl : l ≠ 0) (x z : Nat → Rat) (P : ChanceTable) :
    ¬ TurnModel 2 r l x z P := by
  rintro ⟨-, -, -, ⟨w, -, hw, hx, hz⟩, ⟨w', -, hw', hx', hz'⟩, ⟨u, -, hu, ux, uz⟩, -⟩
  simp only [sumTo] at hw hx hz hw' hx' hz' hu ux uz
  -- the three points at parameters `w 1`, `w' 1`, `u 1` on the segment from state 0 to state 1
  have e1 : (w 1 - w' 1) * (x 1 - x 0) = 2 * l := by grind
  have e2 : (w 1 - w' 1) * (z 1 - z 0) = 0 := by grind
  have hst : w 1 - w' 1 ≠ 0 := by intro h; rw [h] at e1; grind
  have hE : z 1 - z 0 = 0 := by
    rcases Rat.mul_eq_zero.mp e2 with h | h
    · exact absurd h hst
    · exact h
  have : z 0 = 0 := by
    have : z 0 + w 1 * (z 1 - z 0) = 0 := by grind
    rw [hE] at this; grind
  have : l = z 0 + u 1 * (z 1 - z 0) := by grind
  rw [hE] at this; grind

/-! ## 3. Three states cost `3 r² ≤ 1` -/

/-- The determinant of a 3×3 array, by rows. -/
def det3 (a b c d e f g h i : Rat) : Rat :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- **Preparing the diamond makes the three means affinely independent**: the determinant of the
rows `1, x, z` times that of the three preparation weights is `−2 λ²`. -/
theorem diamond_nondegenerate (x0 x1 x2 z0 z1 z2 l a0 a1 a2 b0 b1 b2 c0 c1 c2 : Rat)
    (ha : a0 + a1 + a2 = 1) (hax : x0 * a0 + x1 * a1 + x2 * a2 = l)
    (haz : z0 * a0 + z1 * a1 + z2 * a2 = 0)
    (hb : b0 + b1 + b2 = 1) (hbx : x0 * b0 + x1 * b1 + x2 * b2 = -l)
    (hbz : z0 * b0 + z1 * b1 + z2 * b2 = 0)
    (hc : c0 + c1 + c2 = 1) (hcx : x0 * c0 + x1 * c1 + x2 * c2 = 0)
    (hcz : z0 * c0 + z1 * c1 + z2 * c2 = l) :
    det3 1 1 1 x0 x1 x2 z0 z1 z2 * det3 a0 b0 c0 a1 b1 c1 a2 b2 c2 = -2 * l * l := by
  have key : det3 1 1 1 x0 x1 x2 z0 z1 z2 * det3 a0 b0 c0 a1 b1 c1 a2 b2 c2 =
      det3 (a0 + a1 + a2) (b0 + b1 + b2) (c0 + c1 + c2)
        (x0 * a0 + x1 * a1 + x2 * a2) (x0 * b0 + x1 * b1 + x2 * b2) (x0 * c0 + x1 * c1 + x2 * c2)
        (z0 * a0 + z1 * a1 + z2 * a2) (z0 * b0 + z1 * b1 + z2 * b2) (z0 * c0 + z1 * c1 + z2 * c2) := by
    unfold det3; grind
  rw [key, ha, hax, haz, hb, hbx, hbz, hc, hcx, hcz]
  unfold det3; grind

/-- **`tr P = 1`** for a table carrying the turn on affinely independent means (times the
determinant, which is then cancelled). -/
theorem trace_one (p00 p01 p02 p10 p11 p12 p20 p21 p22 x0 x1 x2 z0 z1 z2 r : Rat)
    (c0 : p00 + p10 + p20 = 1) (c1 : p01 + p11 + p21 = 1) (c2 : p02 + p12 + p22 = 1)
    (gx0 : x0 * p00 + x1 * p10 + x2 * p20 = -r * z0)
    (gx1 : x0 * p01 + x1 * p11 + x2 * p21 = -r * z1)
    (gx2 : x0 * p02 + x1 * p12 + x2 * p22 = -r * z2)
    (gz0 : z0 * p00 + z1 * p10 + z2 * p20 = r * x0)
    (gz1 : z0 * p01 + z1 * p11 + z2 * p21 = r * x1)
    (gz2 : z0 * p02 + z1 * p12 + z2 * p22 = r * x2) :
    det3 1 1 1 x0 x1 x2 z0 z1 z2 * (p00 + p11 + p22) = det3 1 1 1 x0 x1 x2 z0 z1 z2 := by
  unfold det3; grind

/-- **`tr P² = 1 − 2 r²`**, the trace of the square of `1 ⊕ turn r`. -/
theorem trace_sq (p00 p01 p02 p10 p11 p12 p20 p21 p22 x0 x1 x2 z0 z1 z2 r : Rat)
    (c0 : p00 + p10 + p20 = 1) (c1 : p01 + p11 + p21 = 1) (c2 : p02 + p12 + p22 = 1)
    (gx0 : x0 * p00 + x1 * p10 + x2 * p20 = -r * z0)
    (gx1 : x0 * p01 + x1 * p11 + x2 * p21 = -r * z1)
    (gx2 : x0 * p02 + x1 * p12 + x2 * p22 = -r * z2)
    (gz0 : z0 * p00 + z1 * p10 + z2 * p20 = r * x0)
    (gz1 : z0 * p01 + z1 * p11 + z2 * p21 = r * x1)
    (gz2 : z0 * p02 + z1 * p12 + z2 * p22 = r * x2) :
    det3 1 1 1 x0 x1 x2 z0 z1 z2 *
      (p00 * p00 + p11 * p11 + p22 * p22 + 2 * (p01 * p10 + p02 * p20 + p12 * p21)) =
    det3 1 1 1 x0 x1 x2 z0 z1 z2 * (1 - 2 * r * r) := by
  unfold det3; grind

/-- A nonnegative 3×3 table with trace `1` has trace of its square at least `1/3`. -/
theorem trace_sq_ge (p00 p11 p22 p01 p10 p02 p20 p12 p21 r : Rat)
    (h0 : 0 ≤ p01 * p10) (h1 : 0 ≤ p02 * p20) (h2 : 0 ≤ p12 * p21)
    (t1 : p00 + p11 + p22 = 1)
    (t2 : p00 * p00 + p11 * p11 + p22 * p22 + 2 * (p01 * p10 + p02 * p20 + p12 * p21) =
      1 - 2 * r * r) :
    3 * (r * r) ≤ 1 := by
  have s1 := Lean.Grind.OrderedRing.sq_nonneg (a := p00 - p11)
  have s2 := Lean.Grind.OrderedRing.sq_nonneg (a := p11 - p22)
  have s3 := Lean.Grind.OrderedRing.sq_nonneg (a := p00 - p22)
  have e : 3 * (p00 * p00 + p11 * p11 + p22 * p22) =
      (p00 + p11 + p22) * (p00 + p11 + p22) + ((p00 - p11) ^ 2 + (p11 - p22) ^ 2 + (p00 - p22) ^ 2) := by
    grind
  rw [t1] at e
  rw [Rat.mul_assoc 2 r r] at t2
  generalize p00 * p00 + p11 * p11 + p22 * p22 = A at e t2
  generalize (p00 - p11) ^ 2 = u at e s1
  generalize (p11 - p22) ^ 2 = v at e s2
  generalize (p00 - p22) ^ 2 = w at e s3
  generalize p01 * p10 = q1 at h0 t2
  generalize p02 * p20 = q2 at h1 t2
  generalize p12 * p21 = q3 at h2 t2
  generalize r * r = R at t2 ⊢
  grind

private theorem cancel_left {d a b : Rat} (hd : d ≠ 0) (h : d * a = d * b) : a = b := by
  have h' : d * (a - b) = 0 := by grind
  rcases Rat.mul_eq_zero.1 h' with h1 | h1
  · exact absurd h1 hd
  · grind

/-- **Three states carry the turn only when `3 r² ≤ 1`** (contrast at most `1/√3`), for any
nonzero preparation contrast. -/
theorem three_states_bound (r l : Rat) (x z : Nat → Rat) (P : ChanceTable) (hl : l ≠ 0)
    (h : TurnModel 3 r l x z P) : 3 * (r * r) ≤ 1 := by
  obtain ⟨⟨hpos, hsum⟩, -, hg, ⟨a, -, ha1, hax, haz⟩, ⟨b, -, hb1, hbx, hbz⟩,
    ⟨c, -, hc1, hcx, hcz⟩, -⟩ := h
  obtain ⟨gx0, gz0⟩ := hg 0 (by omega)
  obtain ⟨gx1, gz1⟩ := hg 1 (by omega)
  obtain ⟨gx2, gz2⟩ := hg 2 (by omega)
  have s0 := hsum 0 (by omega)
  have s1 := hsum 1 (by omega)
  have s2 := hsum 2 (by omega)
  simp only [sumTo] at *
  have hnd := diamond_nondegenerate (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) l (a 0) (a 1) (a 2)
    (b 0) (b 1) (b 2) (c 0) (c 1) (c 2) (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind)
  have hd : det3 1 1 1 (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) ≠ 0 := by
    intro h0
    rw [h0] at hnd
    have : l * l = 0 := by grind
    rcases Rat.mul_eq_zero.1 this with h1 | h1 <;> exact hl h1
  have t1 := trace_one (P 0 0) (P 0 1) (P 0 2) (P 1 0) (P 1 1) (P 1 2) (P 2 0) (P 2 1) (P 2 2)
    (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) r (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind)
  have t2 := trace_sq (P 0 0) (P 0 1) (P 0 2) (P 1 0) (P 1 1) (P 1 2) (P 2 0) (P 2 1) (P 2 2)
    (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) r (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind)
  have t1' : P 0 0 + P 1 1 + P 2 2 = 1 := cancel_left hd (by rw [t1]; grind)
  have t2' := cancel_left hd t2
  exact trace_sq_ge (P 0 0) (P 1 1) (P 2 2) (P 0 1) (P 1 0) (P 0 2) (P 2 0) (P 1 2) (P 2 1) r
    (Rat.mul_nonneg (hpos 0 1 (by omega) (by omega)) (hpos 1 0 (by omega) (by omega)))
    (Rat.mul_nonneg (hpos 0 2 (by omega) (by omega)) (hpos 2 0 (by omega) (by omega)))
    (Rat.mul_nonneg (hpos 1 2 (by omega) (by omega)) (hpos 2 1 (by omega) (by omega))) t1' t2'

/-! ## 4. Three states suffice up to `r = 1/2`; four states always -/

/-- The triangle's first means `−1, 1, −1/3`. -/
def triX (i : Nat) : Rat := if i = 0 then -1 else if i = 1 then 1 else -1/3
/-- The triangle's second means `−1, −1/3, 1`. -/
def triZ (i : Nat) : Rat := if i = 0 then -1 else if i = 1 then -1/3 else 1

/-- The weights of the half-turn image of vertex `j`. -/
def halfW (i j : Nat) : Rat :=
  if j = 0 then (if i = 0 then 1/4 else if i = 1 then 3/4 else 0)
  else if j = 1 then (if i = 0 then 0 else if i = 1 then 3/8 else 5/8)
  else (if i = 0 then 1/2 else if i = 1 then 1/8 else 3/8)

/-- The weights of the centre `(0, 0)`. -/
def centreW (i : Nat) : Rat := if i = 0 then 1/4 else 3/8

/-- The turn at contrast `r ≤ 1/2` on the triangle: `2r` of the half-contrast image, the rest at
the centre. -/
def triGate (r : Rat) : ChanceTable := fun i j =>
  if i < 3 ∧ j < 3 then 2 * r * halfW i j + (1 - 2 * r) * centreW i else 0

private theorem lt3 (i : Nat) (hi : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-- **Three states carry the turn for every `0 ≤ r ≤ 1/2`**, with the diamond at `λ = 2/3`. -/
theorem three_states_suffice (r : Rat) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) :
    TurnModel 3 r (2/3) triX triZ (triGate r) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rcases lt3 i hi with rfl | rfl | rfl <;> rcases lt3 j hj with rfl | rfl | rfl <;>
      simp [triGate, halfW, centreW] <;> grind
  · intro j hj
    rcases lt3 j hj with rfl | rfl | rfl <;> simp [sumTo, triGate, halfW, centreW] <;> grind
  · intro i hi
    rcases lt3 i hi with rfl | rfl | rfl <;> simp [triX, triZ] <;> decide +kernel
  · intro j hj
    rcases lt3 j hj with rfl | rfl | rfl <;>
      simp [sumTo, triGate, halfW, centreW, triX, triZ] <;> constructor <;> grind
  · exact ⟨fun i => if i = 0 then 0 else if i = 1 then 3/4 else 1/4,
      fun i _ => by dsimp only; split <;> (try split) <;> decide +kernel, by simp [sumTo]; decide +kernel,
      by simp [sumTo, triX]; decide +kernel, by simp [sumTo, triZ]; decide +kernel⟩
  · exact ⟨fun i => if i = 1 then 0 else 1/2,
      fun i _ => by dsimp only; split <;> decide +kernel, by simp [sumTo]; decide +kernel,
      by simp [sumTo, triX]; decide +kernel, by simp [sumTo, triZ]; decide +kernel⟩
  · exact ⟨fun i => if i = 0 then 0 else if i = 1 then 1/4 else 3/4,
      fun i _ => by dsimp only; split <;> (try split) <;> decide +kernel, by simp [sumTo]; decide +kernel,
      by simp [sumTo, triX]; decide +kernel, by simp [sumTo, triZ]; decide +kernel⟩
  · exact ⟨fun i => if i = 2 then 0 else 1/2,
      fun i _ => by dsimp only; split <;> decide +kernel, by simp [sumTo]; decide +kernel,
      by simp [sumTo, triX]; decide +kernel, by simp [sumTo, triZ]; decide +kernel⟩

/-- The square's means `(1, 0), (0, 1), (−1, 0), (0, −1)`. -/
def sqX (i : Nat) : Rat := if i = 0 then 1 else if i = 2 then -1 else 0
def sqZ (i : Nat) : Rat := if i = 1 then 1 else if i = 3 then -1 else 0

/-- `r C₄ + (1 − r) U₄`: the four-cycle with contrast `r`, the rest spread evenly. -/
def sqGate (r : Rat) : ChanceTable := fun i j =>
  if i < 4 ∧ j < 4 then r * (if i = (j + 1) % 4 then 1 else 0) + (1 - r) / 4 else 0

/-- Mixture weights: `λ` at state `k`, the rest spread evenly. -/
def sqW (l : Rat) (k i : Nat) : Rat := l * (if i = k then 1 else 0) + (1 - l) / 4

private theorem lt4 (i : Nat) (hi : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private theorem sq_holds (l : Rat) (h0 : 0 ≤ l) (h1 : l ≤ 1) (k : Nat) (hk : k < 4) :
    Holds 4 sqX sqZ (l * sqX k, l * sqZ k) := by
  refine ⟨sqW l k, fun i hi => ?_, ?_, ?_, ?_⟩
  · unfold sqW; split <;> grind
  · rcases lt4 k hk with rfl | rfl | rfl | rfl <;> simp [sumTo, sqW] <;> grind
  · rcases lt4 k hk with rfl | rfl | rfl | rfl <;> simp [sumTo, sqW, sqX] <;> grind
  · rcases lt4 k hk with rfl | rfl | rfl | rfl <;> simp [sumTo, sqW, sqZ] <;> grind

/-- **Four states carry the turn for every `0 ≤ r ≤ 1`**, with the diamond at any `0 ≤ λ ≤ 1`. -/
theorem four_states_suffice (r l : Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    TurnModel 4 r l sqX sqZ (sqGate r) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rcases lt4 i hi with rfl | rfl | rfl | rfl <;> rcases lt4 j hj with rfl | rfl | rfl | rfl <;>
      simp [sqGate] <;> grind
  · intro j hj
    rcases lt4 j hj with rfl | rfl | rfl | rfl <;> simp [sumTo, sqGate] <;> grind
  · intro i hi
    rcases lt4 i hi with rfl | rfl | rfl | rfl <;> simp [sqX, sqZ] <;> decide +kernel
  · intro j hj
    rcases lt4 j hj with rfl | rfl | rfl | rfl <;>
      simp [sumTo, sqGate, sqX, sqZ] <;> constructor <;> grind
  · have := sq_holds l hl0 hl1 0 (by omega); simp [sqX, sqZ] at this; exact this
  · have := sq_holds l hl0 hl1 2 (by omega); simp [sqX, sqZ] at this; rwa [show l * -1 = -l by grind] at this
  · have := sq_holds l hl0 hl1 1 (by omega); simp [sqX, sqZ] at this; exact this
  · have := sq_holds l hl0 hl1 3 (by omega); simp [sqX, sqZ] at this; rwa [show l * -1 = -l by grind] at this

/-! ## 5. Memory cost against indivisibility -/

/-- **At `r = 1/2` the memory cost is exactly what indivisibility forces**: the `X` reading is
indivisible, no two-state model holds the diamond, and three states carry the whole process. -/
theorem cost_is_indivisibility_at_half :
    Indivisible 2 (turnX (2/3) (1/2)) ∧ (∀ x z P, ¬ TurnModel 2 (1/2) (2/3) x z P) ∧
    TurnModel 3 (1/2) (2/3) triX triZ (triGate (1/2)) :=
  ⟨turnX_indivisible _ _ (by decide +kernel) (by decide +kernel),
    two_states_fail _ _ (by decide +kernel),
    three_states_suffice _ (by decide +kernel) (by decide +kernel)⟩

/-- **At `r = 3/4` it is one more**: the reading is indivisible, three states do not suffice
(`3 r² > 1`), four do. -/
theorem cost_exceeds_indivisibility_at_three_quarters :
    Indivisible 2 (turnX (2/3) (3/4)) ∧ (∀ x z P, ¬ TurnModel 3 (3/4) (2/3) x z P) ∧
    TurnModel 4 (3/4) (2/3) sqX sqZ (sqGate (3/4)) := by
  refine ⟨turnX_indivisible _ _ (by decide +kernel) (by decide +kernel), fun x z P h => ?_,
    four_states_suffice _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩
  have := three_states_bound _ _ x z P (by decide +kernel) h
  revert this; decide +kernel

/-! ## 6. The exact threshold: three states exactly when `3 r² ≤ 1` -/

/-- Three weights as a function on `0, 1, 2`. -/
def w3 (u v w : Rat) (i : Nat) : Rat := if i = 0 then u else if i = 1 then v else w

/-- A table on three states from its three columns. -/
def cols3 (c0 c1 c2 : Nat → Rat) : ChanceTable := fun i j =>
  if i < 3 ∧ j < 3 then (if j = 0 then c0 i else if j = 1 then c1 i else c2 i) else 0

/-- The isosceles triangle `(0, 1), (−a, −1/2), (a, −1/2)`. -/
def isoX (a : Rat) : Nat → Rat := w3 0 (-a) a
def isoZ : Nat → Rat := w3 1 (-1/2) (-1/2)

/-- The turn on the triangle with `a = 1`, for `r ≤ 1/2`. -/
def narrowGate (r : Rat) : ChanceTable :=
  cols3 (w3 (1/3) ((2 + 3 * r) / 6) ((2 - 3 * r) / 6))
    (w3 ((1 - 2 * r) / 3) ((r + 4) / 12) ((7 * r + 4) / 12))
    (w3 ((2 * r + 1) / 3) ((4 - 7 * r) / 12) ((4 - r) / 12))

/-- The turn on the triangle with `a = 1/(2r)`, for `1/2 ≤ r` and `3 r² ≤ 1`. -/
def wideGate (r : Rat) : ChanceTable :=
  cols3 (w3 (1/3) ((3 * r * r + 1) / 3) ((1 - 3 * r * r) / 3))
    (w3 0 ((1 - r * r) / 2) ((r * r + 1) / 2))
    (w3 (2/3) ((1 - 3 * r * r) / 6) ((3 * r * r + 1) / 6))

private theorem holds_w3 (x z : Nat → Rat) (u v w : Rat) (p : Rat × Rat)
    (h0 : 0 ≤ u) (h1 : 0 ≤ v) (h2 : 0 ≤ w) (hs : u + v + w = 1)
    (hx : u * x 0 + v * x 1 + w * x 2 = p.1) (hz : u * z 0 + v * z 1 + w * z 2 = p.2) :
    Holds 3 x z p := by
  refine ⟨w3 u v w, fun i hi => ?_, ?_, ?_, ?_⟩
  · rcases lt3 i hi with rfl | rfl | rfl <;> simp [w3] <;> assumption
  · simp [sumTo, w3]; grind
  · simp [sumTo, w3]; grind
  · simp [sumTo, w3]; grind

/-- **Three states carry the turn for every `0 ≤ r ≤ 1/2`** on the triangle `a = 1`, with the
diamond at `λ = 1/2`. -/
theorem narrow_suffices (r : Rat) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) :
    TurnModel 3 r (1/2) (isoX 1) isoZ (narrowGate r) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rcases lt3 i hi with rfl | rfl | rfl <;> rcases lt3 j hj with rfl | rfl | rfl <;>
      simp [narrowGate, cols3, w3] <;> grind
  · intro j hj
    rcases lt3 j hj with rfl | rfl | rfl <;> simp [sumTo, narrowGate, cols3, w3] <;> grind
  · intro i hi
    rcases lt3 i hi with rfl | rfl | rfl <;> simp [isoX, isoZ, w3] <;> decide +kernel
  · intro j hj
    rcases lt3 j hj with rfl | rfl | rfl <;>
      simp [sumTo, narrowGate, cols3, w3, isoX, isoZ] <;> constructor <;> grind
  · exact holds_w3 _ _ (1/3) (1/12) (7/12) _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [isoX, w3]; decide +kernel)
      (by simp [isoZ, w3]; decide +kernel)
  · exact holds_w3 _ _ (1/3) (7/12) (1/12) _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [isoX, w3]; decide +kernel)
      (by simp [isoZ, w3]; decide +kernel)
  · exact holds_w3 _ _ (2/3) (1/6) (1/6) _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [isoX, w3]; decide +kernel)
      (by simp [isoZ, w3]; decide +kernel)
  · exact holds_w3 _ _ 0 (1/2) (1/2) _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [isoX, w3]; decide +kernel)
      (by simp [isoZ, w3]; decide +kernel)

/-- **Three states carry the turn for every `1/2 ≤ r` with `3 r² ≤ 1`** on the triangle
`a = 1/(2r)` (`2 a r = 1`), with the diamond at `λ = 1/2`. -/
theorem wide_suffices (r a : Rat) (ha : 2 * a * r = 1) (h1 : 1/2 ≤ r) (h2 : 3 * (r * r) ≤ 1) :
    TurnModel 3 r (1/2) (isoX a) isoZ (wideGate r) := by
  have hr : 0 ≤ r := by grind
  have hrr : 0 ≤ r * r := Rat.mul_nonneg hr hr
  have hr1 : r ≤ 1 := by
    have : r * r ≤ 1 := by grind
    apply Classical.byContradiction; intro hc
    have hc' : 1 < r := by grind
    have : 1 * r < r * r := Rat.mul_lt_mul_of_pos_right hc' (by grind)
    grind
  have hr23 : 3 * r ≤ 2 := by
    apply Classical.byContradiction; intro hc
    have hc' : 2 < 3 * r := by grind
    have : 2 * r < 3 * r * r := Rat.mul_lt_mul_of_pos_right hc' (by grind)
    grind
  have ha0 : 0 ≤ a := by
    apply Classical.byContradiction; intro hc
    have : 2 * a * r ≤ 0 := by
      have h' : 0 ≤ (-(2 * a)) * r := Rat.mul_nonneg (by grind) hr
      grind
    grind
  have ha1 : a ≤ 1 := by
    have : a * 1 ≤ a * (2 * r) := Rat.mul_le_mul_of_nonneg_left (by grind) ha0
    grind
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rcases lt3 i hi with rfl | rfl | rfl <;> rcases lt3 j hj with rfl | rfl | rfl <;>
      simp [wideGate, cols3, w3] <;> grind
  · intro j hj
    rcases lt3 j hj with rfl | rfl | rfl <;> simp [sumTo, wideGate, cols3, w3] <;> grind
  · intro i hi
    rcases lt3 i hi with rfl | rfl | rfl <;> simp [isoX, isoZ, w3] <;> grind
  · intro j hj
    rcases lt3 j hj with rfl | rfl | rfl <;>
      simp [sumTo, wideGate, cols3, w3, isoX, isoZ] <;> constructor <;> grind
  · exact holds_w3 _ _ (1/3) ((2 - 3 * r) / 6) ((3 * r + 2) / 6) _ (by decide +kernel)
      (by grind) (by grind) (by grind) (by simp [isoX, w3]; grind) (by simp [isoZ, w3]; grind)
  · exact holds_w3 _ _ (1/3) ((3 * r + 2) / 6) ((2 - 3 * r) / 6) _ (by decide +kernel)
      (by grind) (by grind) (by grind) (by simp [isoX, w3]; grind) (by simp [isoZ, w3]; grind)
  · exact holds_w3 _ _ (2/3) (1/6) (1/6) _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [isoX, w3]; grind)
      (by simp [isoZ, w3]; decide +kernel)
  · exact holds_w3 _ _ 0 (1/2) (1/2) _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [isoX, w3]; grind)
      (by simp [isoZ, w3]; decide +kernel)

/-- **The exact threshold.** For `0 ≤ r`, three states carry the turn with the diamond at
`λ = 1/2` exactly when `3 r² ≤ 1`. -/
theorem three_states_iff (r : Rat) (h0 : 0 ≤ r) :
    (∃ x z P, TurnModel 3 r (1/2) x z P) ↔ 3 * (r * r) ≤ 1 := by
  constructor
  · rintro ⟨x, z, P, h⟩
    exact three_states_bound r (1/2) x z P (by decide +kernel) h
  · intro h
    by_cases hr : r ≤ 1/2
    · exact ⟨_, _, _, narrow_suffices r h0 hr⟩
    · have hr' : 1/2 ≤ r := by grind
      have hne : r ≠ 0 := by grind
      refine ⟨_, _, _, wide_suffices r (1 / (2 * r)) ?_ hr' h⟩
      have h2 : (2 * r) ≠ 0 := by grind
      calc 2 * (1 / (2 * r)) * r = (2 * r) * (2 * r)⁻¹ := by grind
        _ = 1 := Rat.mul_inv_cancel _ h2

/-- **The memory cost is exactly what indivisibility costs, up to `1/√3`**: for every `r > 0` with
`3 r² ≤ 1` the `X` reading is no two-state chain and three states carry the whole process; for
`3 r² > 1` three do not and four do. -/
theorem cost_is_indivisibility (r : Rat) (h0 : 0 < r) :
    Indivisible 2 (turnX (1/2) r) ∧ (¬ ∃ x z P, TurnModel 2 r (1/2) x z P) ∧
    ((∃ x z P, TurnModel 3 r (1/2) x z P) ↔ 3 * (r * r) ≤ 1) :=
  ⟨turnX_indivisible _ _ (by decide +kernel) (by grind),
    fun ⟨x, z, P, h⟩ => two_states_fail r (1/2) (by decide +kernel) x z P h,
    three_states_iff r (by grind)⟩

end Obelisk.Readings.Dynamics.MemoryCost
