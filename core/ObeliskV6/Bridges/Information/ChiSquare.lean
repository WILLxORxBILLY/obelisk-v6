import ObeliskV6.Tables

/-!
# The hidden part of the endpoint table is information: `Q` is the χ² information

Lean core only. Finite sums of rationals; no logarithm, distance or angle.

A *law* on `n × n` cells is a table of rationals. Its *margins* are its row sums and its column
sums. Its **χ² information** `chiInfo n p` is the χ² divergence of `p` from the product of its own
margins,
`chiInfo n p = Σ_{a,b} (p a b − r a · c b)² / (r a · c b)`, with `r`, `c` the two margins of `p`.
It is zero exactly on products, and it is the second-order term of the mutual information between
the row and the column read from `p`: `I(p) = ½ χ²(p ‖ r ⊗ c) + O(δ³)` (Pearson; Csiszár).
The logarithmic statement is not made here (it needs Mathlib, `ObeliskV6/Analysis/Information/`);
this module proves the exact identity on the χ² side.

**The stated choice:** the uniform reference law `1/n²` (`law n ε t a b = 1/n² + ε · t a b`, the
uniform law moved by `ε` in the direction of an integer table `t` of `ObeliskV6.Tables`).

Proved:
* `law_rowM`, `law_colM`: the margins of `law n ε t` are `1/n + ε·(row sum of t)` and
  `1/n + ε·(column sum of t)`.
* `uniform_margins_iff_hidden`: for `ε ≠ 0`, the law has the uniform margins `1/n` exactly when
  `t` is hidden (`Tables.Hidden`). So the hidden tables are exactly the directions in which a law
  can move without any change that the margins see.
* `chiInfo_law_hidden`: for `n > 0` and hidden `t`,
  `chiInfo n (law n ε t) = 2 · n² · ε² · Q n t`, where `Q` is the sum of 2×2 permanents of
  `ObeliskV6.Tables`. With `Tables.Q_hidden_all` (`2Q = Σ t²`), around the chosen uniform reference
  `Q` restricted to hidden tables equals the χ² information up to the fixed factor `n² ε²`.
* `chiInfo_law_hidden_nonneg`, `chiInfo_law_hidden_eq_zero_iff`: the χ² information of the law is
  `≥ 0`, and for `ε ≠ 0` it is zero exactly when `Q n t = 0`.
* `weighted_margins_break`: with margins that are not uniform the proportionality fails. At
  `n = 3`, with row weights `(1/2, 1/4, 1/4)` and column weights `(1/3, 1/3, 1/3)`, the two hidden
  squares `sq 2 0 0` and `sq 2 1 1` have the same `Q` (both `2`) and different χ² sums against the
  weighted product (`36` and `48`). So `Q` is the information metric of the uniform reference, and
  a weighting of the margins changes the metric on the hidden part.

Source: obelisk-v5 sessions, `seam-bridge/align_arena.py` §4 (copy in v6: `engine/arena/align_arena.py`),
which measured `lim I/ε² = n² Q(t)` numerically at `n = 3, 4, 6`; the exact χ² identity is the
two-line proof written out here.
-/
namespace ObeliskV6.Bridges.Information.ChiSquare

open ObeliskV6.Tables (Hidden Q sumSq rowSum colSum Q_hidden_all)

/-- Finite sums of rationals, `f 0 + … + f (k−1)` (`ObeliskV6.Sums.S` at `Rat`). -/
abbrev RS (k : Nat) (f : Nat → Rat) : Rat := ObeliskV6.Sums.S k f

/-- Row margin of a law. -/
def rowM (n : Nat) (p : Nat → Nat → Rat) (a : Nat) : Rat := RS n (fun b => p a b)

/-- Column margin of a law. -/
def colM (n : Nat) (p : Nat → Nat → Rat) (b : Nat) : Rat := RS n (fun a => p a b)

/-- The χ² divergence of `p` from a reference `q`, on `n × n` cells. -/
def chiSq (n : Nat) (p q : Nat → Nat → Rat) : Rat :=
  RS n (fun a => RS n (fun b => (p a b - q a b) * (p a b - q a b) / q a b))

/-- The χ² information of a law: its χ² divergence from the product of its own margins. -/
def chiInfo (n : Nat) (p : Nat → Nat → Rat) : Rat :=
  chiSq n p (fun a b => rowM n p a * colM n p b)

/-- The uniform law moved by `ε` in the direction of the integer table `t`. -/
def law (n : Nat) (ε : Rat) (t : Nat → Nat → Int) (a b : Nat) : Rat :=
  1 / ((n : Rat) * n) + ε * (t a b : Rat)

/-! ## Sums of rationals -/

theorem RS_zero (k : Nat) : RS k (fun _ => (0 : Rat)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => show RS k (fun _ => (0 : Rat)) + 0 = 0; rw [ih]; grind

theorem RS_ext {k : Nat} {f g : Nat → Rat} (h : ∀ i, i < k → f i = g i) : RS k f = RS k g :=
  ObeliskV6.Sums.S_ext h

theorem RS_add (k : Nat) (f g : Nat → Rat) : RS k (fun i => f i + g i) = RS k f + RS k g :=
  ObeliskV6.Sums.S_add k f g

theorem RS_mul (k : Nat) (c : Rat) (f : Nat → Rat) : RS k (fun i => c * f i) = c * RS k f :=
  ObeliskV6.Sums.S_mul k c f

theorem RS_const (k : Nat) (c : Rat) : RS k (fun _ => c) = (k : Rat) * c := by
  induction k with
  | zero => show (0 : Rat) = ((0 : Nat) : Rat) * c; simp
  | succ k ih =>
    show RS k (fun _ => c) + c = ((k + 1 : Nat) : Rat) * c
    rw [ih]; push_cast; grind

/-- The cast `Int → Rat` of a `Tables` sum. -/
theorem cast_S (k : Nat) (f : Nat → Int) :
    ((ObeliskV6.Tables.S k f : Int) : Rat) = RS k (fun i => (f i : Rat)) := by
  induction k with
  | zero => show ((0 : Int) : Rat) = 0; simp
  | succ k ih =>
    show ((ObeliskV6.Tables.S k f + f k : Int) : Rat) = RS k (fun i => (f i : Rat)) + (f k : Rat)
    rw [Rat.intCast_add, ih]

theorem sq_nonneg' (e : Rat) : 0 ≤ e * e := by
  rcases Rat.le_total (a := 0) (b := e) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -e := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-! ## Margins of the family -/

theorem law_rowM (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int) (a : Nat) :
    rowM n (law n ε t) a = 1 / (n : Rat) + ε * (rowSum n t a : Rat) := by
  unfold rowM law
  rw [RS_add, RS_const, RS_mul, rowSum, cast_S]
  have : (n : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  congr 1
  grind

theorem law_colM (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int) (b : Nat) :
    colM n (law n ε t) b = 1 / (n : Rat) + ε * (colSum n t b : Rat) := by
  unfold colM law
  rw [RS_add, RS_const, RS_mul, colSum, cast_S]
  have : (n : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  congr 1
  grind

/-- For `ε ≠ 0` the law keeps the uniform margins exactly when `t` is hidden. -/
theorem uniform_margins_iff_hidden (n : Nat) (hn : 0 < n) {ε : Rat} (hε : ε ≠ 0)
    (t : Nat → Nat → Int) :
    ((∀ a, a < n → rowM n (law n ε t) a = 1 / (n : Rat)) ∧
      (∀ b, b < n → colM n (law n ε t) b = 1 / (n : Rat))) ↔ Hidden n t := by
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have h := hr a ha
      rw [law_rowM n hn] at h
      have : ε * (rowSum n t a : Rat) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hε
      · exact_mod_cast h0
    · have h := hc b hb
      rw [law_colM n hn] at h
      have : ε * (colSum n t b : Rat) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hε
      · exact_mod_cast h0
  · rintro ⟨hr, hc⟩
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rw [law_rowM n hn, hr a ha]; grind
    · rw [law_colM n hn, hc b hb]; grind

/-! ## The χ² information of the family is `2 n² ε² Q` -/

/-- **`Q` is the χ² information on hidden tables.** -/
theorem chiInfo_law_hidden (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int)
    (ht : Hidden n t) :
    chiInfo n (law n ε t) = 2 * ((n : Rat) * n) * (ε * ε) * (Q n t : Rat) := by
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  have hQ : ((2 * Q n t : Int) : Rat) = (sumSq n t : Rat) := by rw [(Q_hidden_all n t ht).1]
  have hsum : (sumSq n t : Rat) = RS n (fun a => RS n (fun b => (t a b : Rat) * (t a b : Rat))) := by
    unfold sumSq; rw [cast_S]; apply RS_ext; intro a _; rw [cast_S]; apply RS_ext; intro b _
    push_cast; rfl
  unfold chiInfo chiSq
  have inner : ∀ a, a < n → RS n (fun b => (law n ε t a b - rowM n (law n ε t) a *
      colM n (law n ε t) b) * (law n ε t a b - rowM n (law n ε t) a * colM n (law n ε t) b) /
      (rowM n (law n ε t) a * colM n (law n ε t) b)) =
      ((n : Rat) * n * (ε * ε)) * RS n (fun b => (t a b : Rat) * (t a b : Rat)) := by
    intro a ha
    rw [← RS_mul]; apply RS_ext; intro b hb
    rw [law_rowM n hn, law_colM n hn, ht.1 a ha, ht.2 b hb]
    unfold law
    simp only [Rat.intCast_zero, Rat.mul_zero, Rat.add_zero]
    grind
  rw [RS_ext inner, RS_mul, ← hsum, ← hQ]
  push_cast
  grind

theorem chiInfo_law_hidden_nonneg (n : Nat) (hn : 0 < n) (ε : Rat) (t : Nat → Nat → Int)
    (ht : Hidden n t) : 0 ≤ chiInfo n (law n ε t) := by
  rw [chiInfo_law_hidden n hn ε t ht]
  have hq : (0 : Rat) ≤ (Q n t : Rat) := by exact_mod_cast (Q_hidden_all n t ht).2
  have h1 : (0 : Rat) ≤ (n : Rat) * n := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (by exact_mod_cast Nat.zero_le n)
  have h2 : (0 : Rat) ≤ ε * ε := sq_nonneg' ε
  have h3 : (0 : Rat) ≤ 2 * ((n : Rat) * n) := Rat.mul_nonneg (by decide) h1
  exact Rat.mul_nonneg (Rat.mul_nonneg h3 h2) hq

/-- For `ε ≠ 0` and hidden `t`, the χ² information of the law vanishes exactly when `Q n t = 0`. -/
theorem chiInfo_law_hidden_eq_zero_iff (n : Nat) (hn : 0 < n) {ε : Rat} (hε : ε ≠ 0)
    (t : Nat → Nat → Int) (ht : Hidden n t) : chiInfo n (law n ε t) = 0 ↔ Q n t = 0 := by
  rw [chiInfo_law_hidden n hn ε t ht]
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  have hc : 2 * ((n : Rat) * n) * (ε * ε) ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · rcases Rat.mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (by decide)
      · rcases Rat.mul_eq_zero.mp h2 with h3 | h3 <;> exact hn0 h3
    · rcases Rat.mul_eq_zero.mp h1 with h3 | h3 <;> exact hε h3
  constructor
  · intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hc
    · exact_mod_cast h1
  · intro h; rw [h]; simp

/-! ## Weighted margins change the metric on the hidden part -/

/-- Row weights `(1/2, 1/4, 1/4)` and uniform column weights `1/3`, as a product reference. -/
def weighted (a _b : Nat) : Rat := (if a = 0 then 1/2 else 1/4) * (1/3)

/-- The χ² sum of a hidden square against the weighted product: `Σ t² / (r a · c b)`. -/
def weightedChi (t : Nat → Nat → Int) : Rat :=
  chiSq 3 (fun a b => weighted a b + (t a b : Rat)) weighted

theorem weighted_margins_break :
    Q 3 (ObeliskV6.Tables.sq 2 0 0) = 2 ∧ Q 3 (ObeliskV6.Tables.sq 2 1 1) = 2 ∧
    weightedChi (ObeliskV6.Tables.sq 2 0 0) = 36 ∧ weightedChi (ObeliskV6.Tables.sq 2 1 1) = 48 := by
  decide +kernel

end ObeliskV6.Bridges.Information.ChiSquare
