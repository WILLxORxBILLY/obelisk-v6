/-!
# Lemma 1 — the totals part and the hidden part

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma1.lean`.

A table `t : Nat → Nat → Int` on `n = m + 1` rows and columns. Its **totals** are its row sums
and column sums. A table is **hidden** when every row sum and every column sum is zero: the totals
cannot see it. The **square** `sq m i j` (for `i, j < m`) has `+1` at `(i,j)` and `(m,m)` and `−1`
at `(i,m)` and `(m,j)`: one pairing minus the crossed pairing on four cells.

Proved for every `n`:
* (b) the `(n−1)²` squares are hidden (`sq_hidden`), independent (`comb_eval_inner`), and span the
  hidden tables (`hidden_spanned`). So the hidden part has a basis of `(n−1)²` squares.
* (a) every table with total zero splits, after scaling by `n`, into a totals part
  `r a + c b` plus a hidden part (`split`), and the split is unique: a totals-form table that is
  hidden is zero (`totals_meet_hidden`).

Checked by the kernel at small `n` only (not proved for general `n`):
* (c) with `Q t` = sum of all 2×2 permanents, `2·Q t = (Σt)² − Σ rows² − Σ cols² + Σ t²`
  (`Q_formula_2/3/4`). From it, on the hidden part `Q = ½ Σ t²` (`Q_hidden`, any `n` where the
  formula holds). The cross term with the totals part is zero (`cross_zero_2/3`), and on the totals
  part with total zero
  `2·Q = −(n−1)·(n·Σr² + n·Σs² − 2(Σr)²)` (`Q_totals_2/3`), which is `≤ 0` by Cauchy–Schwarz
  (hand, standard; not formalised).
* (d) one square of size `s` raises the permanent of the all-ones table by `2·(n−2)!·s²`
  (`perm_square_2/3/4`).

Source: Will's "matrix and submatrix" and "we measure by 2s" (side chat, 5 Dec 2026); the split
by the sum of 2×2 permanents is the referee's amendment. Tags: all of it is CORE (counting only).
-/
namespace Obelisk.Lemma1

/-! ## Sums -/

/-- `S k f = f 0 + … + f (k−1)`. -/
def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => S k f + f k

theorem S_ext {k : Nat} {f g : Nat → Int} (h : ∀ i, i < k → f i = g i) : S k f = S k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [S]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem S_add (k : Nat) (f g : Nat → Int) : S k (fun i => f i + g i) = S k f + S k g := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; omega

theorem S_neg (k : Nat) (f : Nat → Int) : S k (fun i => - f i) = - S k f := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; omega

theorem S_sub (k : Nat) (f g : Nat → Int) : S k (fun i => f i - g i) = S k f - S k g := by
  have := S_add k f (fun i => - g i); rw [S_neg] at this
  rw [← Int.sub_eq_add_neg] at this
  simpa [Int.sub_eq_add_neg] using this

theorem S_mul (k : Nat) (c : Int) (f : Nat → Int) : S k (fun i => c * f i) = c * S k f := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih, Int.mul_add]

theorem S_mul_right (k : Nat) (c : Int) (f : Nat → Int) :
    S k (fun i => f i * c) = S k f * c := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih, Int.add_mul]

theorem S_ind (k j : Nat) : S k (fun b => if b = j then (1 : Int) else 0) = if j < k then 1 else 0 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    simp only [S, ih]
    by_cases h1 : j < k
    · simp [h1, show k ≠ j by omega, show j < k + 1 by omega]
    · by_cases h2 : j = k
      · subst h2; simp
      · simp [h1, show k ≠ j from fun e => h2 e.symm, show ¬ j < k + 1 by omega]

theorem S_const (k : Nat) (c : Int) : S k (fun _ => c) = k * c := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; push_cast; rw [Int.add_mul, Int.one_mul]

theorem S_zero (k : Nat) : S k (fun _ => 0) = 0 := by
  have := S_const k 0; simpa using this

/-- Picking out one index. -/
theorem S_pick (k a : Nat) (f : Nat → Int) :
    S k (fun i => (if a = i then 1 else 0) * f i) = if a < k then f a else 0 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    simp only [S, ih]
    by_cases h1 : a < k
    · have : a ≠ k := by omega
      simp [h1, this, show a < k + 1 by omega]
    · by_cases h2 : a = k
      · subst h2; simp
      · simp [h1, h2, show ¬ a < k + 1 by omega]

theorem S_pick' (k a : Nat) (f : Nat → Int) :
    S k (fun i => f i * (if a = i then 1 else 0)) = if a < k then f a else 0 := by
  rw [← S_pick]; exact S_ext (fun i _ => Int.mul_comm _ _)

/-- Swapping the order of a double sum. -/
theorem S_swap (k l : Nat) (f : Nat → Nat → Int) :
    S k (fun b => S l (fun i => f i b)) = S l (fun i => S k (fun b => f i b)) := by
  induction k with
  | zero => simp only [S]; exact (S_zero l).symm
  | succ k ih =>
    simp only [S]; rw [ih, ← S_add]

/-! ## Tables, totals, squares -/

def rowSum (n : Nat) (t : Nat → Nat → Int) (a : Nat) : Int := S n (fun b => t a b)
def colSum (n : Nat) (t : Nat → Nat → Int) (b : Nat) : Int := S n (fun a => t a b)

/-- Hidden: the totals cannot see it. -/
def Hidden (n : Nat) (t : Nat → Nat → Int) : Prop :=
  (∀ a, a < n → rowSum n t a = 0) ∧ (∀ b, b < n → colSum n t b = 0)

def ind (p : Prop) [Decidable p] : Int := if p then 1 else 0

/-- The square on rows `i, m` and columns `j, m`. -/
def sq (m i j a b : Nat) : Int :=
  ind (a = i) * ind (b = j) - ind (a = i) * ind (b = m)
    - ind (a = m) * ind (b = j) + ind (a = m) * ind (b = m)

/-- A combination of squares with coefficients `c i j`, `i, j < m`. -/
def comb (m : Nat) (c : Nat → Nat → Int) (a b : Nat) : Int :=
  S m (fun i => S m (fun j => c i j * sq m i j a b))

/-- Evaluating a combination of squares, everywhere. -/
theorem comb_eval (m : Nat) (c : Nat → Nat → Int) (a b : Nat) :
    comb m c a b =
      ind (a < m) * ind (b < m) * c a b
      - ind (a < m) * ind (b = m) * S m (fun j => c a j)
      - ind (a = m) * ind (b < m) * S m (fun i => c i b)
      + ind (a = m) * ind (b = m) * S m (fun i => S m (fun j => c i j)) := by
  unfold comb
  -- inner sum over j, for fixed i
  have inner : ∀ i, S m (fun j => c i j * sq m i j a b) =
      (ind (a = i) - ind (a = m)) * (if b < m then c i b else 0)
      + (ind (a = m) - ind (a = i)) * ind (b = m) * S m (fun j => c i j) := by
    intro i
    have e : ∀ j, c i j * sq m i j a b =
        (ind (a = i) - ind (a = m)) * (c i j * (if b = j then 1 else 0))
        + (ind (a = m) - ind (a = i)) * ind (b = m) * c i j := by
      intro j; simp only [sq, ind]; split <;> split <;> split <;> grind
    rw [S_ext (fun j _ => e j), S_add, S_mul, S_mul, S_pick']
  rw [S_ext (fun i _ => inner i), S_add]
  have e2 : ∀ i, (ind (a = i) - ind (a = m)) * (if b < m then c i b else 0) =
      (if b < m then c i b else 0) * (if a = i then 1 else 0)
      - ind (a = m) * (if b < m then c i b else 0) := by
    intro i; simp only [ind]; split <;> grind
  have e3 : ∀ i, (ind (a = m) - ind (a = i)) * ind (b = m) * S m (fun j => c i j) =
      ind (a = m) * ind (b = m) * S m (fun j => c i j)
      - ind (b = m) * (S m (fun j => c i j) * (if a = i then 1 else 0)) := by
    intro i; simp only [ind]; split <;> grind
  rw [S_ext (fun i _ => e2 i), S_ext (fun i _ => e3 i), S_sub, S_sub, S_mul, S_mul, S_mul,
    S_pick', S_pick']
  have e4 : S m (fun i => if b < m then c i b else 0) =
      ind (b < m) * S m (fun i => c i b) := by
    rw [← S_mul]; exact S_ext (fun i _ => by simp only [ind]; split <;> simp)
  rw [e4]
  simp only [ind]
  by_cases ha : a < m <;> by_cases hb : b < m <;> by_cases ham : a = m <;> by_cases hbm : b = m <;>
    simp [ha, hb, ham, hbm] <;> omega

/-- **(b) independence.** On the inner block a combination of squares reads its own coefficient,
so the squares are linearly independent. -/
theorem comb_eval_inner (m : Nat) (c : Nat → Nat → Int) (a b : Nat) (ha : a < m) (hb : b < m) :
    comb m c a b = c a b := by
  rw [comb_eval]; simp [ind, ha, hb, show a ≠ m by omega, show b ≠ m by omega]

/-- **(b) squares are hidden.** -/
theorem sq_hidden (m i j : Nat) (hi : i < m) (hj : j < m) : Hidden (m + 1) (sq m i j) := by
  constructor
  · intro a _
    simp only [rowSum, sq, ind]
    rw [S_add, S_sub, S_sub, S_mul, S_mul, S_mul, S_mul, S_ind, S_ind]
    simp [show j < m + 1 by omega]
    split <;> simp
  · intro b _
    simp only [colSum, sq, ind]
    rw [S_add, S_sub, S_sub, S_mul_right, S_mul_right, S_mul_right, S_mul_right, S_ind, S_ind]
    simp [show i < m + 1 by omega]
    (repeat' split) <;> omega

/-- **(b) spanning.** A hidden table equals the combination of squares with its own inner block
as coefficients. -/
theorem hidden_spanned (m : Nat) (t : Nat → Nat → Int) (ht : Hidden (m + 1) t)
    (a b : Nat) (ha : a ≤ m) (hb : b ≤ m) : comb m t a b = t a b := by
  have row : ∀ a, a < m + 1 → S m (fun j => t a j) = - t a m := by
    intro a h; have := ht.1 a h; simp only [rowSum, S] at this; omega
  have col : ∀ b, b < m + 1 → S m (fun i => t i b) = - t m b := by
    intro b h; have := ht.2 b h; simp only [colSum, S] at this; omega
  rw [comb_eval]
  by_cases ha' : a < m <;> by_cases hb' : b < m
  · simp [ind, ha', hb', show a ≠ m by omega, show b ≠ m by omega]
  · have hbm : b = m := by omega
    rw [hbm]; simp [ind, ha', show a ≠ m by omega, row a (by omega)]
  · have ham : a = m := by omega
    rw [ham]; simp [ind, hb', show b ≠ m by omega, col b (by omega)]
  · have ham : a = m := by omega
    have hbm : b = m := by omega
    have h1 : S m (fun i => S m (fun j => t i j)) = t m m := by
      rw [S_ext (g := fun i => - t i m) (fun i hi => row i (by omega)), S_neg, col m (by omega)]
      omega
    rw [ham, hbm]; simp [ind, h1]

/-! ## (a) the split -/

/-- Totals form: a row profile plus a column profile. -/
def totals (r s : Nat → Int) (a b : Nat) : Int := r a + s b

/-- **(a) split.** If the total is zero, `n·t = totals(rowSum, colSum) + H` with `H` hidden. -/
theorem split (n : Nat) (t : Nat → Nat → Int) (h0 : S n (fun a => rowSum n t a) = 0) :
    Hidden n (fun a b => n * t a b - totals (rowSum n t) (colSum n t) a b) := by
  have tot : S n (fun b => colSum n t b) = 0 := by
    simp only [colSum]; rw [S_swap]; simpa [rowSum] using h0
  constructor
  · intro a _
    simp only [rowSum, totals]
    rw [S_sub, S_add, S_mul, S_const]
    have tot' : S n (colSum n t) = 0 := tot
    rw [tot']
    simp
  · intro b _
    simp only [colSum, totals]
    rw [S_sub, S_add, S_mul, S_const]
    have h0' : S n (rowSum n t) = 0 := h0
    rw [h0']
    simp

/-- **(a) uniqueness.** A totals-form table that is hidden is zero (`n > 0`). -/
theorem totals_meet_hidden (n : Nat) (hn : 0 < n) (r s : Nat → Int)
    (h : Hidden n (totals r s)) (a b : Nat) (ha : a < n) (hb : b < n) : totals r s a b = 0 := by
  have hr : ∀ a, a < n → n * r a + S n s = 0 := by
    intro a ha; have := h.1 a ha; simp only [rowSum, totals] at this
    rw [S_add, S_const] at this; exact this
  have hs : ∀ b, b < n → S n r + n * s b = 0 := by
    intro b hb; have := h.2 b hb; simp only [colSum, totals] at this
    rw [S_add, S_const] at this; exact this
  have sumr : n * S n r + n * S n s = 0 := by
    have := S_ext (k := n) (f := fun a => n * r a + S n s) (g := fun _ => 0) (fun a ha => hr a ha)
    rw [S_add, S_mul, S_const, S_zero] at this; exact this
  have e1 := hr a ha; have e2 := hs b hb
  have hn' : (n : Int) ≠ 0 := by omega
  simp only [totals]
  have : (n : Int) * (r a + s b) = 0 := by
    have : (n : Int) * (S n r + S n s) = 0 := by rw [Int.mul_add]; exact sumr
    have hz : S n r + S n s = 0 := by
      rcases Int.mul_eq_zero.mp this with h | h
      · exact absurd h hn'
      · exact h
    rw [Int.mul_add]; omega
  rcases Int.mul_eq_zero.mp this with h | h
  · exact absurd h hn'
  · exact h

/-! ## (c) the sum of 2×2 permanents — kernel-checked at n = 2, 3, 4 -/

/-- Sum over all row pairs `i < k` and column pairs `j < l` of the 2×2 permanent. -/
def Q (n : Nat) (t : Nat → Nat → Int) : Int :=
  S n (fun i => S n (fun k => if i < k then
    S n (fun j => S n (fun l => if j < l then t i j * t k l + t i l * t k j else 0)) else 0))

def sumSq (n : Nat) (t : Nat → Nat → Int) : Int := S n (fun a => S n (fun b => t a b * t a b))
def total (n : Nat) (t : Nat → Nat → Int) : Int := S n (fun a => rowSum n t a)

/-- `2Q = (Σt)² − Σ rows² − Σ cols² + Σ t²`. -/
def QFormula (n : Nat) (t : Nat → Nat → Int) : Prop :=
  2 * Q n t = total n t * total n t - S n (fun a => rowSum n t a * rowSum n t a)
    - S n (fun b => colSum n t b * colSum n t b) + sumSq n t

theorem Q_formula_2 (t : Nat → Nat → Int) : QFormula 2 t := by
  simp only [QFormula, Q, sumSq, total, rowSum, colSum, S]; grind
theorem Q_formula_3 (t : Nat → Nat → Int) : QFormula 3 t := by
  simp only [QFormula, Q, sumSq, total, rowSum, colSum, S]; grind
theorem Q_formula_4 (t : Nat → Nat → Int) : QFormula 4 t := by
  simp only [QFormula, Q, sumSq, total, rowSum, colSum, S]; grind

/-- On the hidden part `2Q = Σ t²` (from the formula, for every `n` at which the formula holds). -/
theorem Q_hidden (n : Nat) (t : Nat → Nat → Int) (hf : QFormula n t) (ht : Hidden n t) :
    2 * Q n t = sumSq n t := by
  have r0 : S n (fun a => rowSum n t a * rowSum n t a) = 0 := by
    rw [S_ext (g := fun _ => 0) (fun a ha => by rw [ht.1 a ha]; rfl), S_zero]
  have c0 : S n (fun b => colSum n t b * colSum n t b) = 0 := by
    rw [S_ext (g := fun _ => 0) (fun b hb => by rw [ht.2 b hb]; rfl), S_zero]
  have t0 : total n t = 0 := by
    simp only [total]; rw [S_ext (g := fun _ => 0) (fun a ha => ht.1 a ha), S_zero]
  rw [hf, r0, c0, t0]; simp

/-- The polar (bilinear) form of `Q`. -/
def B (n : Nat) (t u : Nat → Nat → Int) : Int :=
  Q n (fun a b => t a b + u a b) - Q n t - Q n u

/-- **(c) cross term zero**: squares (hidden) against the totals form, at n = 2, 3, 4.
The hidden table is the general combination of squares. -/
theorem cross_zero_2 (c : Nat → Nat → Int) (r s : Nat → Int) :
    B 2 (comb 1 c) (totals r s) = 0 := by
  simp only [B, Q, comb, sq, ind, totals, S]; grind
theorem cross_zero_3 (c : Nat → Nat → Int) (r s : Nat → Int) :
    B 3 (comb 2 c) (totals r s) = 0 := by
  simp only [B, Q, comb, sq, ind, totals, S]; grind

/-- **(c) totals part**, total zero imposed by `s (n−1) = −Σr − Σ_{b<n−1} s b`:
`2Q = −(n−1)·(n·Σr² + n·Σs² − 2(Σr)²)`. -/
theorem Q_totals_2 (r0 r1 s0 : Int) :
    let r := fun a => if a = 0 then r0 else r1
    let s := fun b => if b = 0 then s0 else -(r0 + r1) - s0
    2 * Q 2 (totals r s) =
      -(1 : Int) * (2 * (r0*r0 + r1*r1) + 2 * (s0*s0 + (-(r0+r1)-s0)*(-(r0+r1)-s0))
        - 2 * (r0 + r1) * (r0 + r1)) := by
  simp only [Q, totals, S]; grind
theorem Q_totals_3 (r0 r1 r2 s0 s1 : Int) :
    let r := fun a => if a = 0 then r0 else if a = 1 then r1 else r2
    let s2 := -(r0 + r1 + r2) - s0 - s1
    let s := fun b => if b = 0 then s0 else if b = 1 then s1 else s2
    2 * Q 3 (totals r s) =
      -(2 : Int) * (3 * (r0*r0 + r1*r1 + r2*r2) + 3 * (s0*s0 + s1*s1 + s2*s2)
        - 2 * (r0 + r1 + r2) * (r0 + r1 + r2)) := by
  simp only [Q, totals, S]; grind

/-! ## (d) the permanent of the all-ones table plus one square -/

/-- Permanent by expansion along rows: `k` rows left, starting at `row`, columns `cols`. -/
def permAux (t : Nat → Nat → Int) : Nat → Nat → List Nat → Int
  | 0, _, _ => 1
  | k + 1, row, cols => cols.foldr (fun c acc => t row c * permAux t k (row + 1) (cols.erase c) + acc) 0

def perm (n : Nat) (t : Nat → Nat → Int) : Int := permAux t n 0 (List.range n)

/-- All-ones plus a square of size `s` on rows 0,1 and columns 0,1. -/
def onesPlusSquare (s : Int) (a b : Nat) : Int :=
  1 + (if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) then s else 0)
    - (if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then s else 0)

theorem perm_square_2 (s : Int) : perm 2 (onesPlusSquare s) = 2 + 2 * 1 * s * s := by
  simp [perm, permAux, onesPlusSquare, List.range, List.range.loop]; grind
theorem perm_square_3 (s : Int) : perm 3 (onesPlusSquare s) = 6 + 2 * 1 * s * s := by
  simp [perm, permAux, onesPlusSquare, List.range, List.range.loop]; grind
theorem perm_square_4 (s : Int) : perm 4 (onesPlusSquare s) = 24 + 2 * 2 * s * s := by
  simp [perm, permAux, onesPlusSquare, List.range, List.range.loop]; grind

/-! ## v5's write pair is one square -/

/-- Pairing I (cells (0,0), (1,1)) minus Pairing II (cells (0,1), (1,0)) on two rows and two
columns is the square `sq 1 0 0` — the 13/24 vs 14/23 writes of v5's write/reset test, with rows
= depths 1, 2 and columns = depths 3, 4. -/
theorem write_pair_is_square : ∀ a b : Fin 2,
    ((if (a.val = 0 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 1) then 1 else 0)
      - (if (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) then 1 else 0) : Int)
      = sq 1 0 0 a.val b.val := by
  decide

end Obelisk.Lemma1

#print axioms Obelisk.Lemma1.comb_eval_inner
#print axioms Obelisk.Lemma1.sq_hidden
#print axioms Obelisk.Lemma1.hidden_spanned
#print axioms Obelisk.Lemma1.split
#print axioms Obelisk.Lemma1.totals_meet_hidden
#print axioms Obelisk.Lemma1.Q_formula_4
#print axioms Obelisk.Lemma1.Q_hidden
#print axioms Obelisk.Lemma1.cross_zero_3
#print axioms Obelisk.Lemma1.Q_totals_3
#print axioms Obelisk.Lemma1.perm_square_4
#print axioms Obelisk.Lemma1.write_pair_is_square
