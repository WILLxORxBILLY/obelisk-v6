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

Proved for every `n` (c): with `Q t` = sum of all 2×2 permanents,
* `2·Q t = (Σt)² − Σ rows² − Σ cols² + Σ t²` (`Q_formula`);
* on the hidden part `2Q = Σ t² ≥ 0` (`Q_hidden_all`);
* the cross term between a hidden table and any totals-form table is zero (`cross_zero`);
* on the totals part with total zero `2Q = −(n−1)·(n·Σr² + n·Σs² − 2(Σr)²)` (`Q_totals`), and this
  is `≤ 0` (`Q_totals_nonpos`, via counting Cauchy–Schwarz `cauchy`).
So `Q ≥ 0` on `Hidden` tables and `Q ≤ 0` on total-zero `totals` tables (*reading*: "pairing"
directions vs "endpoint" directions). Off that slice it is not so: the constant table is totals-form and has `Q > 0`
(`Q = 18` at `n = 3`, `ones_positive`). On the whole space `Q` is positive on the `(n−1)²` hidden
directions and the one constant direction, and non-positive on the `2(n−1)` total-zero totals
directions: argued, not proved (it also needs the constant table to be `B`-orthogonal to the
total-zero totals tables, checked numerically in review only).
`Q` is a chosen probe (the referee's amendment), not derived: the plain sum of squares would
make both parts positive. At `n = 1`, `Q = 0` for every table.

`perm` is the row-expansion formula of the permanent. Proved for every `n ≥ 2` (d): the square of size `s` on rows 0, 1 and columns 0, 1 raises the
permanent of the all-ones table by `2·(n−2)!·s²` (`perm_square`; sanity checks at `n = 2, 3, 4`:
`perm_square_2/3/4`). Other positions follow from permutation invariance of the permanent, which
is not proved here; other base tables are not covered.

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

/-! ## (c) the sum of 2×2 permanents (proved for every n below) -/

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

/-! ### The formula for every `n` -/

theorem S_dprod (n m : Nat) (a b : Nat → Int) :
    S n (fun i => S m (fun k => a i * b k)) = S n a * S m b := by
  rw [S_ext (g := fun i => a i * S m b) (fun i _ => S_mul m (a i) b)]
  exact S_mul_right n (S m b) a

theorem S_diag (n : Nat) (g : Nat → Nat → Int) :
    S n (fun i => S n (fun k => if i = k then g i k else 0)) = S n (fun i => g i i) := by
  apply S_ext; intro i hi
  have h2 : S n (fun k => if i = k then g i k else 0) =
      S n (fun k => g i k * (if i = k then 1 else 0)) :=
    S_ext (fun k _ => by by_cases h : i = k <;> simp [h])
  rw [h2, S_pick', if_pos hi]

/-- Split a full double sum into below, on and above the diagonal. -/
theorem S_tri (n : Nat) (g : Nat → Nat → Int) :
    S n (fun i => S n (fun k => g i k)) =
      S n (fun i => S n (fun k => if i < k then g i k else 0))
      + S n (fun i => g i i)
      + S n (fun i => S n (fun k => if i < k then g k i else 0)) := by
  have e : S n (fun i => S n (fun k => g i k)) =
      S n (fun i => S n (fun k => if i < k then g i k else 0)
        + S n (fun k => if i = k then g i k else 0)
        + S n (fun k => if k < i then g i k else 0)) := by
    apply S_ext; intro i _
    have h3 : S n (fun k => g i k) = S n (fun k => (if i < k then g i k else 0)
        + (if i = k then g i k else 0) + (if k < i then g i k else 0)) :=
      S_ext (fun k _ => by
        by_cases h1 : i < k <;> by_cases h2 : i = k <;> by_cases h4 : k < i <;>
          simp [h1, h2, h4] <;> omega)
    rw [h3, S_add, S_add]
  have sw : S n (fun i => S n (fun k => if k < i then g i k else 0)) =
      S n (fun i => S n (fun k => if i < k then g k i else 0)) :=
    S_swap n n (fun x y => if x < y then g y x else 0)
  rw [e, S_add, S_add, S_diag, sw]

/-- `Σ_{i<k} (g i k + g k i) = Σ_{i,k} g i k − Σ_i g i i`. -/
theorem S_pairs (n : Nat) (g : Nat → Nat → Int) :
    S n (fun i => S n (fun k => if i < k then g i k + g k i else 0)) =
      S n (fun i => S n (fun k => g i k)) - S n (fun i => g i i) := by
  have e : S n (fun i => S n (fun k => if i < k then g i k + g k i else 0)) =
      S n (fun i => S n (fun k => if i < k then g i k else 0)
        + S n (fun k => if i < k then g k i else 0)) := by
    apply S_ext; intro i _
    have h3 : S n (fun k => if i < k then g i k + g k i else 0) =
        S n (fun k => (if i < k then g i k else 0) + (if i < k then g k i else 0)) :=
      S_ext (fun k _ => by by_cases h : i < k <;> simp [h])
    rw [h3, S_add]
  rw [e, S_add]
  have h := S_tri n g
  omega

/-- **(c) The formula, for every `n`:** `2Q = (Σt)² − Σ rows² − Σ cols² + Σ t²`. -/
theorem Q_formula (n : Nat) (t : Nat → Nat → Int) : QFormula n t := by
  -- for a fixed pair of rows, the sum over column pairs
  have inner : ∀ i k,
      S n (fun j => S n (fun l => if j < l then t i j * t k l + t i l * t k j else 0))
        = rowSum n t i * rowSum n t k - S n (fun j => t i j * t k j) := by
    intro i k
    have h := S_pairs n (fun j l => t i j * t k l)
    have hd : S n (fun j => S n (fun l => t i j * t k l)) = rowSum n t i * rowSum n t k :=
      S_dprod n n (fun j => t i j) (fun l => t k l)
    have h' : S n (fun j => S n (fun l => if j < l then t i j * t k l + t i l * t k j else 0))
        = S n (fun j => S n (fun l => t i j * t k l)) - S n (fun j => t i j * t k j) := h
    rw [h', hd]
  have hQ : Q n t = S n (fun i => S n (fun k => if i < k then
      rowSum n t i * rowSum n t k - S n (fun j => t i j * t k j) else 0)) := by
    unfold Q; apply S_ext; intro i _; apply S_ext; intro k _
    by_cases h : i < k
    · rw [if_pos h, if_pos h, inner]
    · rw [if_neg h, if_neg h]
  have sym : ∀ i k, rowSum n t k * rowSum n t i - S n (fun j => t k j * t i j)
      = rowSum n t i * rowSum n t k - S n (fun j => t i j * t k j) := by
    intro i k
    rw [Int.mul_comm (rowSum n t k),
      S_ext (f := fun j => t k j * t i j) (g := fun j => t i j * t k j)
        (fun j _ => Int.mul_comm _ _)]
  have two : 2 * Q n t = S n (fun i => S n (fun k => if i < k then
      (rowSum n t i * rowSum n t k - S n (fun j => t i j * t k j))
      + (rowSum n t k * rowSum n t i - S n (fun j => t k j * t i j)) else 0)) := by
    rw [hQ, ← S_mul]; apply S_ext; intro i _; rw [← S_mul]; apply S_ext; intro k _
    by_cases h : i < k
    · rw [if_pos h, if_pos h, sym]; omega
    · rw [if_neg h, if_neg h]; simp
  have pp : S n (fun i => S n (fun k => if i < k then
      (rowSum n t i * rowSum n t k - S n (fun j => t i j * t k j))
      + (rowSum n t k * rowSum n t i - S n (fun j => t k j * t i j)) else 0))
      = S n (fun i => S n (fun k => rowSum n t i * rowSum n t k - S n (fun j => t i j * t k j)))
        - S n (fun i => rowSum n t i * rowSum n t i - S n (fun j => t i j * t i j)) :=
    S_pairs n (fun i k => rowSum n t i * rowSum n t k - S n (fun j => t i j * t k j))
  -- the full double sum: (Σt)² − Σ cols²
  have tri : S n (fun i => S n (fun k => S n (fun j => t i j * t k j))) =
      S n (fun b => colSum n t b * colSum n t b) := by
    have s1 : ∀ i, S n (fun k => S n (fun j => t i j * t k j)) =
        S n (fun j => S n (fun k => t i j * t k j)) :=
      fun i => S_swap n n (fun j k => t i j * t k j)
    rw [S_ext (fun i _ => s1 i)]
    have s2 : S n (fun i => S n (fun j => S n (fun k => t i j * t k j))) =
        S n (fun j => S n (fun i => S n (fun k => t i j * t k j))) :=
      S_swap n n (fun j i => S n (fun k => t i j * t k j))
    rw [s2]
    apply S_ext; intro j _
    exact S_dprod n n (fun i => t i j) (fun k => t k j)
  have full : S n (fun i => S n (fun k => rowSum n t i * rowSum n t k - S n (fun j => t i j * t k j)))
      = total n t * total n t - S n (fun b => colSum n t b * colSum n t b) := by
    rw [S_ext (g := fun i => S n (fun k => rowSum n t i * rowSum n t k)
        - S n (fun k => S n (fun j => t i j * t k j)))
      (fun i _ => S_sub n (fun k => rowSum n t i * rowSum n t k)
        (fun k => S n (fun j => t i j * t k j))),
      S_sub, S_dprod, tri]
    rfl
  have diag : S n (fun i => rowSum n t i * rowSum n t i - S n (fun j => t i j * t i j))
      = S n (fun a => rowSum n t a * rowSum n t a) - sumSq n t :=
    S_sub n (fun i => rowSum n t i * rowSum n t i) (fun i => S n (fun j => t i j * t i j))
  unfold QFormula
  rw [two, pp, full, diag]
  omega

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

/-! ### The sign split, for every `n` -/

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

theorem S_nonneg {k : Nat} {f : Nat → Int} (h : ∀ i, i < k → 0 ≤ f i) : 0 ≤ S k f := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S]; have := ih (fun i hi => h i (by omega)); have := h k (by omega); omega

theorem S_sq_add (k : Nat) (x y : Nat → Int) :
    S k (fun i => (x i + y i) * (x i + y i)) =
      S k (fun i => x i * x i) + 2 * S k (fun i => x i * y i) + S k (fun i => y i * y i) := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; grind

theorem S_add3 (k : Nat) (f g h : Nat → Int) :
    S k (fun i => f i + 2 * g i + h i) = S k f + 2 * S k g + S k h := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; grind

/-- The polar form of `Q`, from the formula. -/
theorem B_formula (n : Nat) (t u : Nat → Nat → Int) :
    2 * B n t u = 2 * (total n t * total n u)
      - 2 * S n (fun a => rowSum n t a * rowSum n u a)
      - 2 * S n (fun b => colSum n t b * colSum n u b)
      + 2 * S n (fun a => S n (fun b => t a b * u a b)) := by
  have e1 := Q_formula n (fun a b => t a b + u a b)
  have e2 := Q_formula n t
  have e3 := Q_formula n u
  unfold QFormula at e1 e2 e3
  have hr : ∀ a, rowSum n (fun a b => t a b + u a b) a = rowSum n t a + rowSum n u a :=
    fun a => S_add n _ _
  have hc : ∀ b, colSum n (fun a b => t a b + u a b) b = colSum n t b + colSum n u b :=
    fun b => S_add n _ _
  have ht : total n (fun a b => t a b + u a b) = total n t + total n u := by
    unfold total; simp only [hr]; exact S_add n _ _
  have hs : sumSq n (fun a b => t a b + u a b) =
      sumSq n t + 2 * S n (fun a => S n (fun b => t a b * u a b)) + sumSq n u := by
    unfold sumSq
    rw [S_ext (fun a _ => S_sq_add n (t a) (u a)), S_add3]
  simp only [hr, hc, ht, hs] at e1
  rw [S_sq_add, S_sq_add] at e1
  unfold B
  grind

/-- **(c) cross term zero, every `n`:** a hidden table is orthogonal to every totals-form table. -/
theorem cross_zero (n : Nat) (h : Nat → Nat → Int) (hh : Hidden n h) (r s : Nat → Int) :
    B n h (totals r s) = 0 := by
  have e := B_formula n h (totals r s)
  have t0 : total n h = 0 := by
    unfold total; rw [S_ext (g := fun _ => 0) (fun a ha => hh.1 a ha), S_zero]
  have r0 : S n (fun a => rowSum n h a * rowSum n (totals r s) a) = 0 := by
    rw [S_ext (g := fun _ => 0) (fun a ha => by rw [hh.1 a ha]; simp), S_zero]
  have c0 : S n (fun b => colSum n h b * colSum n (totals r s) b) = 0 := by
    rw [S_ext (g := fun _ => 0) (fun b hb => by rw [hh.2 b hb]; simp), S_zero]
  have m0 : S n (fun a => S n (fun b => h a b * totals r s a b)) = 0 := by
    have split2 : S n (fun a => S n (fun b => h a b * totals r s a b)) =
        S n (fun a => r a * rowSum n h a) + S n (fun a => S n (fun b => h a b * s b)) := by
      rw [← S_add]; apply S_ext; intro a _
      simp only [totals, rowSum]; rw [← S_mul, ← S_add]
      exact S_ext (fun b _ => by grind)
    have p1 : S n (fun a => r a * rowSum n h a) = 0 := by
      rw [S_ext (g := fun _ => 0) (fun a ha => by rw [hh.1 a ha]; simp), S_zero]
    have p2 : S n (fun a => S n (fun b => h a b * s b)) = 0 := by
      rw [← S_swap]
      rw [S_ext (g := fun _ => 0) (fun b hb => by
        rw [S_mul_right]; have := hh.2 b hb; simp only [colSum] at this; rw [this]; simp), S_zero]
    rw [split2, p1, p2]; simp
  rw [t0, r0, c0, m0] at e
  omega

/-- On the hidden part, every `n`: `2Q = Σ t² ≥ 0`. -/
theorem Q_hidden_all (n : Nat) (t : Nat → Nat → Int) (ht : Hidden n t) :
    2 * Q n t = sumSq n t ∧ 0 ≤ Q n t := by
  have e := Q_hidden n t (Q_formula n t) ht
  have : 0 ≤ sumSq n t :=
    S_nonneg (fun a _ => S_nonneg (fun b _ => sq_nonneg' (t a b)))
  exact ⟨e, by omega⟩

theorem S_row_tot (n : Nat) (x : Int) (s : Nat → Int) :
    S n (fun b => x + s b) = n * x + S n s := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih]; push_cast; grind

theorem S_col_tot (n : Nat) (r : Nat → Int) (y : Int) :
    S n (fun a => r a + y) = S n r + n * y := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih]; push_cast; grind

theorem S_aff (k : Nat) (c d : Int) (f : Nat → Int) :
    S k (fun i => c * f i + d) = c * S k f + k * d := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; push_cast; grind

theorem S_quad (k : Nat) (c d : Int) (f : Nat → Int) :
    S k (fun i => (c * f i + d) * (c * f i + d)) =
      c * c * S k (fun i => f i * f i) + 2 * c * d * S k f + k * d * d := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; push_cast; grind

theorem S_quad' (k : Nat) (c d : Int) (f : Nat → Int) :
    S k (fun i => (d + c * f i) * (d + c * f i)) =
      c * c * S k (fun i => f i * f i) + 2 * c * d * S k f + k * d * d := by
  rw [← S_quad]; exact S_ext (fun i _ => by grind)

theorem S_inner_sq (k : Nat) (x : Int) (s : Nat → Int) :
    S k (fun b => (x + s b) * (x + s b)) =
      S k (fun b => s b * s b) + 2 * x * S k s + k * x * x := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; push_cast; grind

theorem S_outer (k : Nat) (A B : Int) (r : Nat → Int) :
    S k (fun a => A + 2 * r a * B + n' * r a * r a) = k * A + 2 * B * S k r + n' * S k (fun a => r a * r a) := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S, ih]; push_cast; grind

/-- **(c) totals part, every `n`:** with total zero,
`2Q = −(n−1)·(n·Σr² + n·Σs² − 2(Σr)²)`. -/
theorem Q_totals (n : Nat) (r s : Nat → Int) (h0 : S n r + S n s = 0) :
    2 * Q n (totals r s) = -((n : Int) - 1) *
      (n * S n (fun i => r i * r i) + n * S n (fun i => s i * s i) - 2 * (S n r * S n r)) := by
  have e := Q_formula n (totals r s)
  unfold QFormula at e
  have hr : ∀ a, rowSum n (totals r s) a = n * r a + S n s := fun a => by
    show S n (fun b => r a + s b) = _; rw [S_row_tot]
  have hc : ∀ b, colSum n (totals r s) b = S n r + n * s b := fun b => by
    show S n (fun a => r a + s b) = _; rw [S_col_tot]
  have htot : total n (totals r s) = n * S n r + n * S n s := by
    unfold total; simp only [hr]; rw [S_aff]
  have hsq : sumSq n (totals r s) =
      n * S n (fun a => r a * r a) + 2 * S n s * S n r + n * S n (fun b => s b * s b) := by
    unfold sumSq totals
    rw [S_ext (fun a _ => S_inner_sq n (r a) s)]
    have := S_outer (n' := (n : Int)) n (S n (fun b => s b * s b)) (S n s) r
    rw [this]; grind
  simp only [hr, hc] at e
  rw [htot, hsq, S_quad, S_quad'] at e
  have hs : S n s = - S n r := by omega
  rw [hs] at e
  grind

/-- Cauchy–Schwarz in counting form: `(Σf)² ≤ k·Σf²`. -/
theorem cauchy (k : Nat) (f : Nat → Int) : S k f * S k f ≤ k * S k (fun i => f i * f i) := by
  have inner : ∀ i, S k (fun j => (f i - f j) * (f i - f j)) =
      k * (f i * f i) - 2 * f i * S k f + S k (fun j => f j * f j) := by
    intro i
    induction k with
    | zero => simp [S]
    | succ k ih => simp only [S, ih]; push_cast; grind
  have outer : S k (fun i => S k (fun j => (f i - f j) * (f i - f j))) =
      2 * (k * S k (fun i => f i * f i)) - 2 * (S k f * S k f) := by
    rw [S_ext (fun i _ => inner i)]
    have : ∀ m : Nat, S m (fun i => (k : Int) * (f i * f i) - 2 * f i * S k f + S k (fun j => f j * f j)) =
        k * S m (fun i => f i * f i) - 2 * S k f * S m f + m * S k (fun j => f j * f j) := by
      intro m; induction m with
      | zero => simp [S]
      | succ m ih => simp only [S, ih]; push_cast; grind
    rw [this]; grind
  have nn : 0 ≤ S k (fun i => S k (fun j => (f i - f j) * (f i - f j))) :=
    S_nonneg (fun i _ => S_nonneg (fun j _ => sq_nonneg' _))
  omega

/-- **(c) the totals part is never positive, every `n ≥ 1`.** -/
theorem Q_totals_nonpos (n : Nat) (hn : 0 < n) (r s : Nat → Int) (h0 : S n r + S n s = 0) :
    Q n (totals r s) ≤ 0 := by
  have e := Q_totals n r s h0
  have c1 := cauchy n r
  have c2 := cauchy n s
  have hs : S n s = - S n r := by omega
  rw [hs] at c2
  have bracket : 0 ≤ (n : Int) * S n (fun i => r i * r i) + n * S n (fun i => s i * s i)
      - 2 * (S n r * S n r) := by
    have : (- S n r) * (- S n r) = S n r * S n r := by grind
    omega
  have hn1 : 0 ≤ (n : Int) - 1 := by omega
  have prod := Int.mul_nonneg hn1 bracket
  have : 2 * Q n (totals r s) ≤ 0 := by rw [e]; grind
  omega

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

/-! ### (d) for every `n` -/

/-- `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- Sum over a list of columns: the fold that `permAux` uses. -/
def lsum (l : List Nat) (g : Nat → Int) : Int := l.foldr (fun c acc => g c + acc) 0

theorem lsum_cons (x : Nat) (l : List Nat) (g : Nat → Int) : lsum (x :: l) g = g x + lsum l g := rfl

theorem lsum_congr {l : List Nat} {f g : Nat → Int} (h : ∀ c, c ∈ l → f c = g c) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lsum_cons, lsum_cons, h x (by simp), ih (fun c hc => h c (by simp [hc]))]

theorem lsum_const (l : List Nat) (v : Int) : lsum l (fun _ => v) = l.length * v := by
  induction l with
  | nil => simp [lsum]
  | cons x l ih => rw [lsum_cons, ih, List.length_cons]; push_cast; grind

theorem lsum_mul_right (l : List Nat) (g : Nat → Int) (k : Int) :
    lsum l (fun c => g c * k) = lsum l g * k := by
  induction l with
  | nil => simp [lsum]
  | cons x l ih => simp only [lsum_cons, ih]; grind

theorem lsum_erase {l : List Nat} {c : Nat} (g : Nat → Int) (hc : c ∈ l) :
    lsum l g = g c + lsum (l.erase c) g := by
  induction l with
  | nil => simp at hc
  | cons x l ih =>
    by_cases hx : x = c
    · subst hx
      rw [List.erase_cons_head, lsum_cons]
    · have hcl : c ∈ l := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm hx
        · exact h
      rw [List.erase_cons_tail (by simpa using hx), lsum_cons, lsum_cons, ih hcl]
      omega

theorem lsum_append1 (l : List Nat) (x : Nat) (g : Nat → Int) :
    lsum (l ++ [x]) g = lsum l g + g x := by
  induction l with
  | nil => simp [lsum]
  | cons y l ih => rw [List.cons_append, lsum_cons, lsum_cons, ih]; omega

theorem lsum_range (n : Nat) (g : Nat → Int) : lsum (List.range n) g = S n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, lsum_append1, ih]; rfl

theorem lsum_pairs (l : List Nat) (f g : Nat → Int) (k B : Int) :
    lsum l (fun c => f c * (k * (B - g c))) = k * (lsum l f * B - lsum l (fun c => f c * g c)) := by
  induction l with
  | nil => simp [lsum]
  | cons x l ih => simp only [lsum_cons, ih]; grind

/-- Rows from `row` on are all ones: `k` of them over `k` columns give `k!`. -/
theorem ones_perm (t : Nat → Nat → Int) : ∀ k row (cols : List Nat),
    (∀ r c, row ≤ r → t r c = 1) → cols.length = k → permAux t k row cols = (fact k : Int) := by
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro row cols ht hl
    have e : lsum cols (fun c => t row c * permAux t k (row + 1) (cols.erase c)) =
        lsum cols (fun _ => (fact k : Int)) :=
      lsum_congr (fun c hc => by
        show t row c * permAux t k (row + 1) (cols.erase c) = (fact k : Int)
        rw [ht row c (Nat.le_refl _), ih (row + 1) (cols.erase c) (fun r c' h => ht r c' (by omega))
          (by rw [List.length_erase_of_mem hc, hl]; omega)]
        exact Int.one_mul _)
    show lsum cols (fun c => t row c * permAux t k (row + 1) (cols.erase c)) = _
    rw [e, lsum_const, hl]
    show _ = (((k + 1) * fact k : Nat) : Int)
    push_cast
    grind

/-- **Two-row reduction.** If rows `2, 3, …` are all ones, the permanent is
`(n−2)! · (Σ_{c0 ≠ c1} t 0 c0 · t 1 c1) = (n−2)! · ((Σ t 0)(Σ t 1) − Σ t 0 c · t 1 c)`. -/
theorem perm_two_rows (m : Nat) (t : Nat → Nat → Int) (ht : ∀ r c, 2 ≤ r → t r c = 1) :
    perm (m + 2) t = (fact m : Int) *
      (lsum (List.range (m + 2)) (t 0) * lsum (List.range (m + 2)) (t 1)
        - lsum (List.range (m + 2)) (fun c => t 0 c * t 1 c)) := by
  have inner : ∀ c0, c0 ∈ List.range (m + 2) →
      permAux t (m + 1) 1 ((List.range (m + 2)).erase c0) =
        (fact m : Int) * (lsum (List.range (m + 2)) (t 1) - t 1 c0) := by
    intro c0 hc0
    have e : lsum ((List.range (m + 2)).erase c0)
          (fun c1 => t 1 c1 * permAux t m 2 (((List.range (m + 2)).erase c0).erase c1)) =
        lsum ((List.range (m + 2)).erase c0) (fun c1 => t 1 c1 * (fact m : Int)) :=
      lsum_congr (fun c1 hc1 => by
        show t 1 c1 * permAux t m 2 (((List.range (m + 2)).erase c0).erase c1) =
          t 1 c1 * (fact m : Int)
        rw [ones_perm t m 2 _ ht (by
          rw [List.length_erase_of_mem hc1, List.length_erase_of_mem hc0, List.length_range]
          omega)])
    show lsum ((List.range (m + 2)).erase c0)
        (fun c1 => t 1 c1 * permAux t m 2 (((List.range (m + 2)).erase c0).erase c1)) = _
    rw [e, lsum_mul_right]
    have h1 := lsum_erase (t 1) hc0
    grind
  have e : lsum (List.range (m + 2))
      (fun c0 => t 0 c0 * permAux t (m + 1) 1 ((List.range (m + 2)).erase c0)) =
      lsum (List.range (m + 2))
        (fun c0 => t 0 c0 * ((fact m : Int) * (lsum (List.range (m + 2)) (t 1) - t 1 c0))) :=
    lsum_congr (fun c0 hc0 => by
      show t 0 c0 * permAux t (m + 1) 1 ((List.range (m + 2)).erase c0) = _
      rw [inner c0 hc0])
  show lsum (List.range (m + 2))
      (fun c0 => t 0 c0 * permAux t (m + 1) 1 ((List.range (m + 2)).erase c0)) = _
  rw [e, lsum_pairs]

theorem S_tail2 (m : Nat) (f : Nat → Int) (h : ∀ j, 2 ≤ j → f j = 1) :
    S (m + 2) f = f 0 + f 1 + m := by
  induction m with
  | zero => show S 0 f + f 0 + f 1 = _; simp [S]
  | succ m ih =>
    show S (m + 2) f + f (m + 2) = _
    rw [ih, h (m + 2) (by omega)]
    push_cast
    omega

theorem ops_far (s : Int) (r c : Nat) (h : 2 ≤ r ∨ 2 ≤ c) : onesPlusSquare s r c = 1 := by
  unfold onesPlusSquare
  rw [if_neg (by omega), if_neg (by omega)]
  omega

/-- **(d) for every `n ≥ 2`:** `perm n (ones + square s) = n! + 2·(n−2)!·s²`. -/
theorem perm_square (n : Nat) (hn : 2 ≤ n) (s : Int) :
    perm n (onesPlusSquare s) = (fact n : Int) + 2 * (fact (n - 2) : Int) * s * s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, perm_two_rows m _ (fun r c h => ops_far s r c (Or.inl h)),
    lsum_range, lsum_range, lsum_range,
    S_tail2 m (onesPlusSquare s 0) (fun j h => ops_far s 0 j (Or.inr h)),
    S_tail2 m (onesPlusSquare s 1) (fun j h => ops_far s 1 j (Or.inr h)),
    S_tail2 m (fun c => onesPlusSquare s 0 c * onesPlusSquare s 1 c) (fun j h => by
      show onesPlusSquare s 0 j * onesPlusSquare s 1 j = 1
      rw [ops_far s 0 j (Or.inr h), ops_far s 1 j (Or.inr h)]
      rfl)]
  have v00 : onesPlusSquare s 0 0 = 1 + s := by simp [onesPlusSquare]
  have v01 : onesPlusSquare s 0 1 = 1 - s := by simp [onesPlusSquare]
  have v10 : onesPlusSquare s 1 0 = 1 - s := by simp [onesPlusSquare]
  have v11 : onesPlusSquare s 1 1 = 1 + s := by simp [onesPlusSquare]
  have f2 : (fact (m + 2) : Int) = ((m : Int) + 2) * (((m : Int) + 1) * (fact m : Int)) := by
    show (((m + 1 + 1) * ((m + 1) * fact m) : Nat) : Int) = _
    push_cast
    grind
  rw [v00, v01, v10, v11, f2]
  grind

/-! ## v5's write pair is one square -/

/-- Pairing I (cells (0,0), (1,1)) minus Pairing II (cells (0,1), (1,0)) on two rows and two
columns is the square `sq 1 0 0`. Reading it as the 13/24 vs 14/23 writes of v5's write/reset test,
with rows = depths 1, 2 and columns = depths 3, 4, is an interpretation; the arithmetic is checked. -/
theorem write_pair_is_square : ∀ a b : Fin 2,
    ((if (a.val = 0 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 1) then 1 else 0)
      - (if (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) then 1 else 0) : Int)
      = sq 1 0 0 a.val b.val := by
  decide

/-- The constant table is totals-form with `Q > 0`: the sign split needs total zero. -/
theorem ones_positive : Q 3 (totals (fun _ => 1) (fun _ => 0)) = 18 := by decide +kernel

end Obelisk.Lemma1

#print axioms Obelisk.Lemma1.comb_eval_inner
#print axioms Obelisk.Lemma1.sq_hidden
#print axioms Obelisk.Lemma1.hidden_spanned
#print axioms Obelisk.Lemma1.split
#print axioms Obelisk.Lemma1.totals_meet_hidden
#print axioms Obelisk.Lemma1.Q_formula
#print axioms Obelisk.Lemma1.Q_hidden
#print axioms Obelisk.Lemma1.cross_zero
#print axioms Obelisk.Lemma1.Q_hidden_all
#print axioms Obelisk.Lemma1.Q_totals
#print axioms Obelisk.Lemma1.cauchy
#print axioms Obelisk.Lemma1.Q_totals_nonpos
#print axioms Obelisk.Lemma1.perm_square_4
#print axioms Obelisk.Lemma1.perm_square
#print axioms Obelisk.Lemma1.write_pair_is_square
#print axioms Obelisk.Lemma1.ones_positive
