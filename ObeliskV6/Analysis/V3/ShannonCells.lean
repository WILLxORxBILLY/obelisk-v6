import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/ShannonCells.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Ordered-cell weights: the telescoping identity

Algebraic content of `theory/acquisition/shannon-seams-and-maxent-hierarchy.md` §2.
`s a b` stands for an interval quantity such as `H(U_a, …, U_b)`. The empty interval is
`s (k+1) k = 0`. Conditional mutual information, KL, and the maxent hierarchy are not
formalized here. `four_window_blocks` assembles four windows of three successive blocks
into the block combination `block(L,Q) + block(P,R) − block(P,Q) − block(L,R)`. Naming
that combination as conditional mutual information, and counting which pairs survive, stay
hand proofs in the note.
-/

namespace ObeliskV3M.ShannonCells

/-- Cell between positions `i < j`, from the interval function `s`. -/
def kappa (s : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  s i (j - 1) + s (i + 1) j - s (i + 1) (j - 1) - s i j

/-- Value of a half-open block `[start, stop)`, or `0` when the block is empty. -/
def block (s : ℕ → ℕ → ℝ) (start stop : ℕ) : ℝ :=
  if start < stop then s start (stop - 1) else 0

lemma sum_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f (i + 1) = ∑ j ∈ Finset.range (n + 1), f j - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ∑ i ∈ Finset.range (n + 1), f (i + 1)
          = ∑ i ∈ Finset.range n, f (i + 1) + f (n + 1) := by rw [Finset.sum_range_succ]
      _ = (∑ j ∈ Finset.range (n + 1), f j - f 0) + f (n + 1) := by rw [ih]
      _ = ∑ j ∈ Finset.range (n + 1), f j + f (n + 1) - f 0 := by ring
      _ = ∑ j ∈ Finset.range (n + 2), f j - f 0 := by
            rw [Finset.sum_range_succ f (n + 1)]

/-- One new right endpoint. The cells that touch it collapse to the two boundary intervals. -/
theorem column_sum (s : ℕ → ℕ → ℝ) (empty : ∀ k, s (k + 1) k = 0) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, kappa s i n = s 0 (n - 1) + s n n - s 0 n := by
  have hAC : ∑ i ∈ Finset.range n, s i (n - 1) - ∑ i ∈ Finset.range n, s (i + 1) (n - 1)
      = s 0 (n - 1) := by
    rw [sum_shift (fun j => s j (n - 1)) n, Finset.sum_range_succ]
    have hz : s n (n - 1) = 0 := by
      have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
      rw [← hn1]
      simpa [Nat.add_sub_cancel] using empty (n - 1)
    rw [hz]
    ring
  have hBD : ∑ i ∈ Finset.range n, s (i + 1) n - ∑ i ∈ Finset.range n, s i n
      = s n n - s 0 n := by
    rw [sum_shift (fun j => s j n) n, Finset.sum_range_succ]
    ring
  simp_rw [kappa]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Every cell on `{0, …, n-1}` sums to the single-site terms minus the whole block. -/
theorem cells_from_zero (s : ℕ → ℕ → ℝ) (empty : ∀ k, s (k + 1) k = 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, kappa s i j
      = ∑ j ∈ Finset.range n, s j j - block s 0 n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [block]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [column_sum s empty hpos]
      simp [block, hpos, Nat.zero_lt_succ]
      ring

lemma kappa_shift (s : ℕ → ℕ → ℝ) (L i j : ℕ) (hj : 0 < j) :
    kappa (fun a b => s (L + a) (L + b)) i j = kappa s (L + i) (L + j) := by
  have hsub : L + j - 1 = L + (j - 1) := Nat.add_sub_assoc hj L
  have hsucc : (L + i) + 1 = L + (i + 1) := Nat.add_assoc L i 1
  unfold kappa
  rw [hsub, hsucc]

/-- Cells inside a half-open window `[L, L+n)`, for an interval function with empty blocks zero. -/
theorem cells_in_window (s : ℕ → ℕ → ℝ) (empty : ∀ k, s (k + 1) k = 0) (L n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, kappa s (L + i) (L + j)
      = ∑ j ∈ Finset.range n, s (L + j) (L + j) - block s L (L + n) := by
  let t : ℕ → ℕ → ℝ := fun a b => s (L + a) (L + b)
  have hempty : ∀ k, t (k + 1) k = 0 := by
    intro k
    simpa [t, Nat.add_assoc] using empty (L + k)
  have h := cells_from_zero t hempty n
  have hsum : ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, kappa t i j
      = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, kappa s (L + i) (L + j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hlt : i < j := Finset.mem_range.mp hi
    exact kappa_shift s L i j (Nat.pos_of_ne_zero (fun hz => Nat.not_lt_zero i (by simpa [hz] using hlt)))
  rw [hsum] at h
  have hblock : block t 0 n = block s L (L + n) := by
    by_cases hn : n = 0
    · simp [block, hn, t]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have : L + (n - 1) = L + n - 1 := (Nat.add_sub_assoc hpos L).symm
      simp [block, t, hpos, Nat.lt_add_of_pos_right hpos, this]
  simpa [t, hblock] using h

/-- Sum of the diagonal values `s j j` on the half-open index window `[start, start + len)`. -/
def diagSum (s : ℕ → ℕ → ℝ) (start len : ℕ) : ℝ :=
  ∑ j ∈ Finset.range len, s (start + j) (start + j)

lemma diagSum_append (s : ℕ → ℕ → ℝ) (start m n : ℕ) :
    diagSum s start (m + n) = diagSum s start m + diagSum s (start + m) n := by
  unfold diagSum
  rw [Finset.sum_range_add]
  refine congrArg (fun t => (∑ i ∈ Finset.range m, s (start + i) (start + i)) + t) ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [Nat.add_assoc]

lemma diagSum_four_cancel (s : ℕ → ℕ → ℝ) (L a b c : ℕ) :
    diagSum s L (a + b + c) - diagSum s L (a + b)
      - diagSum s (L + a) (b + c) + diagSum s (L + a) b = 0 := by
  have h1 := diagSum_append s L a (b + c)
  have h2 := diagSum_append s L a b
  have habc : diagSum s L (a + b + c) = diagSum s L (a + (b + c)) := by
    rw [Nat.add_assoc]
  rw [habc, h1, h2]
  ring

/-- Four windows on three successive blocks. The single-site terms cancel, so
`W(L,R) − W(L,Q) − W(P,R) + W(P,Q)` equals
`block(L,Q) + block(P,R) − block(P,Q) − block(L,R)`,
with `P = L+a`, `Q = L+a+b`, `R = L+a+b+c`. This is the algebraic assembly behind
`I(U_A ; U_B | U_M)` once `block` is joint entropy. The entropy identification is not here. -/
theorem four_window_blocks (s : ℕ → ℕ → ℝ) (empty : ∀ k, s (k + 1) k = 0) (L a b c : ℕ) :
    (∑ j ∈ Finset.range (a + b + c), ∑ i ∈ Finset.range j, kappa s (L + i) (L + j))
      - (∑ j ∈ Finset.range (a + b), ∑ i ∈ Finset.range j, kappa s (L + i) (L + j))
      - (∑ j ∈ Finset.range (b + c), ∑ i ∈ Finset.range j, kappa s ((L + a) + i) ((L + a) + j))
      + (∑ j ∈ Finset.range b, ∑ i ∈ Finset.range j, kappa s ((L + a) + i) ((L + a) + j))
      =
    block s L (L + a + b) + block s (L + a) (L + a + b + c)
      - block s (L + a) (L + a + b) - block s L (L + a + b + c) := by
  have hLR := cells_in_window s empty L (a + b + c)
  have hLQ := cells_in_window s empty L (a + b)
  have hPR := cells_in_window s empty (L + a) (b + c)
  have hPQ := cells_in_window s empty (L + a) b
  rw [hLR, hLQ, hPR, hPQ]
  have hR : L + (a + b + c) = L + a + b + c := by omega
  have hQ : L + (a + b) = L + a + b := by omega
  have hPR' : (L + a) + (b + c) = L + a + b + c := by omega
  have hPQ' : (L + a) + b = L + a + b := by omega
  rw [hR, hQ, hPR', hPQ']
  have hdiag := diagSum_four_cancel s L a b c
  simp only [diagSum] at hdiag
  linarith

end ObeliskV3M.ShannonCells
