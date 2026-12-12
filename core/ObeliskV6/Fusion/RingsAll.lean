import ObeliskV6.Fusion.Rings

/-!
# Fusion — `Vec(ℤ/n)` and `TY(ℤ/n)` are fusion rings for every `n`

Lean core only. `Fusion.Rings` builds `vecTable n` and `tyTable n` for `n ≤ 5` by `decide`. Here
the five checks are proved for every `n ≥ 1`, with the same tables, so `vecRing n` and `tyRing n`
are fusion rings for every `n` (`vecRing_table`, `tyRing_table`).

* `vec_invertible`, `vec_outcomes`: every label of `Vec(ℤ/n)` is invertible; `a ⊗ b` has one outcome.
* `ty_group_invertible`, `ty_line_invertible_iff`: in `TY(ℤ/n)` every group label is invertible,
  and the line `m` is invertible exactly when `n = 1`.
* `ty_line_square`: `m ⊗ m` has `n` outcomes, each group label once.
* `ty_dim_character`: with `d(g) = 1` and `d(m) = r`, `r² = n`, the dimension vector is a
  character: `Σ_c N_ab^c d(c) = d(a) d(b)` for all labels.
-/

set_option linter.unusedSimpArgs false

namespace ObeliskV6.Fusion

/-! ## Arithmetic modulo `n` -/

theorem mod_two (x n : Nat) (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

theorem mod_neg (a n : Nat) (ha : a < n) : (n - a) % n = if a = 0 then 0 else n - a := by
  split
  · subst_vars; simp
  · exact Nat.mod_eq_of_lt (by omega)

theorem add_mod_eq (a b n : Nat) (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := mod_two _ _ (by omega)

theorem sum_single_lt (f : Nat → Nat) (j v m : Nat) (hjm : j < m) (hj : f j = v)
    (h0 : ∀ i, i < m → i ≠ j → f i = 0) : sumTo f m = v := by
  have aux : ∀ k, k ≤ m → sumTo f k = if j < k then v else 0 := by
    intro k hk
    induction k with
    | zero => simp [sumTo]
    | succ k ih =>
      show sumTo f k + f k = _
      rw [ih (by omega)]
      by_cases e : k = j
      · subst e; rw [hj]; simp
      · rw [h0 k (by omega) e]
        by_cases h1 : j < k
        · simp [h1, show j < k + 1 by omega]
        · simp [h1, show ¬ j < k + 1 by omega]
  rw [aux m (Nat.le_refl m)]; simp [hjm]

theorem sum_zero (f : Nat → Nat) (m : Nat) (h : ∀ i, i < m → f i = 0) : sumTo f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => show sumTo f m + f m = 0; rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sum_const (m c : Nat) (f : Nat → Nat) (h : ∀ i, i < m → f i = c) : sumTo f m = m * c := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    show sumTo f m + f m = (m + 1) * c
    rw [ih (fun i hi => h i (by omega)), h m (by omega), Nat.succ_mul]

/-- Each residue `d` is `e + x` for exactly one `e < n`. -/
theorem sum_shift (n x d : Nat) (hx : x < n) (hd : d < n) :
    sumTo (fun e => if d = (e + x) % n then 1 else 0) n = 1 := by
  apply sum_single_lt _ (if x ≤ d then d - x else d + n - x) 1 n (by split <;> omega)
  · have e : d = ((if x ≤ d then d - x else d + n - x) + x) % n := by
      split
      · rw [Nat.sub_add_cancel (by assumption), Nat.mod_eq_of_lt hd]
      · rw [show d + n - x + x = d + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
    simp only [← e, ↓reduceIte]
  · intro i hi hne
    have e : ¬ d = (i + x) % n := by
      rw [add_mod_eq i x n hi hx]
      by_cases hxd : x ≤ d <;> simp only [hxd, ↓reduceIte] at hne <;> split <;> omega
    simp only [e, ↓reduceIte]

/-! ## `Vec(ℤ/n)` -/

theorem vec_N (n a b c : Nat) : (vecTable n).N a b c = if (a + b) % n = c then 1 else 0 := rfl

theorem vec_unit (n : Nat) (_hn : 0 < n) : (vecTable n).unitCheck = true := by
  apply allTo_intro; intro a ha; apply allTo_intro; intro b hb
  have ha : a < n := ha
  have hb : b < n := hb
  show ((if (0 + a) % n = b then 1 else 0) == (if a = b then 1 else 0) &&
    (if (a + 0) % n = b then 1 else 0) == (if a = b then 1 else 0)) = true
  rw [Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt ha]
  simp

theorem vec_dual (n : Nat) (hn : 0 < n) : (vecTable n).dualCheck = true := by
  apply allTo_intro; intro a ha
  have ha : a < n := ha
  show (decide ((n - a) % n < n) && (n - (n - a) % n) % n == a) = true
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rw [mod_neg a n ha]
  split
  · subst_vars; simp
  · rw [show n - (n - a) = a by omega, Nat.mod_eq_of_lt ha]

theorem vec_based (n : Nat) (_hn : 0 < n) : (vecTable n).basedCheck = true := by
  apply allTo_intro; intro a ha; apply allTo_intro; intro b hb
  have ha : a < n := ha
  have hb : b < n := hb
  show ((if (a + b) % n = 0 then 1 else 0) == if b = (n - a) % n then 1 else 0) = true
  rw [add_mod_eq a b n ha hb, mod_neg a n ha]
  simp only [beq_iff_eq]
  (repeat' split) <;> omega

theorem vec_assoc (n : Nat) (hn : 0 < n) : (vecTable n).assocCheck = true := by
  apply allTo_intro; intro a ha; apply allTo_intro; intro b hb
  apply allTo_intro; intro c hc; apply allTo_intro; intro d hd
  simp only [beq_iff_eq]
  show sumTo (fun e => (if (a + b) % n = e then 1 else 0) * (if (e + c) % n = d then 1 else 0)) n =
    sumTo (fun e => (if (b + c) % n = e then 1 else 0) * (if (a + e) % n = d then 1 else 0)) n
  rw [sum_single_lt _ ((a + b) % n) _ n (Nat.mod_lt _ hn) rfl (fun i _ hi => by
      simp [Ne.symm hi]),
    sum_single_lt _ ((b + c) % n) _ n (Nat.mod_lt _ hn) rfl (fun i _ hi => by
      simp [Ne.symm hi])]
  simp only [ite_true, Nat.one_mul]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem vec_frob (n : Nat) (_hn : 0 < n) : (vecTable n).frobCheck = true := by
  apply allTo_intro; intro a ha; apply allTo_intro; intro b hb; apply allTo_intro; intro c hc
  have ha : a < n := ha
  have hb : b < n := hb
  have hc : c < n := hc
  show ((if (a + b) % n = c then 1 else 0) == if ((n - a) % n + c) % n = b then 1 else 0) = true
  rw [add_mod_eq a b n ha hb, mod_neg a n ha]
  simp only [beq_iff_eq]
  by_cases h2 : a = 0
  · simp only [h2, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hc]
    (repeat' split) <;> omega
  · simp only [h2, ↓reduceIte]
    rw [add_mod_eq (n - a) c n (by omega) hc]
    (repeat' split) <;> omega

/-- `Vec(ℤ/n)` is a fusion ring for every `n ≥ 1`. -/
def vecRing (n : Nat) (hn : 0 < n) : FusionRing :=
  .ofChecks (vecTable n) hn (vec_unit n hn) (vec_dual n hn) (vec_based n hn) (vec_assoc n hn)
    (vec_frob n hn)

theorem vecRing_table (n : Nat) (hn : 0 < n) : (vecRing n hn).toTable = vecTable n := rfl

/-- **Every label of `Vec(ℤ/n)` is invertible.** -/
theorem vec_invertible (n : Nat) (hn : 0 < n) (a : Nat) (ha : a < n) : (vecRing n hn).Invertible a := by
  rw [FusionRing.invertible_iff _ ha]
  intro c hc0 hcn
  have hcn : c < n := hcn
  show (if (a + (n - a) % n) % n = c then 1 else 0) = 0
  rw [mod_neg a n ha]
  split
  · subst_vars; simp only [Nat.add_zero, Nat.zero_mod]
    show (if 0 = c then 1 else 0) = 0
    split <;> omega
  · rw [show a + (n - a) = n by omega, Nat.mod_self]; split <;> omega

/-! ## `TY(ℤ/n)` -/

/-- The `TY` rule with the residue written out: no `%`. -/
def tyM (n a b c : Nat) : Nat :=
  if a < n ∧ b < n then (if c = (if a + b < n then a + b else a + b - n) then 1 else 0)
  else if a < n ∨ b < n then (if c = n then 1 else 0)
  else (if c < n then 1 else 0)

theorem ty_N (n a b c : Nat) : (tyTable n).N a b c = tyM n a b c := by
  show (if a < n ∧ b < n then (if c = (a + b) % n then 1 else 0)
    else if a < n ∨ b < n then (if c = n then 1 else 0) else (if c < n then 1 else 0)) = _
  unfold tyM
  by_cases h : a < n ∧ b < n
  · simp only [h, and_self, ↓reduceIte, add_mod_eq a b n h.1 h.2]
  · simp only [h, ↓reduceIte]

theorem ty_dual (n a : Nat) :
    (tyTable n).dual a = if a < n then (if a = 0 then 0 else n - a) else n := by
  show (if a < n then (n - a) % n else n) = _
  by_cases h : a < n
  · simp only [h, ↓reduceIte, mod_neg a n h]
  · simp only [h, ↓reduceIte]

theorem ty_unit (n : Nat) (hn : 0 < n) : (tyTable n).unitCheck = true := by
  apply allTo_intro; intro a ha; apply allTo_intro; intro b hb
  have ha : a < n + 1 := ha
  have hb : b < n + 1 := hb
  show ((tyTable n).N 0 a b == (if a = b then 1 else 0) &&
    (tyTable n).N a 0 b == (if a = b then 1 else 0)) = true
  simp only [ty_N, tyM, beq_iff_eq, Bool.and_eq_true]
  (repeat' split) <;> omega

theorem ty_dual_ok (n : Nat) (_hn : 0 < n) : (tyTable n).dualCheck = true := by
  apply allTo_intro; intro a ha
  have ha : a < n + 1 := ha
  show (decide ((tyTable n).dual a < n + 1) && (tyTable n).dual ((tyTable n).dual a) == a) = true
  simp only [ty_dual, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  (repeat' split) <;> omega

theorem ty_based (n : Nat) (_hn : 0 < n) : (tyTable n).basedCheck = true := by
  apply allTo_intro; intro a ha; apply allTo_intro; intro b hb
  have ha : a < n + 1 := ha
  have hb : b < n + 1 := hb
  show ((tyTable n).N a b 0 == if b = (tyTable n).dual a then 1 else 0) = true
  simp only [ty_N, tyM, ty_dual, beq_iff_eq]
  (repeat' split) <;> omega

theorem ty_frob (n : Nat) (_hn : 0 < n) : (tyTable n).frobCheck = true := by
  apply allTo_intro; intro a ha; apply allTo_intro; intro b hb; apply allTo_intro; intro c hc
  have ha : a < n + 1 := ha
  have hb : b < n + 1 := hb
  have hc : c < n + 1 := hc
  show ((tyTable n).N a b c == (tyTable n).N ((tyTable n).dual a) c b) = true
  simp only [ty_dual, beq_iff_eq]
  by_cases h1 : a < n
  · by_cases h2 : a = 0
    · simp only [h1, h2, ↓reduceIte, ty_N, tyM, true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true]; (repeat' split) <;> omega
    · simp only [h1, h2, ↓reduceIte, ty_N, tyM, true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true]; (repeat' split) <;> omega
  · simp only [h1, ↓reduceIte, ty_N, tyM, true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true]; (repeat' split) <;> omega

/-- Multiplying by `a ⊗ b` and summing over the outcome. -/
theorem ty_mulL (n : Nat) (hn : 0 < n) (a b : Nat) (h : Nat → Nat) :
    sumTo (fun e => (tyTable n).N a b e * h e) (n + 1) =
      if a < n ∧ b < n then h ((a + b) % n) else if a < n ∨ b < n then h n else sumTo h n := by
  by_cases h1 : a < n ∧ b < n
  · simp only [h1, ↓reduceIte]
    apply sum_single_lt _ ((a + b) % n) _ _ (by have := Nat.mod_lt (a + b) hn; omega)
    · show (tyTable n).N a b ((a + b) % n) * _ = _
      show (if a < n ∧ b < n then (if (a + b) % n = (a + b) % n then 1 else 0) else _) * _ = _
      simp [h1]
    · intro i _ hi
      show (if a < n ∧ b < n then (if i = (a + b) % n then 1 else 0) else _) * _ = _
      simp [h1, hi]
  · by_cases h2 : a < n ∨ b < n
    · simp only [h1, h2, ↓reduceIte]
      apply sum_single_lt _ n _ _ (by omega)
      · show (if a < n ∧ b < n then _ else if a < n ∨ b < n then (if n = n then 1 else 0)
          else _) * _ = _
        simp [h1, h2]
      · intro i _ hi
        show (if a < n ∧ b < n then _ else if a < n ∨ b < n then (if i = n then 1 else 0)
          else _) * _ = _
        simp [h1, h2, hi]
    · simp only [h1, h2, ↓reduceIte]
      show sumTo _ n + (tyTable n).N a b n * h n = _
      have e0 : (tyTable n).N a b n = 0 := by
        rw [ty_N]; unfold tyM; simp [h1, h2]
      rw [e0, Nat.zero_mul, Nat.add_zero]
      apply sumTo_congr
      intro i hi
      rw [ty_N]; unfold tyM; simp [h1, h2, hi]

/-- Summing a `TY` coefficient over the group labels in the left slot. -/
theorem ty_sumL (n : Nat) (hn : 0 < n) (c d : Nat) (hc : c < n + 1) (hd : d < n + 1) :
    sumTo (fun e => (tyTable n).N e c d) n =
      if c < n then (if d < n then 1 else 0) else (if d = n then n else 0) := by
  by_cases h1 : c < n
  · simp only [h1, ↓reduceIte]
    by_cases h2 : d < n
    · simp only [h2, ↓reduceIte]
      rw [sumTo_congr _ (fun e => if d = (e + c) % n then 1 else 0) n (fun i hi => by
        show (if i < n ∧ c < n then (if d = (i + c) % n then 1 else 0) else _) = _
        simp [hi, h1])]
      exact sum_shift n c d h1 h2
    · simp only [h2, ↓reduceIte]
      apply sum_zero
      intro i hi
      show (if i < n ∧ c < n then (if d = (i + c) % n then 1 else 0) else _) = _
      have := Nat.mod_lt (i + c) hn
      simp only [hi, h1, and_self, ↓reduceIte]
      split <;> omega
  · have hc' : c = n := by omega
    simp only [h1, ↓reduceIte]
    rw [sum_const n (if d = n then 1 else 0) _ (fun i hi => by
      rw [ty_N]; unfold tyM; simp [hi, h1])]
    split <;> simp

/-- Summing a `TY` coefficient over the group labels in the right slot. -/
theorem ty_sumR (n : Nat) (hn : 0 < n) (a d : Nat) (ha : a < n + 1) (hd : d < n + 1) :
    sumTo (fun e => (tyTable n).N a e d) n =
      if a < n then (if d < n then 1 else 0) else (if d = n then n else 0) := by
  rw [sumTo_congr _ (fun e => (tyTable n).N e a d) n (fun i _ => by
    rw [ty_N, ty_N]; unfold tyM
    simp only [Nat.add_comm a i, And.comm (a := a < n), Or.comm (a := a < n)])]
  exact ty_sumL n hn a d ha hd

theorem ty_assoc (n : Nat) (hn : 0 < n) : (tyTable n).assocCheck = true := by
  apply allTo_intro; intro a ha; apply allTo_intro; intro b hb
  apply allTo_intro; intro c hc; apply allTo_intro; intro d hd
  have ha : a < n + 1 := ha
  have hb : b < n + 1 := hb
  have hc : c < n + 1 := hc
  have hd : d < n + 1 := hd
  simp only [beq_iff_eq]
  show sumTo (fun e => (tyTable n).N a b e * (tyTable n).N e c d) (n + 1) =
    sumTo (fun e => (tyTable n).N b c e * (tyTable n).N a e d) (n + 1)
  rw [ty_mulL n hn a b, ty_mulL n hn b c, ty_sumL n hn c d hc hd, ty_sumR n hn a d ha hd]
  have m1 := Nat.mod_lt (a + b) hn
  have m2 := Nat.mod_lt (b + c) hn
  simp only [ty_N, tyM]
  by_cases h1 : a < n <;> by_cases h2 : b < n <;> by_cases h3 : c < n <;>
    simp only [h1, h2, h3, and_self, and_true, true_and, and_false, false_and, or_self,
      or_true, true_or, or_false, false_or, ↓reduceIte, m1, m2] <;>
    (try rw [add_mod_eq a b n h1 h2]) <;> (try rw [add_mod_eq b c n h2 h3]) <;>
    (repeat' split) <;> omega

/-- `TY(ℤ/n)` is a fusion ring for every `n ≥ 1`. -/
def tyRing (n : Nat) (hn : 0 < n) : FusionRing :=
  .ofChecks (tyTable n) (Nat.succ_pos n) (ty_unit n hn) (ty_dual_ok n hn) (ty_based n hn)
    (ty_assoc n hn) (ty_frob n hn)

theorem tyRing_table (n : Nat) (hn : 0 < n) : (tyRing n hn).toTable = tyTable n := rfl

/-- **Every group label of `TY(ℤ/n)` is invertible.** -/
theorem ty_group_invertible (n : Nat) (hn : 0 < n) (a : Nat) (ha : a < n) :
    (tyRing n hn).Invertible a := by
  rw [FusionRing.invertible_iff _ (show a < n + 1 by omega)]
  intro c hc0 hcn
  have hcn : c < n + 1 := hcn
  show (tyTable n).N a ((tyTable n).dual a) c = 0
  simp only [ty_N, ty_dual, tyM]
  (repeat' split) <;> omega

/-- **The line `m` of `TY(ℤ/n)` is invertible exactly when `n = 1`.** -/
theorem ty_line_invertible_iff (n : Nat) (hn : 0 < n) :
    (tyRing n hn).Invertible n ↔ n = 1 := by
  rw [FusionRing.invertible_iff _ (show n < n + 1 by omega)]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have h1 := h 1 (by omega) (show 1 < n + 1 by omega)
    change (tyTable n).N n ((tyTable n).dual n) 1 = 0 at h1
    simp only [ty_N, ty_dual, tyM] at h1
    revert h1
    (repeat' split) <;> omega
  · intro h1 c hc0 hcn
    have hcn : c < n + 1 := hcn
    show (tyTable n).N n ((tyTable n).dual n) c = 0
    simp only [ty_N, ty_dual, tyM]
    (repeat' split) <;> omega

theorem ty_line_not_invertible_of_two_le (n : Nat) (hn : 2 ≤ n) :
    ¬ (tyRing n (by omega)).Invertible n := by
  rw [ty_line_invertible_iff]; omega

/-- **`m ⊗ m` has `n` outcomes, each group label once**: the squared quantum dimension of the
line is `|ℤ/n|`. -/
theorem ty_line_square (n : Nat) (hn : 0 < n) :
    (tyRing n hn).outcomes n n = n ∧
      ∀ c, c < n + 1 → (tyRing n hn).N n n c = if c < n then 1 else 0 := by
  constructor
  · show sumTo ((tyTable n).N n n) (n + 1) = n
    show sumTo _ n + (tyTable n).N n n n = n
    rw [sum_const n 1 _ (fun i hi => by rw [ty_N]; unfold tyM; simp [hi]), Nat.mul_one]
    rw [ty_N]; unfold tyM; simp
  · intro c _
    show (tyTable n).N n n c = _
    rw [ty_N]; unfold tyM; simp

/-! ## The quantum dimension as a character -/

/-- Integer sums. -/
def sumZ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumZ f m + f m

theorem sumZ_congr (f g : Nat → Int) : ∀ m, (∀ i, i < m → f i = g i) → sumZ f m = sumZ g m
  | 0, _ => rfl
  | m + 1, h => by
      show sumZ f m + f m = sumZ g m + g m
      rw [sumZ_congr f g m (fun i hi => h i (by omega)), h m (by omega)]

theorem sumZ_single (f : Nat → Int) (j m : Nat) (hjm : j < m)
    (h0 : ∀ i, i < m → i ≠ j → f i = 0) : sumZ f m = f j := by
  have aux : ∀ k, k ≤ m → sumZ f k = if j < k then f j else 0 := by
    intro k hk
    induction k with
    | zero => simp [sumZ]
    | succ k ih =>
      show sumZ f k + f k = _
      rw [ih (by omega)]
      by_cases e : k = j
      · subst e; simp
      · rw [h0 k (by omega) e]
        by_cases h1 : j < k
        · simp [h1, show j < k + 1 by omega]
        · simp [h1, show ¬ j < k + 1 by omega]
  rw [aux m (Nat.le_refl m)]; simp [hjm]

theorem sumZ_const (m : Nat) (c : Int) (f : Nat → Int) (h : ∀ i, i < m → f i = c) :
    sumZ f m = m * c := by
  induction m with
  | zero => simp [sumZ]
  | succ m ih =>
    show sumZ f m + f m = ((m + 1 : Nat) : Int) * c
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]
    rw [Int.natCast_add, Int.add_mul]; simp

/-- The dimension vector of `TY(ℤ/n)` with `d(m) = r`: one on the group, `r` on the line. -/
def tyDim (n : Nat) (r : Int) (c : Nat) : Int := if c < n then 1 else r

/-- **The quantum dimension is a character of `TY(ℤ/n)`** whenever `r² = n`:
`Σ_c N_ab^c d(c) = d(a) d(b)` for all labels `a, b`. The group labels have dimension `1`, and the
line has dimension `√n`. -/
theorem ty_dim_character (n : Nat) (hn : 0 < n) (r : Int) (hr : r * r = n) (a b : Nat)
    (ha : a < n + 1) (hb : b < n + 1) :
    sumZ (fun c => ((tyRing n hn).N a b c : Int) * tyDim n r c) (n + 1) =
      tyDim n r a * tyDim n r b := by
  show sumZ (fun c => ((tyTable n).N a b c : Int) * tyDim n r c) (n + 1) = _
  by_cases h1 : a < n ∧ b < n
  · rw [sumZ_single _ ((a + b) % n) _ (by have := Nat.mod_lt (a + b) hn; omega) (fun i _ hi => by
      show ((if a < n ∧ b < n then (if i = (a + b) % n then 1 else 0) else _ : Nat) : Int) * _ = 0
      simp [h1, hi])]
    show ((if a < n ∧ b < n then (if (a + b) % n = (a + b) % n then 1 else 0) else _ : Nat) : Int)
      * _ = _
    have := Nat.mod_lt (a + b) hn
    simp [h1, tyDim, this]
  · by_cases h2 : a < n ∨ b < n
    · rw [sumZ_single _ n _ (by omega) (fun i _ hi => by
        show ((if a < n ∧ b < n then _ else if a < n ∨ b < n then (if i = n then 1 else 0)
          else _ : Nat) : Int) * _ = 0
        simp [h1, h2, hi])]
      show ((if a < n ∧ b < n then _ else if a < n ∨ b < n then (if n = n then 1 else 0)
          else _ : Nat) : Int) * _ = _
      simp only [h1, h2, ↓reduceIte, tyDim, Nat.lt_irrefl]
      by_cases h3 : a < n
      · simp [h3, show ¬ b < n by omega]
      · simp [h3, show b < n by omega]
    · show sumZ _ n + ((tyTable n).N a b n : Int) * tyDim n r n = _
      have e0 : (tyTable n).N a b n = 0 := by
        rw [ty_N]; unfold tyM; simp [h1, h2]
      rw [e0, sumZ_const n 1 _ (fun i hi => by
        rw [ty_N]; unfold tyM; simp [h1, h2, hi, tyDim])]
      simp only [tyDim, show ¬ a < n by omega, show ¬ b < n by omega, ↓reduceIte, hr]
      simp

/-- The same for `Vec(ℤ/n)`: every label has dimension one, and `a ⊗ b` has one outcome. -/
theorem vec_outcomes (n : Nat) (hn : 0 < n) (a b : Nat) : (vecRing n hn).outcomes a b = 1 := by
  show sumTo (fun c => if (a + b) % n = c then 1 else 0) n = 1
  exact sum_single_lt _ ((a + b) % n) 1 n (Nat.mod_lt _ hn) (by simp)
    (fun i _ hi => by simp [Ne.symm hi])

end ObeliskV6.Fusion
