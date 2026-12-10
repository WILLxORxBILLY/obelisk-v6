import Obelisk.Readings.ProductChannel

/-!
# Reading: divisible and indivisible stochastic processes (Barandes)

Lean core only. **What this reading adds to the primitives:** a *stochastic table* on a finite set
of readings, and a *process* given by its tables from a start time. This is a declared law (a
transition chance), so the module is a reading.

Conventions. A table `A : Nat → Nat → Rat` on `n` readings has `A i j` = the chance of reading `i`
at the later time given reading `j` at the earlier one; a table is *stochastic* when its entries are
non-negative and every column sums to one. Tables act on the left: `tmul n K A` is `K` after `A`.

What each kind of map is, stated once (no semigroup law or inverse is assumed anywhere):
* **stochastic**: a single table, `Stochastic n A`.
* **divisible** (Barandes): for every earlier time `s` and later time `t` some *stochastic* table
  `K` joins them, `Γ t = K Γ s` (`Divisible`). Nothing says `K` depends only on `t − s`.
* **semigroup** (time-homogeneous Markov): `Γ (s + t) = Γ t · Γ s` (`Semigroup`). A semigroup of
  stochastic tables is divisible (`Semigroup.divisible`); the converse is not claimed.
* **indivisible**: not divisible (`Indivisible`).

Proved here:
1. `joins_equal_columns`: if the earlier table has two equal columns, so does anything joined to it:
   *what the earlier time has forgotten, no table can bring back.* Hence `no_join_of_columns`.
2. **The 2×2 law.** `sym2 μ = ½[[1+μ, 1−μ], [1−μ, 1+μ]]` (stochastic exactly when `−1 ≤ μ ≤ 1`,
   `sym2_stochastic_iff`) satisfies `sym2 a · sym2 b = sym2 (a b)` (`sym2_mul`), and
   `sym2 μ₁ → sym2 μ₂` is divisible **iff** `μ₂ = c μ₁` with `−1 ≤ c ≤ 1` (`sym2_divides_iff`).
3. **The two-cell witness** (v3 canon 4.7; the footprint collision): the tables
   `I → [[½,½],[½,½]] → [[0,1],[1,0]]` are each stochastic, yet *no table at all*, stochastic or
   not, joins the middle one to the last (`twoCell_no_join`), so the process is indivisible
   (`twoCell_indivisible`). Its divisible counterpart `k ↦ sym2 (r^k)` is a semigroup and divisible
   for every `−1 ≤ r ≤ 1` (`geomProcess_semigroup`, `geomProcess_divisible`).
4. **The classical four-state cycle reproduces it** (`cycle_reproduces`): hidden states `0,1,2,3`
   stepping `h ↦ h+1 mod 4`, read through the labels `0,0,1,1` and prepared uniformly inside a label,
   give exactly the three tables. The hidden process is a semigroup (`iterate_semigroup`), hence
   divisible; its reading is indivisible. The indivisibility certifies information held in a part
   no single reading shows, not a quantum mechanism.
-/

namespace Obelisk.Readings.Dynamics

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel

/-! ## 1. Tables, stochastic tables, processes -/

/-- A table on readings indexed by `Nat`; `A i j` is the chance of `i` later given `j` earlier. -/
abbrev ChanceTable := Nat → Nat → Rat

/-- `K` after `A`, summing over the `m` middle readings. -/
def tmul (m : Nat) (K A : ChanceTable) : ChanceTable := fun i k => sumTo m (fun j => K i j * A j k)

/-- Equality of two tables on the `n × n` readings. -/
def TEq (n : Nat) (A B : ChanceTable) : Prop := ∀ i k, i < n → k < n → A i k = B i k

/-- A stochastic table on `n` readings: non-negative entries, every column sums to one. -/
def Stochastic (n : Nat) (A : ChanceTable) : Prop :=
  (∀ i j, i < n → j < n → 0 ≤ A i j) ∧ (∀ j, j < n → sumTo n (fun i => A i j) = 1)

/-- `K` joins `A` to `B`: `B = K A` on `n` readings. -/
def Joins (n : Nat) (K A B : ChanceTable) : Prop := TEq n B (tmul n K A)

/-- Some stochastic table joins `A` (earlier) to `B` (later). -/
def DividesFrom (n : Nat) (A B : ChanceTable) : Prop := ∃ K, Stochastic n K ∧ Joins n K A B

/-- **Divisible** (Barandes): every earlier time is joined to every later time by a stochastic
table. The times `τ` carry only an order. -/
def Divisible {τ : Type} [LE τ] (n : Nat) (Γ : τ → ChanceTable) : Prop :=
  ∀ s t, s ≤ t → DividesFrom n (Γ s) (Γ t)

/-- **Indivisible**: not divisible. -/
def Indivisible {τ : Type} [LE τ] (n : Nat) (Γ : τ → ChanceTable) : Prop := ¬ Divisible n Γ

/-- **Semigroup** (time-homogeneous Markov) on natural times: `Γ (s + t) = Γ t · Γ s`. -/
def Semigroup (n : Nat) (Γ : Nat → ChanceTable) : Prop := ∀ s t, TEq n (Γ (s + t)) (tmul n (Γ t) (Γ s))

/-- A semigroup of stochastic tables is divisible: the divider from `s` to `s + d` is `Γ d`. -/
theorem Semigroup.divisible (n : Nat) (Γ : Nat → ChanceTable) (hst : ∀ t, Stochastic n (Γ t))
    (h : Semigroup n Γ) : Divisible n Γ := by
  intro s t hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨Γ d, hst d, h s d⟩

/-! ## 2. What the earlier time forgets, no table brings back -/

/-- If `A` has equal columns `k` and `k'`, so does `K A`, for every table `K`. -/
theorem joins_equal_columns (n : Nat) (K A : ChanceTable) (k k' : Nat)
    (hA : ∀ j, j < n → A j k = A j k') (i : Nat) : tmul n K A i k = tmul n K A i k' := by
  unfold tmul
  exact sumTo_congr n _ _ (fun j hj => by rw [hA j hj])

/-- If `A` has equal columns `k, k'` and `B` does not, **no table at all** joins `A` to `B`. -/
theorem no_join_of_columns (n : Nat) (A B : ChanceTable) (k k' i : Nat) (hk : k < n) (hk' : k' < n)
    (hi : i < n) (hA : ∀ j, j < n → A j k = A j k') (hB : B i k ≠ B i k') :
    ¬ ∃ K, Joins n K A B := by
  rintro ⟨K, hK⟩
  apply hB
  rw [hK i k hi hk, hK i k' hi hk']
  exact joins_equal_columns n K A k k' hA i

/-! ## 3. The 2×2 law -/

/-- `sym2 μ = ½ [[1+μ, 1−μ], [1−μ, 1+μ]]`. -/
def sym2 (μ : Rat) : ChanceTable := fun i j => if i = j then (1 + μ) / 2 else (1 - μ) / 2

private theorem two_cases (i : Nat) (hi : i < 2) : i = 0 ∨ i = 1 := by omega

theorem sym2_stochastic_iff (μ : Rat) : Stochastic 2 (sym2 μ) ↔ -1 ≤ μ ∧ μ ≤ 1 := by
  constructor
  · rintro ⟨hpos, _⟩
    have h0 := hpos 0 0 (by omega) (by omega)
    have h1 := hpos 0 1 (by omega) (by omega)
    simp only [sym2] at h0 h1
    simp at h0 h1
    constructor <;> grind
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun i j hi hj => ?_, fun j hj => ?_⟩
    · unfold sym2; split <;> grind
    · rcases two_cases j hj with rfl | rfl <;> simp [sumTo, sym2] <;> grind

/-- **The monoid law** `sym2 a · sym2 b = sym2 (a b)`. -/
theorem sym2_mul (a b : Rat) : TEq 2 (tmul 2 (sym2 a) (sym2 b)) (sym2 (a * b)) := by
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp [tmul, sumTo, sym2] <;> grind

/-- **The 2×2 criterion.** `sym2 μ₁ → sym2 μ₂` is divisible exactly when `μ₂ = c μ₁`, `|c| ≤ 1`. -/
theorem sym2_divides_iff (μ₁ μ₂ : Rat) :
    DividesFrom 2 (sym2 μ₁) (sym2 μ₂) ↔ ∃ c, -1 ≤ c ∧ c ≤ 1 ∧ μ₂ = c * μ₁ := by
  constructor
  · rintro ⟨K, ⟨hpos, hsum⟩, hJ⟩
    have e00 := hJ 0 0 (by omega) (by omega)
    have e01 := hJ 0 1 (by omega) (by omega)
    have s0 := hsum 0 (by omega)
    have p00 := hpos 0 0 (by omega) (by omega)
    have p01 := hpos 0 1 (by omega) (by omega)
    have p10 := hpos 1 0 (by omega) (by omega)
    have p11 := hpos 1 1 (by omega) (by omega)
    have s1 := hsum 1 (by omega)
    simp [tmul, sumTo, sym2] at e00 e01 s0 s1
    refine ⟨K 0 0 - K 0 1, by grind, by grind, by grind⟩
  · rintro ⟨c, hlo, hhi, rfl⟩
    refine ⟨sym2 c, (sym2_stochastic_iff c).2 ⟨hlo, hhi⟩, ?_⟩
    intro i k hi hk
    exact (sym2_mul c μ₁ i k hi hk).symm

/-! ## 4. The two-cell witness and its divisible counterpart -/

/-- The two-cell process: identity, then the uniform table, then the swap. -/
def twoCell : Nat → ChanceTable
  | 0 => sym2 1
  | 1 => sym2 0
  | _ => sym2 (-1)

theorem twoCell_stochastic (t : Nat) : Stochastic 2 (twoCell t) := by
  match t with
  | 0 => exact (sym2_stochastic_iff 1).2 ⟨by decide, by decide⟩
  | 1 => exact (sym2_stochastic_iff 0).2 ⟨by decide, by decide⟩
  | _ + 2 => exact (sym2_stochastic_iff (-1)).2 ⟨by decide, by decide⟩

/-- The middle table is `[[½,½],[½,½]]` and the last is the swap `[[0,1],[1,0]]`. -/
theorem twoCell_tables :
    (∀ i k, twoCell 1 i k = 1 / 2) ∧ (∀ i k, twoCell 2 i k = if i = k then 0 else 1) := by
  refine ⟨fun i k => ?_, fun i k => ?_⟩ <;> simp only [twoCell, sym2] <;> split <;> grind

/-- **No table at all**, stochastic or not, joins the uniform table to the swap. -/
theorem twoCell_no_join : ¬ ∃ K, Joins 2 K (twoCell 1) (twoCell 2) :=
  no_join_of_columns 2 _ _ 0 1 0 (by omega) (by omega) (by omega)
    (fun j _ => by simp [twoCell, sym2])
    (by simp [twoCell, sym2]; grind)

/-- **The two-cell process is indivisible**, though every one of its tables is stochastic. -/
theorem twoCell_indivisible : Indivisible 2 twoCell := by
  intro h
  obtain ⟨K, _, hK⟩ := h 1 2 (by omega)
  exact twoCell_no_join ⟨K, hK⟩

/-- The same failure read through the 2×2 criterion: `μ` jumps from `0` to `−1`. -/
theorem twoCell_ratio : ¬ ∃ c : Rat, -1 ≤ c ∧ c ≤ 1 ∧ (-1 : Rat) = c * 0 := by
  rintro ⟨c, _, _, h⟩
  grind

/-- `r^k`, by recursion. -/
def geom (r : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => r * geom r k

theorem geom_add (r : Rat) (s t : Nat) : geom r (s + t) = geom r t * geom r s := by
  induction t with
  | zero => simp [geom]
  | succ t ih => rw [← Nat.add_assoc, geom, geom, ih]; grind

private theorem unit_mul {a b : Rat} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -1 ≤ a * b ∧ a * b ≤ 1 := by
  have h1 : 0 ≤ (1 - a) * (1 + b) := Rat.mul_nonneg (by grind) (by grind)
  have h2 : 0 ≤ (1 + a) * (1 - b) := Rat.mul_nonneg (by grind) (by grind)
  have h3 : 0 ≤ (1 - a) * (1 - b) := Rat.mul_nonneg (by grind) (by grind)
  have h4 : 0 ≤ (1 + a) * (1 + b) := Rat.mul_nonneg (by grind) (by grind)
  constructor <;> grind

theorem geom_unit (r : Rat) (hr : -1 ≤ r ∧ r ≤ 1) (k : Nat) : -1 ≤ geom r k ∧ geom r k ≤ 1 := by
  induction k with
  | zero => simp only [geom]; constructor <;> decide
  | succ k ih => exact unit_mul hr ih

/-- The divisible counterpart: `k ↦ sym2 (r^k)`. -/
def geomProcess (r : Rat) (k : Nat) : ChanceTable := sym2 (geom r k)

theorem geomProcess_semigroup (r : Rat) : Semigroup 2 (geomProcess r) := by
  intro s t i k hi hk
  rw [geomProcess, geom_add, ← sym2_mul _ _ i k hi hk]
  rfl

/-- **The divisible counterpart is divisible** for every `−1 ≤ r ≤ 1`. -/
theorem geomProcess_divisible (r : Rat) (hr : -1 ≤ r ∧ r ≤ 1) : Divisible 2 (geomProcess r) :=
  Semigroup.divisible 2 _ (fun t => (sym2_stochastic_iff _).2 (geom_unit r hr t))
    (geomProcess_semigroup r)

/-! ## 5. Iterating one table gives a semigroup; the four-state cycle -/

theorem tmul_assoc (m : Nat) (A B C : ChanceTable) (i l : Nat) :
    tmul m (tmul m A B) C i l = tmul m A (tmul m B C) i l := by
  unfold tmul
  have lhs : sumTo m (fun k => sumTo m (fun j => A i j * B j k) * C k l) =
      sumTo m (fun k => sumTo m (fun j => A i j * B j k * C k l)) := by
    apply sumTo_congr; intro k _
    rw [Rat.mul_comm, ← sumTo_mul]
    apply sumTo_congr; intro j _; grind
  have rhs : sumTo m (fun j => A i j * sumTo m (fun k => B j k * C k l)) =
      sumTo m (fun j => sumTo m (fun k => A i j * B j k * C k l)) := by
    apply sumTo_congr; intro j _
    rw [← sumTo_mul]
    apply sumTo_congr; intro k _; grind
  rw [lhs, rhs, sumTo_comm]

/-- The identity table. -/
def idT : ChanceTable := fun i j => if i = j then 1 else 0

theorem tmul_id (m : Nat) (A : ChanceTable) (i k : Nat) (hk : k < m) : tmul m A idT i k = A i k := by
  unfold tmul
  rw [sumTo_single m k _ hk (fun j _ hne => by simp [idT, hne])]
  simp [idT]

theorem sumTo_nonneg (m : Nat) (f : Nat → Rat) (h : ∀ i, i < m → 0 ≤ f i) : 0 ≤ sumTo m f := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h m (by omega)
    simp only [sumTo]; grind

/-- **Stochastic after stochastic is stochastic.** -/
theorem tmul_stochastic (m : Nat) (K A : ChanceTable) (hK : Stochastic m K) (hA : Stochastic m A) :
    Stochastic m (tmul m K A) := by
  refine ⟨fun i k hi hk => sumTo_nonneg m _ (fun j hj =>
    Rat.mul_nonneg (hK.1 i j hi hj) (hA.1 j k hj hk)), fun k hk => ?_⟩
  unfold tmul
  rw [sumTo_comm]
  rw [← hA.2 k hk]
  apply sumTo_congr; intro j hj
  have : sumTo m (fun i => K i j * A j k) = sumTo m (fun i => A j k * K i j) :=
    sumTo_congr m _ _ (fun i _ => Rat.mul_comm _ _)
  rw [this, sumTo_mul, hK.2 j hj]; grind

theorem idT_stochastic (m : Nat) : Stochastic m idT := by
  refine ⟨fun i j _ _ => by unfold idT; split <;> decide, fun j hj => ?_⟩
  rw [sumTo_single m j _ hj (fun i _ hne => by simp [idT, hne])]
  simp [idT]

/-- `A` applied `k` times, starting from the identity. -/
def iter (m : Nat) (A : ChanceTable) : Nat → ChanceTable
  | 0 => idT
  | k + 1 => tmul m A (iter m A k)

/-- **One table, iterated, is a semigroup** (time-homogeneous Markov). -/
theorem iterate_semigroup (m : Nat) (A : ChanceTable) : Semigroup m (iter m A) := by
  intro s t
  induction t with
  | zero =>
    intro i k _ hk
    simp only [Nat.add_zero, iter]
    unfold tmul
    rw [sumTo_single m i _ (by omega) (fun j _ hne => by simp [idT, Ne.symm hne])]
    simp [idT]
  | succ t ih =>
    intro i k hi hk
    rw [← Nat.add_assoc, iter, iter, tmul_assoc]
    unfold tmul
    apply sumTo_congr; intro j hj
    rw [ih j k hj hk]; rfl

/-- The hidden step of the four-state cycle: `h ↦ h + 1 mod 4`. -/
def cycleStep : ChanceTable := fun i j => if i = (j + 1) % 4 then 1 else 0

theorem cycleStep_stochastic : Stochastic 4 cycleStep := by
  refine ⟨fun i j _ _ => by unfold cycleStep; split <;> decide, fun j hj => ?_⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The reading of a hidden state: labels `0, 0, 1, 1`. -/
def cycleLabel : ChanceTable := fun i h => if h / 2 = i then 1 else 0

/-- Preparing a label: uniform on the two hidden states that carry it. -/
def cyclePrep : ChanceTable := fun h j => if h / 2 = j ∧ h < 4 then 1 / 2 else 0

/-- The reading of the hidden cycle after `k` steps. -/
def cycleRead (k : Nat) : ChanceTable := tmul 4 cycleLabel (tmul 4 (iter 4 cycleStep k) cyclePrep)

/-- **The classical four-state cycle reproduces the two-cell tables** at times `0, 1, 2`. -/
theorem cycle_reproduces : ∀ k, k < 3 → TEq 2 (cycleRead k) (twoCell k) := by
  intro k hk i j hi hj
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl | rfl <;> rcases two_cases i hi with rfl | rfl <;>
    rcases two_cases j hj with rfl | rfl <;> decide +kernel

/-- The hidden cycle is divisible, while its reading is not. -/
theorem cycle_hidden_divisible : Divisible 4 (iter 4 cycleStep) := by
  refine Semigroup.divisible 4 _ (fun t => ?_) (iterate_semigroup 4 cycleStep)
  induction t with
  | zero => exact idT_stochastic 4
  | succ t ih => exact tmul_stochastic 4 _ _ cycleStep_stochastic ih

end Obelisk.Readings.Dynamics
