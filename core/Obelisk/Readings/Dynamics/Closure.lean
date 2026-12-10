import Obelisk.Readings.Dynamics.Lumpable

/-!
# Reading: exact reduction under an operation, its obstruction, and what a fusion rule does not force

Lean core only, over `ℚ`. Uses the tables of `Dynamics.Divisible` and the pooling of
`Dynamics.Lumpable`.

**1. Exact reduction.** A reduced description is a table `R` from `N` states to `B` readings with a
lift `J` back (`R J = 1`); `P = J R` is the reduction seen on the states. An operation `Φ` (any
table on the states) keeps the description exact when `P Φ = P Φ P`; the obstruction is
`Ω = P Φ (1 − P)`. Proved:
* `closes_iff_obstruction`: the reading closes under `Φ` (`R Φ = M R` for one table `M` on the
  readings) **iff** `R Φ = R Φ J R`; `obstruction_through_R`: that difference is the obstruction
  `Ω = P Φ (1 − P)` read through `R`; `closes_of_exact`: `P Φ = P Φ P` implies closing.
* `closes_pool_iff_lumpable`: for the pooling table of a partition, closing is Kemeny–Snell strong
  lumpability (`Dynamics.Lumpable`).
* `closes_word`: closing under each allowed operation gives closing under every composite of them,
  with the composite of the reading tables: **exact for every later response**.

**2. A fusion rule does not force memory** (a closed route, recorded in `OPEN.md`). The normalised
Ising fusion algebra as stochastic tables on four states: `G` the swap within the pairs `{0, 1}` and
`{2, 3}`, `D` sending each pair to the uniform mix of the other pair. Then `G² = 1`,
`G D = D G = D`, `D² = (1 + G)/2`, and `D` is not invertible (`ising_stochastic`), with `1, G, D`
independent (`ising_independent`). Each is one stochastic table, so a fresh resource per use
realises it and nothing is kept between uses; and the process `1, D, D²` is divisible, joined at
each step by `D` itself (`ising_divides`). The indivisible shadow of `Bridges.DefectShadow` came from
the signs of the defect, not from its fusion rule.

**4. Memory and indivisibility.** `indivisible_not_chain`: an indivisible process on `n` readings
is not the powers of any stochastic table on those `n` readings, so a classical model of it needs
more states than readings; `twoCell_memory`: the quarter-turn's shadow at full contrast is no
two-state chain, and four states realise it (`Dynamics.cycle_reproduces`). The finer count (three
against four, at contrast `1/√3`) is spectral and is not decided by indivisibility.

**3. The first memory threshold, attained.** Four preparations `±X, ±Z` at contrast `λ` read by the
two probes `X`, `Z` are the diamond with vertices `(±λ, 0), (0, ±λ)` in the square of response
means. A classical model with three states is a triangle in the square. `triangle_holds_diamond`:
the triangle `(−1, −1), (1, −1/3), (−1/3, 1)` lies in the square and contains the diamond at
`λ = 2/3`, each vertex of the diamond on an edge, with explicit weights. That no triangle in the
square contains the diamond for `λ > 2/3` (so four states are needed there) is the source's
argument and is not proved here.
-/

namespace Obelisk.Readings.Dynamics.Closure

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics

/-! ## 1. Exact reduction -/

/-- Associativity with two inner sizes. -/
theorem tmul_assoc2 (m₁ m₂ : Nat) (A B C : ChanceTable) (i l : Nat) :
    tmul m₂ (tmul m₁ A B) C i l = tmul m₁ A (tmul m₂ B C) i l := by
  unfold tmul
  have lhs : sumTo m₂ (fun k => sumTo m₁ (fun j => A i j * B j k) * C k l) =
      sumTo m₂ (fun k => sumTo m₁ (fun j => A i j * B j k * C k l)) := by
    apply sumTo_congr; intro k _
    rw [Rat.mul_comm, ← sumTo_mul]
    apply sumTo_congr; intro j _; grind
  have rhs : sumTo m₁ (fun j => A i j * sumTo m₂ (fun k => B j k * C k l)) =
      sumTo m₁ (fun j => sumTo m₂ (fun k => A i j * B j k * C k l)) := by
    apply sumTo_congr; intro j _
    rw [← sumTo_mul]
    apply sumTo_congr; intro k _; grind
  rw [lhs, rhs, sumTo_comm]

/-- Equality of `rows × cols` tables. -/
def Eq2 (rows cols : Nat) (A B : ChanceTable) : Prop := ∀ i k, i < rows → k < cols → A i k = B i k

/-- The reading `R` (`B × N`) closes under `Φ` (`N × N`): `R Φ = M R` for one `M` (`B × B`). -/
def ClosesUnder (B N : Nat) (R Φ : ChanceTable) : Prop :=
  ∃ M : ChanceTable, Eq2 B N (tmul N R Φ) (tmul B M R)

theorem tmul_congr_left (m : Nat) (A A' C : ChanceTable) (i l : Nat)
    (h : ∀ j, j < m → A i j = A' i j) : tmul m A C i l = tmul m A' C i l := by
  unfold tmul; exact sumTo_congr m _ _ (fun j hj => by rw [h j hj])

theorem tmul_congr_right (m : Nat) (A C C' : ChanceTable) (i l : Nat)
    (h : ∀ j, j < m → C j l = C' j l) : tmul m A C i l = tmul m A C' i l := by
  unfold tmul; exact sumTo_congr m _ _ (fun j hj => by rw [h j hj])

/-- `M · 1 = M` on `B` readings. -/
theorem tmul_idT_right (B : Nat) (M : ChanceTable) (i k : Nat) (hk : k < B) :
    tmul B M idT i k = M i k := by
  unfold tmul
  rw [sumTo_single B k _ hk (fun j _ hne => by simp [idT, hne])]
  simp [idT]

/-- **Closing is the vanishing of the obstruction read through `R`.** -/
theorem closes_iff_obstruction (B N : Nat) (R J Φ : ChanceTable) (hRJ : Eq2 B B (tmul N R J) idT) :
    ClosesUnder B N R Φ ↔ Eq2 B N (tmul N R Φ) (tmul B (tmul N (tmul N R Φ) J) R) := by
  constructor
  · rintro ⟨M, hM⟩ i k hi hk
    rw [hM i k hi hk]
    -- `R Φ J R = M R J R = M R`
    have e1 : ∀ j, j < B → tmul N (tmul N R Φ) J i j = M i j := by
      intro j hj
      have : tmul N (tmul N R Φ) J i j = tmul N (tmul B M R) J i j :=
        tmul_congr_left N _ _ _ i j (fun l hl => hM i l hi hl)
      rw [this, tmul_assoc2, tmul_congr_right B M _ idT i j (fun l hl => hRJ l j hl hj),
        tmul_idT_right B M i j hj]
    exact (tmul_congr_left B _ _ R i k (fun j hj => e1 j hj)).symm
  · intro h
    exact ⟨tmul N (tmul N R Φ) J, h⟩

/-- `1 · M = M` on `B` readings. -/
theorem tmul_idT_left (B : Nat) (M : ChanceTable) (i k : Nat) (hi : i < B) :
    tmul B idT M i k = M i k := by
  unfold tmul
  rw [sumTo_single B i _ hi (fun j _ hne => by simp [idT, Ne.symm hne])]
  simp [idT]

/-- `R P = R`. -/
theorem R_P (B N : Nat) (R J : ChanceTable) (hRJ : Eq2 B B (tmul N R J) idT) (i k : Nat)
    (hi : i < B) : tmul N R (tmul B J R) i k = R i k := by
  rw [← tmul_assoc2, tmul_congr_left B _ idT R i k (fun j hj => hRJ i j hi hj),
    tmul_idT_left B R i k hi]

/-- **The obstruction `Ω = P Φ (1 − P)` read through `R`** is `R Φ − R Φ J R`: `R (P Φ) = R Φ` and
`R (P Φ P) = (R Φ J) R`. -/
theorem obstruction_through_R (B N : Nat) (R J Φ : ChanceTable) (hRJ : Eq2 B B (tmul N R J) idT)
    (i k : Nat) (hi : i < B) :
    tmul N R (tmul N (tmul B J R) Φ) i k = tmul N R Φ i k ∧
    tmul N R (tmul N (tmul N (tmul B J R) Φ) (tmul B J R)) i k =
      tmul B (tmul N (tmul N R Φ) J) R i k := by
  constructor
  · rw [← tmul_assoc2]
    exact tmul_congr_left N _ R Φ i k (fun j _ => R_P B N R J hRJ i j hi)
  · rw [← tmul_assoc2]
    have e : ∀ j, j < N → tmul N R (tmul N (tmul B J R) Φ) i j = tmul N R Φ i j := fun j _ => by
      rw [← tmul_assoc2]; exact tmul_congr_left N _ R Φ i j (fun l _ => R_P B N R J hRJ i l hi)
    rw [tmul_congr_left N _ (tmul N R Φ) (tmul B J R) i k e, ← tmul_assoc2]

/-- **Exact (`P Φ = P Φ P`) implies closing.** -/
theorem closes_of_exact (B N : Nat) (R J Φ : ChanceTable) (hRJ : Eq2 B B (tmul N R J) idT)
    (h : Eq2 N N (tmul N (tmul B J R) Φ) (tmul N (tmul N (tmul B J R) Φ) (tmul B J R))) :
    ClosesUnder B N R Φ := by
  rw [closes_iff_obstruction B N R J Φ hRJ]
  intro i k hi hk
  obtain ⟨e1, e2⟩ := obstruction_through_R B N R J Φ hRJ i k hi
  rw [← e1, ← e2]
  exact tmul_congr_right N R _ _ i k (fun j hj => h j k hj hk)

/-! ## Closing under every composite -/

/-- **Closing passes to composites**: `R Φ = M R` and `R Ψ = M' R` give `R (Φ Ψ) = (M M') R`. -/
theorem closes_mul (B N : Nat) (R Φ Ψ : ChanceTable) (hΦ : ClosesUnder B N R Φ)
    (hΨ : ClosesUnder B N R Ψ) : ClosesUnder B N R (tmul N Φ Ψ) := by
  obtain ⟨M, hM⟩ := hΦ
  obtain ⟨M', hM'⟩ := hΨ
  refine ⟨tmul B M M', fun i k hi hk => ?_⟩
  rw [← tmul_assoc2, tmul_congr_left N _ (tmul B M R) Ψ i k (fun j hj => hM i j hi hj),
    tmul_assoc2, tmul_congr_right B M _ (tmul B M' R) i k (fun j hj => hM' j k hj hk),
    ← tmul_assoc2]

/-- The composite of a word of operations (the first applied last). -/
def word (N : Nat) : List ChanceTable → ChanceTable
  | [] => idT
  | Φ :: w => tmul N Φ (word N w)

/-- **Exact for every later response**: if the reading closes under each allowed operation, it
closes under every word in them. -/
theorem closes_word (B N : Nat) (R : ChanceTable)
    (w : List ChanceTable) (hw : ∀ Φ, Φ ∈ w → ClosesUnder B N R Φ) :
    ClosesUnder B N R (word N w) := by
  induction w with
  | nil =>
    refine ⟨idT, fun i k hi hk => ?_⟩
    rw [tmul_idT_left B R i k hi]
    simp only [word]
    unfold tmul
    rw [sumTo_single N k _ hk (fun j _ hne => by simp [idT, hne])]
    simp [idT]
  | cons Φ w ih =>
    exact closes_mul B N R Φ (word N w) (hw Φ (by simp)) (ih (fun Ψ h => hw Ψ (by simp [h])))

/-! ## The pooling of a partition: closing is lumpability -/

/-- The pooling table of a partition `q`: reading `b` collects the states with `q j = b`. -/
def poolT (q : Nat → Nat) : ChanceTable := fun b j => if q j = b then 1 else 0

theorem pool_mul (N : Nat) (q : Nat → Nat) (K : ChanceTable) (b k : Nat) :
    tmul N (poolT q) K b k = blockMass N q K b k := by
  unfold tmul blockMass poolT
  apply sumTo_congr; intro i _; split <;> grind

theorem mul_pool (B : Nat) (q : Nat → Nat) (M : ChanceTable) (b k : Nat) (hk : q k < B) :
    tmul B M (poolT q) b k = M b (q k) := by
  unfold tmul poolT
  rw [sumTo_single B (q k) _ hk (fun c _ hne => by simp [Ne.symm hne])]
  simp

/-- **For the pooling of a partition, closing is Kemeny–Snell strong lumpability.** -/
theorem closes_pool_iff_lumpable (B N : Nat) (q : Nat → Nat) (K : ChanceTable)
    (hq : ∀ j, j < N → q j < B) : ClosesUnder B N (poolT q) K ↔ Lumpable N q K := by
  classical
  constructor
  · rintro ⟨M, hM⟩ b j j' hj hj' hqq
    by_cases hb : b < B
    · have e1 := hM b j hb hj
      have e2 := hM b j' hb hj'
      rw [pool_mul, mul_pool B q M b j (hq j hj)] at e1
      rw [pool_mul, mul_pool B q M b j' (hq j' hj')] at e2
      rw [e1, e2, hqq]
    · have z : ∀ k, blockMass N q K b k = 0 := by
        intro k; unfold blockMass
        exact sumTo_zero N _ (fun i hi => by
          have := hq i hi
          have hne : q i ≠ b := by omega
          simp [hne])
      rw [z j, z j']
  · intro hL
    let M : ChanceTable := fun b c =>
      if h : ∃ j, j < N ∧ q j = c then blockMass N q K b (Classical.choose h) else 0
    refine ⟨M, fun b k hb hk => ?_⟩
    rw [pool_mul, mul_pool B q M b k (hq k hk)]
    have h : ∃ j', j' < N ∧ q j' = q k := ⟨k, hk, rfl⟩
    have hs := Classical.choose_spec h
    show blockMass N q K b k =
      (if h : ∃ j', j' < N ∧ q j' = q k then blockMass N q K b (Classical.choose h) else 0)
    rw [dif_pos h]
    exact (hL b _ k hs.1 hk hs.2).symm

/-! ## 2. The Ising fusion algebra as stochastic tables: a fusion rule does not force memory -/

/-- The swap within the pairs `{0, 1}` and `{2, 3}`. -/
def isingG : ChanceTable := fun i j => if i < 4 ∧ j < 4 ∧ i / 2 = j / 2 ∧ i ≠ j then 1 else 0

/-- Each pair to the uniform mix of the other pair. -/
def isingD : ChanceTable := fun i j => if i < 4 ∧ j < 4 ∧ i / 2 ≠ j / 2 then 1/2 else 0

/-- `(1 + G)/2`. -/
def isingHalf : ChanceTable := fun i j => (idT i j + isingG i j) / 2

/-- Entrywise check on `4 × 4`. -/
def check4 (A B : ChanceTable) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun k => A i k == B i k

theorem check4_sound (A B : ChanceTable) (h : check4 A B = true) : TEq 4 A B := by
  intro i k hi hk
  unfold check4 at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h1
  exact beq_iff_eq.1 (h1 k (List.mem_range.2 hk))

/-- **The normalised Ising fusion algebra in stochastic tables**: `G² = 1`, `G D = D G = D`,
`D² = (1 + G)/2`. -/
theorem ising_stochastic :
    TEq 4 (tmul 4 isingG isingG) idT ∧ TEq 4 (tmul 4 isingG isingD) isingD ∧
    TEq 4 (tmul 4 isingD isingG) isingD ∧ TEq 4 (tmul 4 isingD isingD) isingHalf :=
  ⟨check4_sound _ _ (by decide +kernel), check4_sound _ _ (by decide +kernel),
   check4_sound _ _ (by decide +kernel), check4_sound _ _ (by decide +kernel)⟩

theorem isingD_stochastic : Stochastic 4 isingD := by
  refine ⟨?_, ?_⟩
  · have h : ∀ i, i < 4 → ∀ j, j < 4 → 0 ≤ isingD i j := by decide +kernel
    exact fun i j hi hj => h i hi j hj
  · have h : ∀ j, j < 4 → sumTo 4 (fun i => isingD i j) = 1 := by decide +kernel
    exact h

/-- `D` is not invertible: it sends `(1, −1, 0, 0)` to zero. -/
theorem isingD_kernel : ∀ i, i < 4 → sumTo 4 (fun j => isingD i j * (if j = 0 then 1 else if j = 1 then -1 else 0)) = 0 := by
  decide +kernel

/-- `1, G, D` are linearly independent: entries `(0,0)`, `(1,0)`, `(2,0)` separate them. -/
theorem ising_independent (x y z : Rat)
    (h : ∀ i j, i < 4 → j < 4 → x * idT i j + y * isingG i j + z * isingD i j = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h00 := h 0 0 (by omega) (by omega)
  have h10 := h 1 0 (by omega) (by omega)
  have h20 := h 2 0 (by omega) (by omega)
  simp [idT, isingG, isingD] at h00 h10 h20
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- **The process `1, D, D²` is divisible**: `D` joins `D` to `D²`. -/
theorem ising_divides : DividesFrom 4 isingD (tmul 4 isingD isingD) :=
  ⟨isingD, isingD_stochastic, fun _ _ _ _ => rfl⟩

/-! ## 3. The first memory threshold, attained at `λ = 2/3` -/

/-- A point `(x, y)` as the weights `w₁, w₂, w₃` of three points. -/
def combo (w₁ w₂ w₃ : Rat) (P₁ P₂ P₃ : Rat × Rat) : Rat × Rat :=
  (w₁ * P₁.1 + w₂ * P₂.1 + w₃ * P₃.1, w₁ * P₁.2 + w₂ * P₂.2 + w₃ * P₃.2)

/-- The attaining triangle. -/
def tri : (Rat × Rat) × (Rat × Rat) × (Rat × Rat) := ((-1, -1), (1, -1/3), (-1/3, 1))

/-- **Three classical states carry the diamond at `λ = 2/3`.** The triangle's vertices lie in the
square `[−1, 1]²`, and each vertex of the diamond `(±2/3, 0), (0, ±2/3)` is a convex combination
of them, with the weights given. -/
theorem triangle_holds_diamond :
    combo 0 (3/4) (1/4) tri.1 tri.2.1 tri.2.2 = (2/3, 0) ∧
    combo (1/2) 0 (1/2) tri.1 tri.2.1 tri.2.2 = (-2/3, 0) ∧
    combo 0 (1/4) (3/4) tri.1 tri.2.1 tri.2.2 = (0, 2/3) ∧
    combo (1/2) (1/2) 0 tri.1 tri.2.1 tri.2.2 = (0, -2/3) := by
  decide +kernel

/-! ## 4. Memory and indivisibility -/

theorem divides_congr_n (n : Nat) (A A' B B' : ChanceTable) (hA : TEq n A A') (hB : TEq n B B') :
    DividesFrom n A B → DividesFrom n A' B' := by
  rintro ⟨K, hK, hJ⟩
  refine ⟨K, hK, fun i k hi hk => ?_⟩
  rw [← hB i k hi hk, hJ i k hi hk]
  exact tmul_congr_right n K _ _ i k (fun j hj => hA j k hj hk)

theorem iter_stochastic (n : Nat) (P : ChanceTable) (hP : Stochastic n P) (k : Nat) :
    Stochastic n (iter n P k) := by
  induction k with
  | zero => exact idT_stochastic n
  | succ k ih => exact tmul_stochastic n _ _ hP ih

/-- **An indivisible process on `n` readings is not an `n`-state chain read directly**: no stochastic
`P` on the `n` readings has `Γ k = P^k` for every `k`. So any classical model of it needs more
states than readings; the exact number is not decided by indivisibility (`OPEN.md`: the quarter-turn
needs four states above contrast `1/√3`, by the spectral bound). -/
theorem indivisible_not_chain (n : Nat) (Γ : Nat → ChanceTable) (h : Indivisible n Γ) :
    ¬ ∃ P, Stochastic n P ∧ ∀ k, TEq n (Γ k) (iter n P k) := by
  rintro ⟨P, hP, hΓ⟩
  apply h
  intro s t hst
  have hd := Semigroup.divisible n (iter n P) (iter_stochastic n P hP) (iterate_semigroup n P) s t hst
  exact divides_congr_n n _ _ _ _ (fun i k hi hk => (hΓ s i k hi hk).symm)
    (fun i k hi hk => (hΓ t i k hi hk).symm) hd

/-- **The quarter-turn's shadow at full contrast** (`Dynamics.twoCell`, the rotation sampled at
`0`, `⅛`, `¼` turn) is no two-state chain, and is the reading of the four-state cycle
(`Dynamics.cycle_reproduces`). -/
theorem twoCell_memory : ¬ ∃ P, Stochastic 2 P ∧ ∀ k, TEq 2 (twoCell k) (iter 2 P k) :=
  indivisible_not_chain 2 twoCell twoCell_indivisible

end Obelisk.Readings.Dynamics.Closure
