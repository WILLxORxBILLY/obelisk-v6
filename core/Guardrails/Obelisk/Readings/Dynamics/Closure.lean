import Obelisk.Readings.Dynamics.Closure

/-! # Guard entries for `Obelisk.Readings.Dynamics.Closure`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Closure — `core/Obelisk/Readings/Dynamics/Closure.lean` -/

/--
info: 'Obelisk.Readings.Dynamics.Closure.tmul_assoc2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.tmul_assoc2

/--
info: Obelisk.Readings.Dynamics.Closure.tmul_assoc2 (m₁ m₂ : Nat) (A B C : Obelisk.Readings.Dynamics.ChanceTable)
  (i l : Nat) :
  Obelisk.Readings.Dynamics.tmul m₂ (Obelisk.Readings.Dynamics.tmul m₁ A B) C i l =
    Obelisk.Readings.Dynamics.tmul m₁ A (Obelisk.Readings.Dynamics.tmul m₂ B C) i l
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.tmul_assoc2

/--
info: def Obelisk.Readings.Dynamics.Closure.Eq2 : Nat →
  Nat → Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (rows cols : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable) =>
  ∀ (i k : Nat), i < rows → k < cols → A i k = B i k
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.Eq2

/--
info: def Obelisk.Readings.Dynamics.Closure.ClosesUnder : Nat →
  Nat → Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (B N : Nat) (R Φ : Obelisk.Readings.Dynamics.ChanceTable) =>
  ∃ (M : Obelisk.Readings.Dynamics.ChanceTable),
    Obelisk.Readings.Dynamics.Closure.Eq2 B N (Obelisk.Readings.Dynamics.tmul N R Φ)
      (Obelisk.Readings.Dynamics.tmul B M R)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.ClosesUnder

/--
info: 'Obelisk.Readings.Dynamics.Closure.tmul_congr_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.tmul_congr_left

/--
info: Obelisk.Readings.Dynamics.Closure.tmul_congr_left (m : Nat) (A A' C : Obelisk.Readings.Dynamics.ChanceTable) (i l : Nat)
  (h : ∀ (j : Nat), j < m → A i j = A' i j) :
  Obelisk.Readings.Dynamics.tmul m A C i l = Obelisk.Readings.Dynamics.tmul m A' C i l
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.tmul_congr_left

/--
info: 'Obelisk.Readings.Dynamics.Closure.tmul_congr_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.tmul_congr_right

/--
info: Obelisk.Readings.Dynamics.Closure.tmul_congr_right (m : Nat) (A C C' : Obelisk.Readings.Dynamics.ChanceTable)
  (i l : Nat) (h : ∀ (j : Nat), j < m → C j l = C' j l) :
  Obelisk.Readings.Dynamics.tmul m A C i l = Obelisk.Readings.Dynamics.tmul m A C' i l
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.tmul_congr_right

/--
info: 'Obelisk.Readings.Dynamics.Closure.tmul_idT_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.tmul_idT_right

/--
info: Obelisk.Readings.Dynamics.Closure.tmul_idT_right (B : Nat) (M : Obelisk.Readings.Dynamics.ChanceTable) (i k : Nat)
  (hk : k < B) : Obelisk.Readings.Dynamics.tmul B M Obelisk.Readings.Dynamics.idT i k = M i k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.tmul_idT_right

/--
info: 'Obelisk.Readings.Dynamics.Closure.closes_iff_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.closes_iff_obstruction

/--
info: Obelisk.Readings.Dynamics.Closure.closes_iff_obstruction (B N : Nat) (R J Φ : Obelisk.Readings.Dynamics.ChanceTable)
  (hRJ :
    Obelisk.Readings.Dynamics.Closure.Eq2 B B (Obelisk.Readings.Dynamics.tmul N R J) Obelisk.Readings.Dynamics.idT) :
  Obelisk.Readings.Dynamics.Closure.ClosesUnder B N R Φ ↔
    Obelisk.Readings.Dynamics.Closure.Eq2 B N (Obelisk.Readings.Dynamics.tmul N R Φ)
      (Obelisk.Readings.Dynamics.tmul B (Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.tmul N R Φ) J) R)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.closes_iff_obstruction

/--
info: 'Obelisk.Readings.Dynamics.Closure.tmul_idT_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.tmul_idT_left

/--
info: Obelisk.Readings.Dynamics.Closure.tmul_idT_left (B : Nat) (M : Obelisk.Readings.Dynamics.ChanceTable) (i k : Nat)
  (hi : i < B) : Obelisk.Readings.Dynamics.tmul B Obelisk.Readings.Dynamics.idT M i k = M i k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.tmul_idT_left

/--
info: 'Obelisk.Readings.Dynamics.Closure.R_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.R_P

/--
info: Obelisk.Readings.Dynamics.Closure.R_P (B N : Nat) (R J : Obelisk.Readings.Dynamics.ChanceTable)
  (hRJ : Obelisk.Readings.Dynamics.Closure.Eq2 B B (Obelisk.Readings.Dynamics.tmul N R J) Obelisk.Readings.Dynamics.idT)
  (i k : Nat) (hi : i < B) : Obelisk.Readings.Dynamics.tmul N R (Obelisk.Readings.Dynamics.tmul B J R) i k = R i k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.R_P

/--
info: 'Obelisk.Readings.Dynamics.Closure.obstruction_through_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.obstruction_through_R

/--
info: Obelisk.Readings.Dynamics.Closure.obstruction_through_R (B N : Nat) (R J Φ : Obelisk.Readings.Dynamics.ChanceTable)
  (hRJ : Obelisk.Readings.Dynamics.Closure.Eq2 B B (Obelisk.Readings.Dynamics.tmul N R J) Obelisk.Readings.Dynamics.idT)
  (i k : Nat) (hi : i < B) :
  Obelisk.Readings.Dynamics.tmul N R (Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.tmul B J R) Φ) i k =
      Obelisk.Readings.Dynamics.tmul N R Φ i k ∧
    Obelisk.Readings.Dynamics.tmul N R
        (Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.tmul B J R) Φ)
          (Obelisk.Readings.Dynamics.tmul B J R))
        i k =
      Obelisk.Readings.Dynamics.tmul B (Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.tmul N R Φ) J) R i k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.obstruction_through_R

/--
info: 'Obelisk.Readings.Dynamics.Closure.closes_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.closes_of_exact

/--
info: Obelisk.Readings.Dynamics.Closure.closes_of_exact (B N : Nat) (R J Φ : Obelisk.Readings.Dynamics.ChanceTable)
  (hRJ : Obelisk.Readings.Dynamics.Closure.Eq2 B B (Obelisk.Readings.Dynamics.tmul N R J) Obelisk.Readings.Dynamics.idT)
  (h :
    Obelisk.Readings.Dynamics.Closure.Eq2 N N
      (Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.tmul B J R) Φ)
      (Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.tmul B J R) Φ)
        (Obelisk.Readings.Dynamics.tmul B J R))) :
  Obelisk.Readings.Dynamics.Closure.ClosesUnder B N R Φ
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.closes_of_exact

/--
info: 'Obelisk.Readings.Dynamics.Closure.closes_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.closes_mul

/--
info: Obelisk.Readings.Dynamics.Closure.closes_mul (B N : Nat) (R Φ Ψ : Obelisk.Readings.Dynamics.ChanceTable)
  (hΦ : Obelisk.Readings.Dynamics.Closure.ClosesUnder B N R Φ)
  (hΨ : Obelisk.Readings.Dynamics.Closure.ClosesUnder B N R Ψ) :
  Obelisk.Readings.Dynamics.Closure.ClosesUnder B N R (Obelisk.Readings.Dynamics.tmul N Φ Ψ)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.closes_mul

/--
info: def Obelisk.Readings.Dynamics.Closure.word : Nat →
  List Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N : Nat) (x : List Obelisk.Readings.Dynamics.ChanceTable) =>
  List.brecOn x (Obelisk.Readings.Dynamics.Closure.word._f N)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.word

/--
info: 'Obelisk.Readings.Dynamics.Closure.closes_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.closes_word

/--
info: Obelisk.Readings.Dynamics.Closure.closes_word (B N : Nat) (R : Obelisk.Readings.Dynamics.ChanceTable)
  (w : List Obelisk.Readings.Dynamics.ChanceTable)
  (hw : ∀ (Φ : Obelisk.Readings.Dynamics.ChanceTable), Φ ∈ w → Obelisk.Readings.Dynamics.Closure.ClosesUnder B N R Φ) :
  Obelisk.Readings.Dynamics.Closure.ClosesUnder B N R (Obelisk.Readings.Dynamics.Closure.word N w)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.closes_word

/--
info: def Obelisk.Readings.Dynamics.Closure.poolT : (Nat → Nat) → Obelisk.Readings.Dynamics.ChanceTable :=
fun (q : Nat → Nat) (b j : Nat) => if q j = b then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.poolT

/--
info: 'Obelisk.Readings.Dynamics.Closure.pool_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.pool_mul

/--
info: Obelisk.Readings.Dynamics.Closure.pool_mul (N : Nat) (q : Nat → Nat) (K : Obelisk.Readings.Dynamics.ChanceTable)
  (b k : Nat) :
  Obelisk.Readings.Dynamics.tmul N (Obelisk.Readings.Dynamics.Closure.poolT q) K b k =
    Obelisk.Readings.Dynamics.blockMass N q K b k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.pool_mul

/--
info: 'Obelisk.Readings.Dynamics.Closure.mul_pool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.mul_pool

/--
info: Obelisk.Readings.Dynamics.Closure.mul_pool (B : Nat) (q : Nat → Nat) (M : Obelisk.Readings.Dynamics.ChanceTable)
  (b k : Nat) (hk : q k < B) :
  Obelisk.Readings.Dynamics.tmul B M (Obelisk.Readings.Dynamics.Closure.poolT q) b k = M b (q k)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.mul_pool

/--
info: 'Obelisk.Readings.Dynamics.Closure.closes_pool_iff_lumpable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.closes_pool_iff_lumpable

/--
info: Obelisk.Readings.Dynamics.Closure.closes_pool_iff_lumpable (B N : Nat) (q : Nat → Nat)
  (K : Obelisk.Readings.Dynamics.ChanceTable) (hq : ∀ (j : Nat), j < N → q j < B) :
  Obelisk.Readings.Dynamics.Closure.ClosesUnder B N (Obelisk.Readings.Dynamics.Closure.poolT q) K ↔
    Obelisk.Readings.Dynamics.Lumpable N q K
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.closes_pool_iff_lumpable

/--
info: def Obelisk.Readings.Dynamics.Closure.isingG : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) => if i < 4 ∧ j < 4 ∧ i / 2 = j / 2 ∧ i ≠ j then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.isingG

/--
info: def Obelisk.Readings.Dynamics.Closure.isingD : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) => if i < 4 ∧ j < 4 ∧ i / 2 ≠ j / 2 then 1 / 2 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.isingD

/--
info: def Obelisk.Readings.Dynamics.Closure.isingHalf : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) => (Obelisk.Readings.Dynamics.idT i j + Obelisk.Readings.Dynamics.Closure.isingG i j) / 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.isingHalf

/--
info: def Obelisk.Readings.Dynamics.Closure.check4 : Obelisk.Readings.Dynamics.ChanceTable →
  Obelisk.Readings.Dynamics.ChanceTable → Bool :=
fun (A B : Obelisk.Readings.Dynamics.ChanceTable) =>
  (List.range 4).all fun (i : Nat) => (List.range 4).all fun (k : Nat) => A i k == B i k
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.check4

/--
info: 'Obelisk.Readings.Dynamics.Closure.check4_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.check4_sound

/--
info: Obelisk.Readings.Dynamics.Closure.check4_sound (A B : Obelisk.Readings.Dynamics.ChanceTable)
  (h : Obelisk.Readings.Dynamics.Closure.check4 A B = true) : Obelisk.Readings.Dynamics.TEq 4 A B
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.check4_sound

/--
info: 'Obelisk.Readings.Dynamics.Closure.ising_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.ising_stochastic

/--
info: Obelisk.Readings.Dynamics.Closure.ising_stochastic :
  Obelisk.Readings.Dynamics.TEq 4
      (Obelisk.Readings.Dynamics.tmul 4 Obelisk.Readings.Dynamics.Closure.isingG
        Obelisk.Readings.Dynamics.Closure.isingG)
      Obelisk.Readings.Dynamics.idT ∧
    Obelisk.Readings.Dynamics.TEq 4
        (Obelisk.Readings.Dynamics.tmul 4 Obelisk.Readings.Dynamics.Closure.isingG
          Obelisk.Readings.Dynamics.Closure.isingD)
        Obelisk.Readings.Dynamics.Closure.isingD ∧
      Obelisk.Readings.Dynamics.TEq 4
          (Obelisk.Readings.Dynamics.tmul 4 Obelisk.Readings.Dynamics.Closure.isingD
            Obelisk.Readings.Dynamics.Closure.isingG)
          Obelisk.Readings.Dynamics.Closure.isingD ∧
        Obelisk.Readings.Dynamics.TEq 4
          (Obelisk.Readings.Dynamics.tmul 4 Obelisk.Readings.Dynamics.Closure.isingD
            Obelisk.Readings.Dynamics.Closure.isingD)
          Obelisk.Readings.Dynamics.Closure.isingHalf
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.ising_stochastic

/--
info: 'Obelisk.Readings.Dynamics.Closure.isingD_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.isingD_stochastic

/--
info: Obelisk.Readings.Dynamics.Closure.isingD_stochastic :
  Obelisk.Readings.Dynamics.Stochastic 4 Obelisk.Readings.Dynamics.Closure.isingD
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.isingD_stochastic

/--
info: 'Obelisk.Readings.Dynamics.Closure.isingD_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.isingD_kernel

/--
info: Obelisk.Readings.Dynamics.Closure.isingD_kernel (i : Nat) :
  i < 4 →
    (Obelisk.sumTo 4 fun (j : Nat) =>
        Obelisk.Readings.Dynamics.Closure.isingD i j * if j = 0 then 1 else if j = 1 then -1 else 0) =
      0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.isingD_kernel

/--
info: 'Obelisk.Readings.Dynamics.Closure.ising_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.ising_independent

/--
info: Obelisk.Readings.Dynamics.Closure.ising_independent (x y z : Rat)
  (h :
    ∀ (i j : Nat),
      i < 4 →
        j < 4 →
          x * Obelisk.Readings.Dynamics.idT i j + y * Obelisk.Readings.Dynamics.Closure.isingG i j +
              z * Obelisk.Readings.Dynamics.Closure.isingD i j =
            0) :
  x = 0 ∧ y = 0 ∧ z = 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.ising_independent

/--
info: 'Obelisk.Readings.Dynamics.Closure.ising_divides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.ising_divides

/--
info: Obelisk.Readings.Dynamics.Closure.ising_divides :
  Obelisk.Readings.Dynamics.DividesFrom 4 Obelisk.Readings.Dynamics.Closure.isingD
    (Obelisk.Readings.Dynamics.tmul 4 Obelisk.Readings.Dynamics.Closure.isingD Obelisk.Readings.Dynamics.Closure.isingD)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.ising_divides

/--
info: def Obelisk.Readings.Dynamics.Closure.combo : Rat → Rat → Rat → Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat :=
fun (w₁ w₂ w₃ : Rat) (P₁ P₂ P₃ : Rat × Rat) =>
  (w₁ * P₁.fst + w₂ * P₂.fst + w₃ * P₃.fst, w₁ * P₁.snd + w₂ * P₂.snd + w₃ * P₃.snd)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.combo

/--
info: def Obelisk.Readings.Dynamics.Closure.tri : (Rat × Rat) × (Rat × Rat) × Rat × Rat :=
((-1, -1), (1, -1 / 3), -1 / 3, 1)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closure.tri

/--
info: 'Obelisk.Readings.Dynamics.Closure.triangle_holds_diamond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.triangle_holds_diamond

/--
info: Obelisk.Readings.Dynamics.Closure.triangle_holds_diamond :
  Obelisk.Readings.Dynamics.Closure.combo 0 (3 / 4) (1 / 4) Obelisk.Readings.Dynamics.Closure.tri.fst
        Obelisk.Readings.Dynamics.Closure.tri.snd.fst Obelisk.Readings.Dynamics.Closure.tri.snd.snd =
      (2 / 3, 0) ∧
    Obelisk.Readings.Dynamics.Closure.combo (1 / 2) 0 (1 / 2) Obelisk.Readings.Dynamics.Closure.tri.fst
          Obelisk.Readings.Dynamics.Closure.tri.snd.fst Obelisk.Readings.Dynamics.Closure.tri.snd.snd =
        (-2 / 3, 0) ∧
      Obelisk.Readings.Dynamics.Closure.combo 0 (1 / 4) (3 / 4) Obelisk.Readings.Dynamics.Closure.tri.fst
            Obelisk.Readings.Dynamics.Closure.tri.snd.fst Obelisk.Readings.Dynamics.Closure.tri.snd.snd =
          (0, 2 / 3) ∧
        Obelisk.Readings.Dynamics.Closure.combo (1 / 2) (1 / 2) 0 Obelisk.Readings.Dynamics.Closure.tri.fst
            Obelisk.Readings.Dynamics.Closure.tri.snd.fst Obelisk.Readings.Dynamics.Closure.tri.snd.snd =
          (0, -2 / 3)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.triangle_holds_diamond

/--
info: 'Obelisk.Readings.Dynamics.Closure.divides_congr_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.divides_congr_n

/--
info: Obelisk.Readings.Dynamics.Closure.divides_congr_n (n : Nat) (A A' B B' : Obelisk.Readings.Dynamics.ChanceTable)
  (hA : Obelisk.Readings.Dynamics.TEq n A A') (hB : Obelisk.Readings.Dynamics.TEq n B B') :
  Obelisk.Readings.Dynamics.DividesFrom n A B → Obelisk.Readings.Dynamics.DividesFrom n A' B'
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.divides_congr_n

/--
info: 'Obelisk.Readings.Dynamics.Closure.iter_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.iter_stochastic

/--
info: Obelisk.Readings.Dynamics.Closure.iter_stochastic (n : Nat) (P : Obelisk.Readings.Dynamics.ChanceTable)
  (hP : Obelisk.Readings.Dynamics.Stochastic n P) (k : Nat) :
  Obelisk.Readings.Dynamics.Stochastic n (Obelisk.Readings.Dynamics.iter n P k)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.iter_stochastic

/--
info: 'Obelisk.Readings.Dynamics.Closure.indivisible_not_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.indivisible_not_chain

/--
info: Obelisk.Readings.Dynamics.Closure.indivisible_not_chain (n : Nat) (Γ : Nat → Obelisk.Readings.Dynamics.ChanceTable)
  (h : Obelisk.Readings.Dynamics.Indivisible n Γ) :
  ¬∃ (P : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Stochastic n P ∧
        ∀ (k : Nat), Obelisk.Readings.Dynamics.TEq n (Γ k) (Obelisk.Readings.Dynamics.iter n P k)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.indivisible_not_chain

/--
info: 'Obelisk.Readings.Dynamics.Closure.twoCell_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Closure.twoCell_memory

/--
info: Obelisk.Readings.Dynamics.Closure.twoCell_memory :
  ¬∃ (P : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Stochastic 2 P ∧
        ∀ (k : Nat),
          Obelisk.Readings.Dynamics.TEq 2 (Obelisk.Readings.Dynamics.twoCell k) (Obelisk.Readings.Dynamics.iter 2 P k)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Closure.twoCell_memory
