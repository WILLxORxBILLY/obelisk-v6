import ObeliskV6.Analysis.Junction.CentralRank

/-! # Guard entries for `ObeliskV6.Analysis.Junction.CentralRank`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Junction.CentralRank — `ObeliskV6/Analysis/Junction/CentralRank.lean` -/

/--
info: 'Obelisk.Junction.full_covariance_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Junction.full_covariance_fails

/--
info: Obelisk.Junction.full_covariance_fails.{u_1, u_2} {V : Type u_1} {K : Type u_2} [AddCommGroup V] [AddCommGroup K]
  (q : V →+ K) (a b c : V) (habc : a + b = c) (P : K) (ha : (q : V → K) a = P) (hb : (q : V → K) b = P)
  (hc : (q : V → K) c = P) : P = 0
-/
#guard_msgs in
#check Obelisk.Junction.full_covariance_fails

/--
info: def Obelisk.Junction.one' : {n : ℕ} → Fin (n + 2) → ZMod 2 :=
fun {n : ℕ} (x : Fin (n + 2)) => 1
-/
#guard_msgs in
#print Obelisk.Junction.one'

/--
info: def Obelisk.Junction.pair : {n : ℕ} → Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → ZMod 2 :=
fun {n : ℕ} (i j : Fin (n + 2)) => Pi.single i 1 + Pi.single j 1
-/
#guard_msgs in
#print Obelisk.Junction.pair

/--
info: def Obelisk.Junction.KeepsPair : {n : ℕ} → Equiv.Perm (Fin (n + 2)) → Prop :=
fun {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) =>
  ∀ (i : Fin (n + 2)), i = 0 ∨ i = 1 ↔ (σ : Fin (n + 2) → Fin (n + 2)) i = 0 ∨ (σ : Fin (n + 2) → Fin (n + 2)) i = 1
-/
#guard_msgs in
#print Obelisk.Junction.KeepsPair

/--
info: def Obelisk.Junction.PairInvariant : {n : ℕ} → Submodule (ZMod 2) (Fin (n + 2) → ZMod 2) → Prop :=
fun {n : ℕ} (W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)) =>
  ∀ (σ : Equiv.Perm (Fin (n + 2))), Obelisk.Junction.KeepsPair σ → ∀ x ∈ W, x ∘ (⇑σ : Fin (n + 2) → Fin (n + 2)) ∈ W
-/
#guard_msgs in
#print Obelisk.Junction.PairInvariant

/--
info: def Obelisk.Junction.compl' : {n : ℕ} → Fin (n + 2) → ZMod 2 :=
fun {n : ℕ} (k : Fin (n + 2)) => if 2 ≤ (↑k : ℕ) then 1 else 0
-/
#guard_msgs in
#print Obelisk.Junction.compl'

/--
info: 'Obelisk.Junction.one_eq_pair_add_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.one_eq_pair_add_compl

/--
info: Obelisk.Junction.one_eq_pair_add_compl {n : ℕ} :
  Obelisk.Junction.one' = Obelisk.Junction.pair 0 1 + Obelisk.Junction.compl'
-/
#guard_msgs in
#check Obelisk.Junction.one_eq_pair_add_compl

/--
info: 'Obelisk.Junction.pair_eq_one_sub_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.pair_eq_one_sub_compl

/--
info: Obelisk.Junction.pair_eq_one_sub_compl {n : ℕ} :
  Obelisk.Junction.pair 0 1 = Obelisk.Junction.one' - Obelisk.Junction.compl'
-/
#guard_msgs in
#check Obelisk.Junction.pair_eq_one_sub_compl

/--
info: 'Obelisk.Junction.invariant_contains_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.invariant_contains_pair

/--
info: Obelisk.Junction.invariant_contains_pair {n : ℕ} (hn : Even n) (W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2))
  (hW : Obelisk.Junction.PairInvariant W) (h1 : Obelisk.Junction.one' ∈ W) (x : Fin (n + 2) → ZMod 2) (hx : x ∈ W)
  (hx0 : x ≠ 0) (hx1 : x ≠ Obelisk.Junction.one') : Obelisk.Junction.pair 0 1 ∈ W
-/
#guard_msgs in
#check Obelisk.Junction.invariant_contains_pair

/--
info: 'Obelisk.Junction.square_map_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.square_map_injective

/--
info: Obelisk.Junction.square_map_injective.{u_1} {n : ℕ} (hn : Even n) {K : Type u_1} [AddCommGroup K] [Module (ZMod 2) K]
  (q : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] K) (hq1 : (q : (Fin (n + 2) → ZMod 2) → K) Obelisk.Junction.one' = 0)
  (hinv :
    ∀ (σ : Equiv.Perm (Fin (n + 2))),
      Obelisk.Junction.KeepsPair σ →
        ∀ (x : Fin (n + 2) → ZMod 2),
          (q : (Fin (n + 2) → ZMod 2) → K) x = 0 →
            (q : (Fin (n + 2) → ZMod 2) → K) (x ∘ (⇑σ : Fin (n + 2) → Fin (n + 2))) = 0)
  (hP : (q : (Fin (n + 2) → ZMod 2) → K) (Obelisk.Junction.pair 0 1) ≠ 0) (x : Fin (n + 2) → ZMod 2)
  (hx : (q : (Fin (n + 2) → ZMod 2) → K) x = 0) : x = 0 ∨ x = Obelisk.Junction.one'
-/
#guard_msgs in
#check Obelisk.Junction.square_map_injective

/--
info: def Obelisk.Junction.red : ZMod 4 →+* ZMod 2 :=
ZMod.castHom Obelisk.Junction.red._proof_1 (ZMod 2)
-/
#guard_msgs in
#print Obelisk.Junction.red

/--
info: 'Obelisk.Junction.square_map_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.square_map_attained

/--
info: Obelisk.Junction.square_map_attained {N : ℕ} (x : Fin N → ZMod 4) (c : ZMod 4) (h : ∀ (i : Fin N), 2 * x i = c)
  (i j : Fin N) : (Obelisk.Junction.red : ZMod 4 → ZMod 2) (x i) = (Obelisk.Junction.red : ZMod 4 → ZMod 2) (x j)
-/
#guard_msgs in
#check Obelisk.Junction.square_map_attained

/--
info: 'Obelisk.Junction.one_mem_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.one_mem_L

/--
info: Obelisk.Junction.one_mem_L {N : ℕ} (hN : 4 ∣ N) : ∑ _i : Fin N, 1 = 0
-/
#guard_msgs in
#check Obelisk.Junction.one_mem_L

/--
info: def Obelisk.Junction.piP.{u_1} : {R : Type u_1} → [inst : Ring R] → [Algebra ℚ R] → R → R :=
fun {R : Type u_1} [Ring R] [Algebra ℚ R] (S : R) => 2⁻¹ • (1 + S)
-/
#guard_msgs in
#print Obelisk.Junction.piP

/--
info: def Obelisk.Junction.piM.{u_1} : {R : Type u_1} → [inst : Ring R] → [Algebra ℚ R] → R → R :=
fun {R : Type u_1} [Ring R] [Algebra ℚ R] (S : R) => 2⁻¹ • (1 - S)
-/
#guard_msgs in
#print Obelisk.Junction.piM

/--
info: 'Obelisk.Junction.piP_mul_piM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.piP_mul_piM

/--
info: Obelisk.Junction.piP_mul_piM.{u_1} {R : Type u_1} [Ring R] [Algebra ℚ R] (S : R) (hS : S * S = 1) :
  Obelisk.Junction.piP S * Obelisk.Junction.piM S = 0
-/
#guard_msgs in
#check Obelisk.Junction.piP_mul_piM

/--
info: 'Obelisk.Junction.piP_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.piP_sq

/--
info: Obelisk.Junction.piP_sq.{u_1} {R : Type u_1} [Ring R] [Algebra ℚ R] (S : R) (hS : S * S = 1) :
  Obelisk.Junction.piP S * Obelisk.Junction.piP S = Obelisk.Junction.piP S
-/
#guard_msgs in
#check Obelisk.Junction.piP_sq

/--
info: 'Obelisk.Junction.parity_flips_marking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.parity_flips_marking

/--
info: Obelisk.Junction.parity_flips_marking.{u_1} {R : Type u_1} [Ring R] [Algebra ℚ R] (S A : R) (hA : A * S = -(S * A)) :
  A * Obelisk.Junction.piP S = Obelisk.Junction.piM S * A
-/
#guard_msgs in
#check Obelisk.Junction.parity_flips_marking

/--
info: 'Obelisk.Junction.total_parity_keeps_marking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.total_parity_keeps_marking

/--
info: Obelisk.Junction.total_parity_keeps_marking.{u_1} {R : Type u_1} [Ring R] [Algebra ℚ R] (S A : R) (hA : A * S = S * A) :
  A * Obelisk.Junction.piP S = Obelisk.Junction.piP S * A
-/
#guard_msgs in
#check Obelisk.Junction.total_parity_keeps_marking

/--
info: 'Obelisk.Junction.sewn_parity_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.sewn_parity_vanishes

/--
info: Obelisk.Junction.sewn_parity_vanishes.{u_1} {R : Type u_1} [Ring R] [Algebra ℚ R] (S A : R) (hS : S * S = 1)
  (hA : A * S = -(S * A)) : Obelisk.Junction.piP S * A * Obelisk.Junction.piP S = 0
-/
#guard_msgs in
#check Obelisk.Junction.sewn_parity_vanishes

/--
info: 'Obelisk.Junction.controlled_compensator_projects' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.controlled_compensator_projects

/--
info: Obelisk.Junction.controlled_compensator_projects.{u_1} {R : Type u_1} [Ring R] [Algebra ℚ R] (S A Qp Qm : R)
  (hS : S * S = 1) (hA : A * S = -(S * A)) (hp : Qp * S = S * Qp) (hm : Qm * S = S * Qm) :
  Obelisk.Junction.piP S * (Qp + A * Qm) * Obelisk.Junction.piP S = Qp * Obelisk.Junction.piP S
-/
#guard_msgs in
#check Obelisk.Junction.controlled_compensator_projects

/--
info: def Obelisk.Junction.S0 : Matrix (Fin 4) (Fin 4) ℂ :=
Complex.I • (Obelisk.Junction.g1 * Obelisk.Junction.g3)
-/
#guard_msgs in
#print Obelisk.Junction.S0

/--
info: def Obelisk.Junction.S1 : Matrix (Fin 4) (Fin 4) ℂ :=
-Complex.I • (Obelisk.Junction.g2 * Obelisk.Junction.g4)
-/
#guard_msgs in
#print Obelisk.Junction.S1

/--
info: def Obelisk.Junction.Pplus : Matrix (Fin 4) (Fin 4) ℂ :=
2⁻¹ • (1 + Obelisk.Junction.P)
-/
#guard_msgs in
#print Obelisk.Junction.Pplus

/--
info: 'Obelisk.Junction.S0_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.S0_sq

/--
info: Obelisk.Junction.S0_sq : Obelisk.Junction.S0 * Obelisk.Junction.S0 = 1
-/
#guard_msgs in
#check Obelisk.Junction.S0_sq

/--
info: 'Obelisk.Junction.PA_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.PA_sq

/--
info: Obelisk.Junction.PA_sq : Obelisk.Junction.PA * Obelisk.Junction.PA = 1
-/
#guard_msgs in
#check Obelisk.Junction.PA_sq

/--
info: 'Obelisk.Junction.S0_mul_S1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.S0_mul_S1

/--
info: Obelisk.Junction.S0_mul_S1 : Obelisk.Junction.S0 * Obelisk.Junction.S1 = Obelisk.Junction.P
-/
#guard_msgs in
#check Obelisk.Junction.S0_mul_S1

/--
info: 'Obelisk.Junction.T_S0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_S0

/--
info: Obelisk.Junction.T_S0 : Obelisk.Junction.tr Obelisk.Junction.S0 = Obelisk.Junction.S1
-/
#guard_msgs in
#check Obelisk.Junction.T_S0

/--
info: 'Obelisk.Junction.PA_S0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.PA_S0

/--
info: Obelisk.Junction.PA_S0 : Obelisk.Junction.PA * Obelisk.Junction.S0 = -(Obelisk.Junction.S0 * Obelisk.Junction.PA)
-/
#guard_msgs in
#check Obelisk.Junction.PA_S0

/--
info: 'Obelisk.Junction.U_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_even

/--
info: Obelisk.Junction.U_even : Obelisk.Junction.U * Obelisk.Junction.Pplus = Obelisk.Junction.S0 * Obelisk.Junction.Pplus
-/
#guard_msgs in
#check Obelisk.Junction.U_even

/--
info: 'Obelisk.Junction.harmonic_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.harmonic_pair

/--
info: Obelisk.Junction.harmonic_pair.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A] (a b : A) (ha : a * a = 1) (hb : b * b = 1)
  (hab : b * a = -(a * b)) (r : ℂ) (hr : r * r = 2⁻¹) :
  r • (a + b) * r • (a + b) = 1 ∧
    r • (a - b) * r • (a - b) = 1 ∧ r • (a + b) * r • (a - b) = -(r • (a - b) * r • (a + b))
-/
#guard_msgs in
#check Obelisk.Junction.harmonic_pair

/--
info: def Obelisk.Junction.Xs : Matrix (Fin 4) (Fin 4) ℂ :=
(↑√2 : ℂ)⁻¹ • (Obelisk.Junction.S0 + Obelisk.Junction.PA)
-/
#guard_msgs in
#print Obelisk.Junction.Xs

/--
info: def Obelisk.Junction.Zs : Matrix (Fin 4) (Fin 4) ℂ :=
(↑√2 : ℂ)⁻¹ • (Obelisk.Junction.S0 - Obelisk.Junction.PA)
-/
#guard_msgs in
#print Obelisk.Junction.Zs

/--
info: 'Obelisk.Junction.Xs_Zs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Xs_Zs

/--
info: Obelisk.Junction.Xs_Zs :
  Obelisk.Junction.Xs * Obelisk.Junction.Xs = 1 ∧
    Obelisk.Junction.Zs * Obelisk.Junction.Zs = 1 ∧
      Obelisk.Junction.Xs * Obelisk.Junction.Zs = -(Obelisk.Junction.Zs * Obelisk.Junction.Xs)
-/
#guard_msgs in
#check Obelisk.Junction.Xs_Zs

/--
info: 'Obelisk.Junction.harmonic_is_S0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.harmonic_is_S0

/--
info: Obelisk.Junction.harmonic_is_S0 : (↑√2 : ℂ)⁻¹ • (Obelisk.Junction.Xs + Obelisk.Junction.Zs) = Obelisk.Junction.S0
-/
#guard_msgs in
#check Obelisk.Junction.harmonic_is_S0
