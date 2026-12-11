import ObeliskV6.Analysis.Junction.GateCochain

/-! # Guard entries for `ObeliskV6.Analysis.Junction.GateCochain`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Junction.GateCochain — `ObeliskV6/Analysis/Junction/GateCochain.lean` -/

/--
info: 'Obelisk.Junction.central_kernel_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.central_kernel_rank_two

/--
info: Obelisk.Junction.central_kernel_rank_two.{u_1} {K : Type u_1} [AddCommGroup K] [Module (ZMod 2) K] (σ : K →+ K)
  (qe qm : K) (hσ : (σ : K → K) qe = qm) (hσσ : (σ : K → K) qm = qe) (hf : qe + qm ≠ 0) :
  LinearIndependent (ZMod 2) ![qe, qm]
-/
#guard_msgs in
#check Obelisk.Junction.central_kernel_rank_two

/--
info: 'Obelisk.Junction.one_parity_not_enough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.one_parity_not_enough

/--
info: Obelisk.Junction.one_parity_not_enough.{u_1} {K : Type u_1} [AddCommGroup K] [Module (ZMod 2) K] (qe qm : K)
  (h : qe = qm) : qe + qm = 0
-/
#guard_msgs in
#check Obelisk.Junction.one_parity_not_enough

/--
info: 'Obelisk.Junction.two_squares_attain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.two_squares_attain

/--
info: Obelisk.Junction.two_squares_attain :
  have e := (1, 0);
  have m := (0, 1);
  2 • (e + m) = 2 • e + 2 • m ∧ 2 • (e + m) ≠ 0 ∧ 2 • e ≠ 2 • m ∧ (2 • e).swap = 2 • m
-/
#guard_msgs in
#check Obelisk.Junction.two_squares_attain

/--
info: def Obelisk.Junction.v : Fin 4 → ℂ :=
![1, 0, 0, -Complex.I]
-/
#guard_msgs in
#print Obelisk.Junction.v

/--
info: 'Obelisk.Junction.U_v' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_v

/--
info: Obelisk.Junction.U_v : Obelisk.Junction.U.mulVec Obelisk.Junction.v = -Obelisk.Junction.v
-/
#guard_msgs in
#check Obelisk.Junction.U_v

/--
info: 'Obelisk.Junction.negEigen_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.negEigen_line

/--
info: Obelisk.Junction.negEigen_line (w : Fin 4 → ℂ) (h : Obelisk.Junction.U.mulVec w = -w) : w = w 0 • Obelisk.Junction.v
-/
#guard_msgs in
#check Obelisk.Junction.negEigen_line

/--
info: def Obelisk.Junction.vbar : Fin 4 → ℂ :=
fun (i : Fin 4) => (starRingEnd ℂ : ℂ → ℂ) (Obelisk.Junction.v i)
-/
#guard_msgs in
#print Obelisk.Junction.vbar

/--
info: 'Obelisk.Junction.T_v' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_v

/--
info: Obelisk.Junction.T_v : Obelisk.Junction.M.mulVec Obelisk.Junction.vbar = Complex.I • Obelisk.Junction.v
-/
#guard_msgs in
#check Obelisk.Junction.T_v

/--
info: 'Obelisk.Junction.no_factorization_on_fock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.no_factorization_on_fock

/--
info: Obelisk.Junction.no_factorization_on_fock (E N : Matrix (Fin 4) (Fin 4) ℂ) (hc : E * N = N * E)
  (hp : E * N = Obelisk.Junction.U)
  (hT : N * Obelisk.Junction.M = Obelisk.Junction.M * E.map (⇑(starRingEnd ℂ) : ℂ → ℂ)) : False
-/
#guard_msgs in
#check Obelisk.Junction.no_factorization_on_fock

/--
info: def Obelisk.Junction.Yaux : Matrix (Fin 2) (Fin 2) ℂ :=
!![0, -Complex.I; Complex.I, 0]
-/
#guard_msgs in
#print Obelisk.Junction.Yaux

/--
info: def Obelisk.Junction.Qp : Matrix (Fin 2) (Fin 2) ℂ :=
2⁻¹ • (1 + Obelisk.Junction.Yaux)
-/
#guard_msgs in
#print Obelisk.Junction.Qp

/--
info: def Obelisk.Junction.Qm : Matrix (Fin 2) (Fin 2) ℂ :=
2⁻¹ • (1 - Obelisk.Junction.Yaux)
-/
#guard_msgs in
#print Obelisk.Junction.Qm

/--
info: 'Obelisk.Junction.Qp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Qp_eq

/--
info: Obelisk.Junction.Qp_eq : Obelisk.Junction.Qp = !![2⁻¹, -(2⁻¹ * Complex.I); 2⁻¹ * Complex.I, 2⁻¹]
-/
#guard_msgs in
#check Obelisk.Junction.Qp_eq

/--
info: 'Obelisk.Junction.Qm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Qm_eq

/--
info: Obelisk.Junction.Qm_eq : Obelisk.Junction.Qm = !![2⁻¹, 2⁻¹ * Complex.I; -(2⁻¹ * Complex.I), 2⁻¹]
-/
#guard_msgs in
#check Obelisk.Junction.Qm_eq

/--
info: 'Obelisk.Junction.Qp_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Qp_sq

/--
info: Obelisk.Junction.Qp_sq : Obelisk.Junction.Qp * Obelisk.Junction.Qp = Obelisk.Junction.Qp
-/
#guard_msgs in
#check Obelisk.Junction.Qp_sq

/--
info: 'Obelisk.Junction.Qm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Qm_sq

/--
info: Obelisk.Junction.Qm_sq : Obelisk.Junction.Qm * Obelisk.Junction.Qm = Obelisk.Junction.Qm
-/
#guard_msgs in
#check Obelisk.Junction.Qm_sq

/--
info: 'Obelisk.Junction.Qp_Qm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Qp_Qm

/--
info: Obelisk.Junction.Qp_Qm : Obelisk.Junction.Qp * Obelisk.Junction.Qm = 0
-/
#guard_msgs in
#check Obelisk.Junction.Qp_Qm

/--
info: 'Obelisk.Junction.Qm_Qp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Qm_Qp

/--
info: Obelisk.Junction.Qm_Qp : Obelisk.Junction.Qm * Obelisk.Junction.Qp = 0
-/
#guard_msgs in
#check Obelisk.Junction.Qm_Qp

/--
info: 'Obelisk.Junction.Qp_add_Qm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Qp_add_Qm

/--
info: Obelisk.Junction.Qp_add_Qm : Obelisk.Junction.Qp + Obelisk.Junction.Qm = 1
-/
#guard_msgs in
#check Obelisk.Junction.Qp_add_Qm

/--
info: 'Obelisk.Junction.conj_Qp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.conj_Qp

/--
info: Obelisk.Junction.conj_Qp : Obelisk.Junction.Qp.map (⇑(starRingEnd ℂ) : ℂ → ℂ) = Obelisk.Junction.Qm
-/
#guard_msgs in
#check Obelisk.Junction.conj_Qp

/--
info: 'Obelisk.Junction.conj_Qm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.conj_Qm

/--
info: Obelisk.Junction.conj_Qm : Obelisk.Junction.Qm.map (⇑(starRingEnd ℂ) : ℂ → ℂ) = Obelisk.Junction.Qp
-/
#guard_msgs in
#check Obelisk.Junction.conj_Qm

/--
info: @[reducible] def Obelisk.Junction.Op8 : Type :=
Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ
-/
#guard_msgs in
#print Obelisk.Junction.Op8

/--
info: def Obelisk.Junction.E0 : Obelisk.Junction.Op8 :=
Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) 1 Obelisk.Junction.Qp +
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.U Obelisk.Junction.Qm
-/
#guard_msgs in
#print Obelisk.Junction.E0

/--
info: def Obelisk.Junction.M0 : Obelisk.Junction.Op8 :=
Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.U Obelisk.Junction.Qp +
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) 1 Obelisk.Junction.Qm
-/
#guard_msgs in
#print Obelisk.Junction.M0

/--
info: def Obelisk.Junction.tr8 : Obelisk.Junction.Op8 → Obelisk.Junction.Op8 :=
fun (A : Obelisk.Junction.Op8) =>
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.M 1 * Matrix.map A (⇑(starRingEnd ℂ) : ℂ → ℂ) *
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.Minv 1
-/
#guard_msgs in
#print Obelisk.Junction.tr8

/--
info: def Obelisk.Junction.split : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ → Obelisk.Junction.Op8 :=
fun (A B : Matrix (Fin 4) (Fin 4) ℂ) =>
  Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A Obelisk.Junction.Qp +
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) B Obelisk.Junction.Qm
-/
#guard_msgs in
#print Obelisk.Junction.split

/--
info: 'Obelisk.Junction.split_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.split_mul

/--
info: Obelisk.Junction.split_mul (A B C D : Matrix (Fin 4) (Fin 4) ℂ) :
  Obelisk.Junction.split A B * Obelisk.Junction.split C D = Obelisk.Junction.split (A * C) (B * D)
-/
#guard_msgs in
#check Obelisk.Junction.split_mul

/--
info: 'Obelisk.Junction.split_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.split_one

/--
info: Obelisk.Junction.split_one : Obelisk.Junction.split 1 1 = 1
-/
#guard_msgs in
#check Obelisk.Junction.split_one

/--
info: 'Obelisk.Junction.split_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.split_same

/--
info: Obelisk.Junction.split_same (A : Matrix (Fin 4) (Fin 4) ℂ) :
  Obelisk.Junction.split A A = Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) A 1
-/
#guard_msgs in
#check Obelisk.Junction.split_same

/--
info: 'Obelisk.Junction.split_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.split_inj

/--
info: Obelisk.Junction.split_inj {A B C D : Matrix (Fin 4) (Fin 4) ℂ}
  (h : Obelisk.Junction.split A B = Obelisk.Junction.split C D) : A = C ∧ B = D
-/
#guard_msgs in
#check Obelisk.Junction.split_inj

/--
info: 'Obelisk.Junction.E0_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.E0_split

/--
info: Obelisk.Junction.E0_split : Obelisk.Junction.E0 = Obelisk.Junction.split 1 Obelisk.Junction.U
-/
#guard_msgs in
#check Obelisk.Junction.E0_split

/--
info: 'Obelisk.Junction.M0_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.M0_split

/--
info: Obelisk.Junction.M0_split : Obelisk.Junction.M0 = Obelisk.Junction.split Obelisk.Junction.U 1
-/
#guard_msgs in
#check Obelisk.Junction.M0_split

/--
info: 'Obelisk.Junction.E0_comm_M0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.E0_comm_M0

/--
info: Obelisk.Junction.E0_comm_M0 : Obelisk.Junction.E0 * Obelisk.Junction.M0 = Obelisk.Junction.M0 * Obelisk.Junction.E0
-/
#guard_msgs in
#check Obelisk.Junction.E0_comm_M0

/--
info: 'Obelisk.Junction.E0_mul_M0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.E0_mul_M0

/--
info: Obelisk.Junction.E0_mul_M0 :
  Obelisk.Junction.E0 * Obelisk.Junction.M0 = Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.U 1
-/
#guard_msgs in
#check Obelisk.Junction.E0_mul_M0

/--
info: 'Obelisk.Junction.tr8_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.tr8_split

/--
info: Obelisk.Junction.tr8_split (A B : Matrix (Fin 4) (Fin 4) ℂ) :
  Obelisk.Junction.tr8 (Obelisk.Junction.split A B) =
    Obelisk.Junction.split (Obelisk.Junction.tr B) (Obelisk.Junction.tr A)
-/
#guard_msgs in
#check Obelisk.Junction.tr8_split

/--
info: 'Obelisk.Junction.tr_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.tr_one

/--
info: Obelisk.Junction.tr_one : Obelisk.Junction.tr 1 = 1
-/
#guard_msgs in
#check Obelisk.Junction.tr_one

/--
info: 'Obelisk.Junction.T_E0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_E0

/--
info: Obelisk.Junction.T_E0 : Obelisk.Junction.tr8 Obelisk.Junction.E0 = Obelisk.Junction.M0
-/
#guard_msgs in
#check Obelisk.Junction.T_E0

/--
info: 'Obelisk.Junction.T_M0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_M0

/--
info: Obelisk.Junction.T_M0 : Obelisk.Junction.tr8 Obelisk.Junction.M0 = Obelisk.Junction.E0
-/
#guard_msgs in
#check Obelisk.Junction.T_M0

/--
info: 'Obelisk.Junction.E0_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.E0_sq

/--
info: Obelisk.Junction.E0_sq : Obelisk.Junction.E0 * Obelisk.Junction.E0 = Obelisk.Junction.split 1 Obelisk.Junction.P
-/
#guard_msgs in
#check Obelisk.Junction.E0_sq

/--
info: 'Obelisk.Junction.M0_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.M0_sq

/--
info: Obelisk.Junction.M0_sq : Obelisk.Junction.M0 * Obelisk.Junction.M0 = Obelisk.Junction.split Obelisk.Junction.P 1
-/
#guard_msgs in
#check Obelisk.Junction.M0_sq

/--
info: 'Obelisk.Junction.squares_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.squares_mul

/--
info: Obelisk.Junction.squares_mul :
  Obelisk.Junction.E0 * Obelisk.Junction.E0 * (Obelisk.Junction.M0 * Obelisk.Junction.M0) =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.P 1
-/
#guard_msgs in
#check Obelisk.Junction.squares_mul

/--
info: 'Obelisk.Junction.PA_comm_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.PA_comm_P

/--
info: Obelisk.Junction.PA_comm_P : Obelisk.Junction.PA * Obelisk.Junction.P = Obelisk.Junction.P * Obelisk.Junction.PA
-/
#guard_msgs in
#check Obelisk.Junction.PA_comm_P

/--
info: 'Obelisk.Junction.PB_comm_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.PB_comm_P

/--
info: Obelisk.Junction.PB_comm_P : Obelisk.Junction.PB * Obelisk.Junction.P = Obelisk.Junction.P * Obelisk.Junction.PB
-/
#guard_msgs in
#check Obelisk.Junction.PB_comm_P

/--
info: 'Obelisk.Junction.E0_sq_comm_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.E0_sq_comm_PA

/--
info: Obelisk.Junction.E0_sq_comm_PA :
  Obelisk.Junction.E0 * Obelisk.Junction.E0 * Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.PA 1 =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.PA 1 * (Obelisk.Junction.E0 * Obelisk.Junction.E0)
-/
#guard_msgs in
#check Obelisk.Junction.E0_sq_comm_PA

/--
info: 'Obelisk.Junction.M0_sq_comm_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.M0_sq_comm_PA

/--
info: Obelisk.Junction.M0_sq_comm_PA :
  Obelisk.Junction.M0 * Obelisk.Junction.M0 * Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.PA 1 =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.PA 1 * (Obelisk.Junction.M0 * Obelisk.Junction.M0)
-/
#guard_msgs in
#check Obelisk.Junction.M0_sq_comm_PA

/--
info: 'Obelisk.Junction.E0_sq_comm_PB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.E0_sq_comm_PB

/--
info: Obelisk.Junction.E0_sq_comm_PB :
  Obelisk.Junction.E0 * Obelisk.Junction.E0 * Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.PB 1 =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.PB 1 * (Obelisk.Junction.E0 * Obelisk.Junction.E0)
-/
#guard_msgs in
#check Obelisk.Junction.E0_sq_comm_PB

/--
info: 'Obelisk.Junction.M0_sq_comm_PB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.M0_sq_comm_PB

/--
info: Obelisk.Junction.M0_sq_comm_PB :
  Obelisk.Junction.M0 * Obelisk.Junction.M0 * Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.PB 1 =
    Matrix.kroneckerMap (fun (x1 x2 : ℂ) => x1 * x2) Obelisk.Junction.PB 1 * (Obelisk.Junction.M0 * Obelisk.Junction.M0)
-/
#guard_msgs in
#check Obelisk.Junction.M0_sq_comm_PB

/--
info: 'Obelisk.Junction.split_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.split_pow

/--
info: Obelisk.Junction.split_pow (A B : Matrix (Fin 4) (Fin 4) ℂ) (n : ℕ) :
  Obelisk.Junction.split A B ^ n = Obelisk.Junction.split (A ^ n) (B ^ n)
-/
#guard_msgs in
#check Obelisk.Junction.split_pow

/--
info: 'Obelisk.Junction.U_pow_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_pow_eq_one_iff

/--
info: Obelisk.Junction.U_pow_eq_one_iff (n : ℕ) : Obelisk.Junction.U ^ n = 1 ↔ 4 ∣ n
-/
#guard_msgs in
#check Obelisk.Junction.U_pow_eq_one_iff

/--
info: 'Obelisk.Junction.E0_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.E0_pow_four

/--
info: Obelisk.Junction.E0_pow_four : Obelisk.Junction.E0 ^ 4 = 1
-/
#guard_msgs in
#check Obelisk.Junction.E0_pow_four

/--
info: 'Obelisk.Junction.gates_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.gates_faithful

/--
info: Obelisk.Junction.gates_faithful (i j : ℕ) : Obelisk.Junction.E0 ^ i * Obelisk.Junction.M0 ^ j = 1 ↔ 4 ∣ i ∧ 4 ∣ j
-/
#guard_msgs in
#check Obelisk.Junction.gates_faithful

/--
info: 'Obelisk.Junction.crossedJunction_gate_subgroup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.crossedJunction_gate_subgroup

/--
info: Obelisk.Junction.crossedJunction_gate_subgroup :
  (∀ (x1 y1 x2 y2 : Fin 4),
      ObeliskV6.Bridges.CrossedJunction.gmul (ObeliskV6.Bridges.CrossedJunction.mk (↑x1 : ℕ) (↑y1 : ℕ) 0)
          (ObeliskV6.Bridges.CrossedJunction.mk (↑x2 : ℕ) (↑y2 : ℕ) 0) =
        ObeliskV6.Bridges.CrossedJunction.mk ((↑x1 : ℕ) + (↑x2 : ℕ)) ((↑y1 : ℕ) + (↑y2 : ℕ)) 0) ∧
    ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.eh ObeliskV6.Bridges.CrossedJunction.mh =
        ObeliskV6.Bridges.CrossedJunction.fh ∧
      ObeliskV6.Bridges.CrossedJunction.gmul ObeliskV6.Bridges.CrossedJunction.fh ObeliskV6.Bridges.CrossedJunction.fh =
        ObeliskV6.Bridges.CrossedJunction.P
-/
#guard_msgs in
#check Obelisk.Junction.crossedJunction_gate_subgroup

/--
info: 'Obelisk.Junction.toric_charge_in_mu4_survivors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.toric_charge_in_mu4_survivors

/--
info: Obelisk.Junction.toric_charge_in_mu4_survivors :
  (0, 0, 2) ∈ ObeliskV6.Forms.Mu4.Qsym ∧
    ObeliskV6.Forms.Mu4.ev (0, 0, 2) (1, 1) = 2 ∧ ObeliskV6.Forms.Mu4.bil (0, 0, 2) (1, 0) (0, 1) = 2
-/
#guard_msgs in
#check Obelisk.Junction.toric_charge_in_mu4_survivors
