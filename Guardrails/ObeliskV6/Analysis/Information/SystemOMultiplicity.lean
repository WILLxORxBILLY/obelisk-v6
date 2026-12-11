import ObeliskV6.Analysis.Information.SystemOMultiplicity

/-! # Guard entries for `ObeliskV6.Analysis.Information.SystemOMultiplicity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.SystemOMultiplicity — `ObeliskV6/Analysis/Information/SystemOMultiplicity.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.trace_eq_zero_of_anticomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.trace_eq_zero_of_anticomm

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.trace_eq_zero_of_anticomm.{u_1, u_2} {K : Type u_1} [Field K]
  [CharZero K] {ι : Type u_2} [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι K) (hV : V * V = 1)
  (hanti : U * V + V * U = 0) : U.trace = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.trace_eq_zero_of_anticomm

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.sector_traces_eq_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.sector_traces_eq_half

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.sector_traces_eq_half.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (U V : Matrix ι ι ℝ) (hU : U * U = 1) (hV : V * V = 1) (hanti : U * V + V * U = 0) :
  have Pp := (1 / 2) • (1 + U);
  have Pm := (1 / 2) • (1 - U);
  Pp * Pp = Pp ∧
    Pm * Pm = Pm ∧ V * Pp * V = Pm ∧ Pp.trace = (↑(Fintype.card ι) : ℝ) / 2 ∧ Pm.trace = (↑(Fintype.card ι) : ℝ) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.sector_traces_eq_half

/--
info: def ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2 : Matrix (Fin 2) (Fin 2) ℝ :=
!![1, 0; 0, -1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2

/--
info: def ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliX2 : Matrix (Fin 2) (Fin 2) ℝ :=
!![0, 1; 1, 0]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliX2

/--
info: def ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ : (m : ℕ) → Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
fun (m : ℕ) (p q : Fin 2 × Fin m) =>
  if p.2 = q.2 then ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2 p.1 q.1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ

/--
info: def ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX : (m : ℕ) → Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
fun (m : ℕ) (p q : Fin 2 × Fin m) =>
  if p.2 = q.2 then ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliX2 p.1 q.1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX

/--
info: def ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp : {m : ℕ} →
  Matrix (Fin m) (Fin m) ℝ → Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
fun {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (p q : Fin 2 × Fin m) => if p.1 = q.1 then D p.2 q.2 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.block_pauli_satisfies_systemO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.block_pauli_satisfies_systemO

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.block_pauli_satisfies_systemO (m : ℕ) [NeZero m] :
  (ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m).transpose =
      ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m ∧
    (ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m).transpose =
        ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m ∧
      ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m *
            ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m =
          1 ∧
        ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m *
              ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m =
            1 ∧
          ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m ≠ 1 ∧
            ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m ≠ -1 ∧
              ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m *
                      ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m +
                    ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m *
                      ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m =
                  0 ∧
                (1 / 2) • (1 + ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m) *
                        ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m *
                      (1 / 2) • (1 + ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m) =
                    0 ∧
                  (1 / 2) • (1 - ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m) *
                        ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m *
                      (1 / 2) • (1 - ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m) =
                    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.block_pauli_satisfies_systemO

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp_commutes

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp_commutes {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) :
  ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp D *
        ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m =
      ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m *
        ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp D ∧
    ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp D *
        ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m =
      ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m *
        ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp D
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp_commutes

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.four_dim_multiplicity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.four_dim_multiplicity_witness

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.four_dim_multiplicity_witness :
  (ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp
            ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2 *
          ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ 2 =
        ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ 2 *
          ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp
            ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2 ∧
      ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp
            ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2 *
          ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX 2 =
        ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX 2 *
          ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp
            ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2) ∧
    ∀ (c : ℝ),
      ObeliskV6.Analysis.Information.SystemOMultiplicity.multOp
          ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2 ≠
        c • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.four_dim_multiplicity_witness

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.commutant_scalar_iff_m_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.commutant_scalar_iff_m_eq_one

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.commutant_scalar_iff_m_eq_one (m : ℕ) (hm : 1 ≤ m) :
  (∀ (C : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ),
      C * ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m =
          ObeliskV6.Analysis.Information.SystemOMultiplicity.blockZ m * C →
        C * ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m =
            ObeliskV6.Analysis.Information.SystemOMultiplicity.blockX m * C →
          ∃ (c : ℝ), C = c • 1) ↔
    m = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.commutant_scalar_iff_m_eq_one

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.two_dim_orthogonal_pauli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.two_dim_orthogonal_pauli

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.two_dim_orthogonal_pauli (U V : Matrix (Fin 2) (Fin 2) ℝ)
  (hUsym : U.transpose = U) (hVsym : V.transpose = V) (hU : U * U = 1) (hV : V * V = 1) (hanti : U * V + V * U = 0) :
  ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ),
    Q.transpose * Q = 1 ∧
      Q.transpose * U * Q = ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliZ2 ∧
        Q.transpose * V * Q = ObeliskV6.Analysis.Information.SystemOMultiplicity.pauliX2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.two_dim_orthogonal_pauli

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.no_third_anticommuting_on_fin2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.no_third_anticommuting_on_fin2

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.no_third_anticommuting_on_fin2 (U V W : Matrix (Fin 2) (Fin 2) ℝ)
  (hUsym : U.transpose = U) (hVsym : V.transpose = V) (hWsym : W.transpose = W) (hU : U * U = 1) (hV : V * V = 1)
  (hW : W * W = 1) (hUV : U * V + V * U = 0) (hUW : U * W + W * U = 0) (hVW : V * W + W * V = 0) : False
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.no_third_anticommuting_on_fin2

/--
info: 'ObeliskV6.Analysis.Information.SystemOMultiplicity.no_four_nearly_orthogonal_qubit_ports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SystemOMultiplicity.no_four_nearly_orthogonal_qubit_ports

/--
info: ObeliskV6.Analysis.Information.SystemOMultiplicity.no_four_nearly_orthogonal_qubit_ports (v : ℕ → ℕ → ℚ)
  (hu : ∀ (i : ℕ), ObeliskV6.Forms.QubitPortBound.dot (v i) (v i) = 1) (c : ℚ) (hc : c < 1 / 3) :
  ¬∀ (i j : ℕ),
      i ≠ j → -c ≤ ObeliskV6.Forms.QubitPortBound.dot (v i) (v j) ∧ ObeliskV6.Forms.QubitPortBound.dot (v i) (v j) ≤ c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SystemOMultiplicity.no_four_nearly_orthogonal_qubit_ports
