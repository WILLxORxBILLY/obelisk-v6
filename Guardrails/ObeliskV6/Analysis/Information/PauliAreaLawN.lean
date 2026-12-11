import ObeliskV6.Analysis.Information.PauliAreaLawN

/-! # Guard entries for `ObeliskV6.Analysis.Information.PauliAreaLawN`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.PauliAreaLawN — `ObeliskV6/Analysis/Information/PauliAreaLawN.lean` -/

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 : ZMod 2 × ZMod 2 → Matrix Bool Bool ℂ :=
fun (p : ZMod 2 × ZMod 2) =>
  (Matrix.of : (Bool → Bool → ℂ) → Matrix Bool Bool ℂ) fun (x y : Bool) =>
    if p.1 = 0 then if p.2 = 0 then if x = y then 1 else 0 else if x = y then if x = true then -1 else 1 else 0
    else
      if p.2 = 0 then if (!x) = y then 1 else 0 else if (!x) = y then if x = true then Complex.I else -Complex.I else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_zero :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 (0, 0) = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_zero'

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_zero' : ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_zero'

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_trace_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_trace_zero_iff

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_trace_zero_iff (p : ZMod 2 × ZMod 2) :
  (ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 p).trace = if p = 0 then 2 else 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_trace_zero_iff

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_sq

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_sq (p : ZMod 2 × ZMod 2) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 p * ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 p = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_sq

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ℂ :=
fun (p q : ZMod 2 × ZMod 2) =>
  if p.1 = 0 then if p.2 = 0 then 1 else if q.1 = 0 then 1 else if q.2 = 0 then Complex.I else -Complex.I
  else
    if p.2 = 0 then if q.2 = 0 then 1 else if q.1 = 0 then -Complex.I else Complex.I
    else if q.1 = 0 then if q.2 = 0 then 1 else Complex.I else if q.2 = 0 then -Complex.I else 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.phase1

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_ne_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_ne_zero (p q : ZMod 2 × ZMod 2) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 p q ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_ne_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_zero_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_zero_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_zero_zero :
  ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 0 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_zero_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_mul

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_mul (p q : ZMod 2 × ZMod 2) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 p * ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 q =
    ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 p q •
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 (p + q)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1_mul

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_comm

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_comm (p q : ZMod 2 × ZMod 2) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 p q =
    (-1) ^ (p.1 * q.2 + p.2 * q.1).val * ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 q p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.phase1_comm

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord : (n : ℕ) →
  ObeliskV6.Analysis.Information.AreaLawN.V n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
fun (n : ℕ) (v : ObeliskV6.Analysis.Information.AreaLawN.V n) (x y : Fin n → Bool) =>
  ∏ i : Fin n, ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 (v i) (x i) (y i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord : {n : ℕ} →
  (A : Finset (Fin n)) → ObeliskV6.Analysis.Information.AreaLawN.V n → Matrix (↥A → Bool) (↥A → Bool) ℂ :=
fun {n : ℕ} (A : Finset (Fin n)) (v : ObeliskV6.Analysis.Information.AreaLawN.V n) (xA yA : ↥A → Bool) =>
  ∏ i : ↥A, ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 (v (↑i : Fin n)) (xA i) (yA i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_zero (n : ℕ) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_zero {n : ℕ} (A : Finset (Fin n)) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_trace_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_trace_prod

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_trace_prod (n : ℕ)
  (v : ObeliskV6.Analysis.Information.AreaLawN.V n) :
  (ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v).trace =
    ∏ i : Fin n, (ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 (v i)).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_trace_prod

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_trace_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_trace_eq_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_trace_eq_zero {n : ℕ}
  {v : ObeliskV6.Analysis.Information.AreaLawN.V n} (hv : v ≠ 0) :
  (ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v).trace = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_trace_eq_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_trace_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_trace_prod

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_trace_prod {n : ℕ} (A : Finset (Fin n))
  (v : ObeliskV6.Analysis.Information.AreaLawN.V n) :
  (ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A v).trace =
    ∏ i : ↥A, (ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 (v (↑i : Fin n))).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_trace_prod

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_trace_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_trace_eq_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_trace_eq_zero {n : ℕ} (A : Finset (Fin n))
  {v : ObeliskV6.Analysis.Information.AreaLawN.V n} (hvA : v ∈ ObeliskV6.Analysis.Information.AreaLawN.U n A)
  (hv : v ≠ 0) : (ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A v).trace = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_trace_eq_zero

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.merge : {n : ℕ} →
  (A : Finset (Fin n)) → (↥A → Bool) → (↥Aᶜ → Bool) → Fin n → Bool :=
fun {n : ℕ} (A : Finset (Fin n)) (xA : ↥A → Bool) (xB : ↥Aᶜ → Bool) (i : Fin n) =>
  if h : i ∈ A then xA ⟨i, h⟩ else xB ⟨i, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.merge

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace : (n : ℕ) →
  (A : Finset (Fin n)) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (↥A → Bool) (↥A → Bool) ℂ :=
fun (n : ℕ) (A : Finset (Fin n)) =>
  {
    toFun := fun (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =>
      (Matrix.of : ((↥A → Bool) → (↥A → Bool) → ℂ) → Matrix (↥A → Bool) (↥A → Bool) ℂ) fun (xA yA : ↥A → Bool) =>
        ∑ xB : ↥Aᶜ → Bool,
          M (ObeliskV6.Analysis.Information.PauliAreaLawN.merge A xA xB)
            (ObeliskV6.Analysis.Information.PauliAreaLawN.merge A yA xB),
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.prod_fin_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.prod_fin_split

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.prod_fin_split {n : ℕ} (A : Finset (Fin n)) (f : Fin n → ℂ) :
  ∏ i : Fin n, f i = (∏ i : ↥A, f (↑i : Fin n)) * ∏ j : ↥Aᶜ, f (↑j : Fin n)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.prod_fin_split

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_factor

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_factor (n : ℕ) (A : Finset (Fin n))
  (v : ObeliskV6.Analysis.Information.AreaLawN.V n) :
  (ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace n A :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ → Matrix (↥A → Bool) (↥A → Bool) ℂ)
      (ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v) =
    (∏ j : ↥Aᶜ, (ObeliskV6.Analysis.Information.PauliAreaLawN.pauli1 (v (↑j : Fin n))).trace) •
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_factor

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_mem

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_mem (n : ℕ) (A : Finset (Fin n))
  {v : ObeliskV6.Analysis.Information.AreaLawN.V n} (hv : v ∈ ObeliskV6.Analysis.Information.AreaLawN.U n A) :
  (ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace n A :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ → Matrix (↥A → Bool) (↥A → Bool) ℂ)
      (ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v) =
    2 ^ Aᶜ.card • ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_mem

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_not_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_not_mem

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_not_mem (n : ℕ) (A : Finset (Fin n))
  {v : ObeliskV6.Analysis.Information.AreaLawN.V n} (hv : v ∉ ObeliskV6.Analysis.Information.AreaLawN.U n A) :
  (ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace n A :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ → Matrix (↥A → Bool) (↥A → Bool) ℂ)
      (ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace_pauliWord_not_mem

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_mul

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_mul (n : ℕ) (v w : ObeliskV6.Analysis.Information.AreaLawN.V n) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v *
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n w =
    (∏ i : Fin n, ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 (v i) (w i)) •
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n (v + w)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_mul

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_mul

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_mul {n : ℕ} (A : Finset (Fin n))
  (v w : ObeliskV6.Analysis.Information.AreaLawN.V n) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A v *
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A w =
    (∏ i : ↥A, ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 (v (↑i : Fin n)) (w (↑i : Fin n))) •
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A (v + w)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord_mul

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_sq

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_sq (n : ℕ) (v : ObeliskV6.Analysis.Information.AreaLawN.V n) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v *
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_sq

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_ne_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_ne_zero (n : ℕ)
  (v : ObeliskV6.Analysis.Information.AreaLawN.V n) : ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_ne_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_comm_of_omega_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_comm_of_omega_eq_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_comm_of_omega_eq_zero {n : ℕ}
  {v w : ObeliskV6.Analysis.Information.AreaLawN.V n}
  (hω :
    ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
              ObeliskV6.Analysis.Information.AreaLawN.V n →
                ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
            v :
          ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
        w =
      0) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v *
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n w =
    ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n w *
      ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord_comm_of_omega_eq_zero

/--
info: structure ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser (n : ℕ)
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) : Type
number of parameters: 2
fields:
  ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.rep : Multiplicative ↥L →*
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign : ↥L → ℂ
  ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_ne_zero : ∀ (x : ↥L), self.sign x ≠ 0
  ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.rep_eq : ∀ (g : Multiplicative ↥L),
      (self.rep : Multiplicative ↥L → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) g =
        self.sign ((Multiplicative.toAdd : Multiplicative ↥L → ↥L) g) •
          ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n
            (↑((Multiplicative.toAdd : Multiplicative ↥L → ↥L) g) : ObeliskV6.Analysis.Information.AreaLawN.V n)
constructor:
  ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.mk {n : ℕ}
    {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
    (rep : Multiplicative ↥L →* Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (sign : ↥L → ℂ)
    (sign_ne_zero : ∀ (x : ↥L), sign x ≠ 0)
    (rep_eq :
      ∀ (g : Multiplicative ↥L),
        (rep : Multiplicative ↥L → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) g =
          sign ((Multiplicative.toAdd : Multiplicative ↥L → ↥L) g) •
            ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n
              (↑((Multiplicative.toAdd : Multiplicative ↥L → ↥L) g) : ObeliskV6.Analysis.Information.AreaLawN.V n)) :
    ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_zero {n : ℕ}
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
  (S : ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L) : S.sign 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_mul

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_mul {n : ℕ}
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
  (S : ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L) (x y : ↥L) :
  S.sign (x + y) =
    S.sign x * S.sign y *
      ∏ i : Fin n,
        ObeliskV6.Analysis.Information.PauliAreaLawN.phase1 ((↑x : ObeliskV6.Analysis.Information.AreaLawN.V n) i)
          ((↑y : ObeliskV6.Analysis.Information.AreaLawN.V n) i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser.sign_mul

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.subGroupOn : {n : ℕ} →
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) →
    Finset (Fin n) → Subgroup (Multiplicative ↥L) :=
fun {n : ℕ} (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) (A : Finset (Fin n)) =>
  {
    carrier :=
      {g : Multiplicative ↥L |
        (↑((Multiplicative.toAdd : Multiplicative ↥L → ↥L) g) : ObeliskV6.Analysis.Information.AreaLawN.V n) ∈
          ObeliskV6.Analysis.Information.AreaLawN.U n A},
    mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.subGroupOn

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.subRepOn : {n : ℕ} →
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)} →
    ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L →
      (A : Finset (Fin n)) →
        ↥(ObeliskV6.Analysis.Information.PauliAreaLawN.subGroupOn L A) →* Matrix (↥A → Bool) (↥A → Bool) ℂ :=
fun {n : ℕ} {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
    (S : ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L) (A : Finset (Fin n)) =>
  {
    toFun := fun (h : ↥(ObeliskV6.Analysis.Information.PauliAreaLawN.subGroupOn L A)) =>
      S.sign ((Multiplicative.toAdd : Multiplicative ↥L → ↥L) (↑h : Multiplicative ↥L)) •
        ObeliskV6.Analysis.Information.PauliAreaLawN.pauliSubWord A
          (↑((Multiplicative.toAdd : Multiplicative ↥L → ↥L) (↑h : Multiplicative ↥L)) :
            ObeliskV6.Analysis.Information.AreaLawN.V n),
    map_one' := ⋯, map_mul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.subRepOn

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.stabiliser_proj_idem_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.stabiliser_proj_idem_trace

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.stabiliser_proj_idem_trace {n : ℕ}
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)} [Fintype ↥L]
  (S : ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L) :
  ObeliskV6.Analysis.Information.StabiliserReduction.proj S.rep *
        ObeliskV6.Analysis.Information.StabiliserReduction.proj S.rep =
      ObeliskV6.Analysis.Information.StabiliserReduction.proj S.rep ∧
    (ObeliskV6.Analysis.Information.StabiliserReduction.proj S.rep).trace = 2 ^ n / (↑(Fintype.card ↥L) : ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.stabiliser_proj_idem_trace

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.stabiliser_reduced_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.stabiliser_reduced_proj

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.stabiliser_reduced_proj {n : ℕ}
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)} [Fintype ↥L]
  (S : ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L) (A : Finset (Fin n))
  [Fintype ↥(ObeliskV6.Analysis.Information.PauliAreaLawN.subGroupOn L A)] :
  (ObeliskV6.Analysis.Information.PauliAreaLawN.partialTrace n A :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ → Matrix (↥A → Bool) (↥A → Bool) ℂ)
        (ObeliskV6.Analysis.Information.StabiliserReduction.proj S.rep) =
      (2 ^ Aᶜ.card * (↑(Fintype.card ↥(ObeliskV6.Analysis.Information.PauliAreaLawN.subGroupOn L A)) : ℂ) /
          (↑(Fintype.card ↥L) : ℂ)) •
        ObeliskV6.Analysis.Information.StabiliserReduction.proj
          (ObeliskV6.Analysis.Information.PauliAreaLawN.subRepOn S A) ∧
    ObeliskV6.Analysis.Information.StabiliserReduction.proj
            (ObeliskV6.Analysis.Information.PauliAreaLawN.subRepOn S A) *
          ObeliskV6.Analysis.Information.StabiliserReduction.proj
            (ObeliskV6.Analysis.Information.PauliAreaLawN.subRepOn S A) =
        ObeliskV6.Analysis.Information.StabiliserReduction.proj
          (ObeliskV6.Analysis.Information.PauliAreaLawN.subRepOn S A) ∧
      (ObeliskV6.Analysis.Information.StabiliserReduction.proj
            (ObeliskV6.Analysis.Information.PauliAreaLawN.subRepOn S A)).trace =
        2 ^ A.card / (↑(Fintype.card ↥(ObeliskV6.Analysis.Information.PauliAreaLawN.subGroupOn L A)) : ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.stabiliser_reduced_proj

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.zmod2_bit_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.zmod2_bit_mul

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.zmod2_bit_mul.{u_1} {R : Type u_1} [Monoid R] {M : R} (hM : M * M = 1)
  (a b : ZMod 2) : ((if a = 1 then M else 1) * if b = 1 then M else 1) = if a + b = 1 then M else 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.zmod2_bit_mul

/--
info: def ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis : {n : ℕ} →
  (d : ℕ) →
    (Fin d → ObeliskV6.Analysis.Information.AreaLawN.V n) → (Fin d → ZMod 2) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
fun {n : ℕ} (x : ℕ) (x_1 : Fin x → ObeliskV6.Analysis.Information.AreaLawN.V n) (x_2 : Fin x → ZMod 2) =>
  Nat.brecOn (motive := fun (x : ℕ) =>
    (Fin x → ObeliskV6.Analysis.Information.AreaLawN.V n) → (Fin x → ZMod 2) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x
    ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis._f x_1 x_2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.commute_foldCommBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.commute_foldCommBasis

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.commute_foldCommBasis {n : ℕ}
  (u : ObeliskV6.Analysis.Information.AreaLawN.V n) (d : ℕ) (f : Fin d → ObeliskV6.Analysis.Information.AreaLawN.V n)
  (c : Fin d → ZMod 2) :
  (∀ (k : Fin d),
      ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                ObeliskV6.Analysis.Information.AreaLawN.V n →
                  ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
              u :
            ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
          (f k) =
        0) →
    Commute (ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n u)
      (ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis d f c)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.commute_foldCommBasis

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_zero

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_zero {n : ℕ} (d : ℕ)
  (f : Fin d → ObeliskV6.Analysis.Information.AreaLawN.V n) :
  ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis d f 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_zero

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_add

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_add {n : ℕ} (d : ℕ)
  (f : Fin d → ObeliskV6.Analysis.Information.AreaLawN.V n) (c1 c2 : Fin d → ZMod 2) :
  (∀ (j k : Fin d),
      ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                ObeliskV6.Analysis.Information.AreaLawN.V n →
                  ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
              (f j) :
            ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
          (f k) =
        0) →
    ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis d f (c1 + c2) =
      ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis d f c1 *
        ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis d f c2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_add

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_word

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_word {n : ℕ} (d : ℕ)
  (f : Fin d → ObeliskV6.Analysis.Information.AreaLawN.V n) (c : Fin d → ZMod 2) :
  ∃ (s : ℂ),
    s ≠ 0 ∧
      ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis d f c =
        s • ObeliskV6.Analysis.Information.PauliAreaLawN.pauliWord n (∑ k : Fin d, c k • f k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.foldCommBasis_word

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.isotropic_nonempty_signedStabiliser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.isotropic_nonempty_signedStabiliser

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.isotropic_nonempty_signedStabiliser (n : ℕ)
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n))
  (hiso :
    ∀ v ∈ L,
      ∀ w ∈ L,
        ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                  ObeliskV6.Analysis.Information.AreaLawN.V n →
                    ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
                v :
              ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
            w =
          0) :
  Nonempty (ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.isotropic_nonempty_signedStabiliser

/--
info: 'ObeliskV6.Analysis.Information.PauliAreaLawN.lagrangian_cut_entropy_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PauliAreaLawN.lagrangian_cut_entropy_bits

/--
info: ObeliskV6.Analysis.Information.PauliAreaLawN.lagrangian_cut_entropy_bits (n : ℕ)
  (L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n))
  (hiso :
    ∀ v ∈ L,
      ∀ w ∈ L,
        ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                  ObeliskV6.Analysis.Information.AreaLawN.V n →
                    ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
                v :
              ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
            w =
          0)
  (hdim : Module.finrank (ZMod 2) ↥L = n) (A : Finset (Fin n)) :
  Nonempty (ObeliskV6.Analysis.Information.PauliAreaLawN.SignedStabiliser n L) ∧
    (↑A.card : ℤ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℤ) =
      (↑Aᶜ.card : ℤ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n Aᶜ)) : ℤ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PauliAreaLawN.lagrangian_cut_entropy_bits
