import ObeliskV6.Analysis.Memory.ReversibleArchitecture

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ReversibleArchitecture`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ReversibleArchitecture — `ObeliskV6/Analysis/Memory/ReversibleArchitecture.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate : ℝ → ℝ → ℝ → ℝ → Fin 3 → Fin 3 → ℝ :=
fun (p q ρ z : ℝ) => ![![1 - ρ * z / p, 0, ρ * z / p], ![0, 1 - ρ * (1 - z) / q, ρ * (1 - z) / q], ![z, 1 - z, 0]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate

/--
info: def ObeliskV6.Analysis.Memory.ReversibleArchitecture.lawOf : ℝ → ℝ → ℝ → Fin 3 → ℝ :=
fun (p q ρ : ℝ) => ![p, q, ρ]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReversibleArchitecture.lawOf

/--
info: 'ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_rows

/--
info: ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_rows (p q ρ z : ℝ) (i : Fin 3) :
  ∑ j : Fin 3, ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ z i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_rows

/--
info: 'ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_detailed_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_detailed_balance

/--
info: ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_detailed_balance (p q ρ z : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
  (i j : Fin 3) :
  ObeliskV6.Analysis.Memory.ReversibleArchitecture.lawOf p q ρ i *
      ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ z i j =
    ObeliskV6.Analysis.Memory.ReversibleArchitecture.lawOf p q ρ j *
      ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ z j i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_detailed_balance

/--
info: 'ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_stationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_stationary

/--
info: ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_stationary (p q ρ z : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (j : Fin 3) :
  ∑ i : Fin 3,
      ObeliskV6.Analysis.Memory.ReversibleArchitecture.lawOf p q ρ i *
        ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ z i j =
    ObeliskV6.Analysis.Memory.ReversibleArchitecture.lawOf p q ρ j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_stationary

/--
info: def ObeliskV6.Analysis.Memory.ReversibleArchitecture.tmul : (Fin 3 → Fin 3 → ℝ) →
  (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ :=
fun (S T : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) => ∑ k : Fin 3, S i k * T k j
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReversibleArchitecture.tmul

/--
info: 'ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_noncommute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_noncommute

/--
info: ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_noncommute (p q ρ z w : ℝ) (hp : p ≠ 0) (hρ : ρ ≠ 0)
  (hzw : z ≠ w) :
  ObeliskV6.Analysis.Memory.ReversibleArchitecture.tmul (ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ z)
      (ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ w) ≠
    ObeliskV6.Analysis.Memory.ReversibleArchitecture.tmul
      (ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ w)
      (ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ z)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate_noncommute

/--
info: def ObeliskV6.Analysis.Memory.ReversibleArchitecture.Minimiser : ℝ →
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model → Prop :=
fun (a : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) =>
  ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M ∧
    ObeliskV6.Analysis.Memory.BoundaryMemory.err a (1 / √3 / a) (1 / 2) M =
      ObeliskV6.Analysis.Memory.BoundaryMemory.dist a (1 / √3 / a) (1 / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReversibleArchitecture.Minimiser

/--
info: def ObeliskV6.Analysis.Memory.ReversibleArchitecture.GateClassification : Prop :=
∀ (a : ℝ),
  377 / 500 ≤ a →
    a ≤ 383 / 500 →
      ∃ (p : ℝ) (q : ℝ) (ρ : ℝ) (zU : ℝ) (zV : ℝ),
        0 < p ∧
          0 < q ∧
            0 < ρ ∧
              p + q + ρ = 1 ∧
                zU ≠ zV ∧
                  ∀ (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model),
                    ObeliskV6.Analysis.Memory.ReversibleArchitecture.Minimiser a M →
                      ∃ (σ : Equiv.Perm (Fin 3)),
                        (∀ (i j : Fin 3),
                            M.U ((σ : Fin 3 → Fin 3) i) ((σ : Fin 3 → Fin 3) j) =
                              ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ zU i j) ∧
                          ∀ (i j : Fin 3),
                            M.V ((σ : Fin 3 → Fin 3) i) ((σ : Fin 3 → Fin 3) j) =
                              ObeliskV6.Analysis.Memory.ReversibleArchitecture.tgate p q ρ zV i j
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReversibleArchitecture.GateClassification

/--
info: 'ObeliskV6.Analysis.Memory.ReversibleArchitecture.minimisers_reversible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReversibleArchitecture.minimisers_reversible

/--
info: ObeliskV6.Analysis.Memory.ReversibleArchitecture.minimisers_reversible
  (hcert : ObeliskV6.Analysis.Memory.ReversibleArchitecture.GateClassification) (a : ℝ) (h1 : 377 / 500 ≤ a)
  (h2 : a ≤ 383 / 500) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (hM : ObeliskV6.Analysis.Memory.ReversibleArchitecture.Minimiser a M) :
  ∃ (π : Fin 3 → ℝ),
    (∀ (i : Fin 3), 0 < π i) ∧
      ∑ i : Fin 3, π i = 1 ∧
        (∀ (i j : Fin 3), π i * M.U i j = π j * M.U j i) ∧
          (∀ (i j : Fin 3), π i * M.V i j = π j * M.V j i) ∧
            (∀ (j : Fin 3), ∑ i : Fin 3, π i * M.U i j = π j) ∧
              (∀ (j : Fin 3), ∑ i : Fin 3, π i * M.V i j = π j) ∧
                (fun (i j : Fin 3) => ∑ k : Fin 3, M.U i k * M.V k j) ≠ fun (i j : Fin 3) =>
                  ∑ k : Fin 3, M.V i k * M.U k j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReversibleArchitecture.minimisers_reversible
