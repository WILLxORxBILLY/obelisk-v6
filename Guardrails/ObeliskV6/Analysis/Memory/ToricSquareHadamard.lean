import ObeliskV6.Analysis.Memory.ToricSquareHadamard

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ToricSquareHadamard`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ToricSquareHadamard — `ObeliskV6/Analysis/Memory/ToricSquareHadamard.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.ToricSquareHadamard.natToG : ℕ × ℕ → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (p : ℕ × ℕ) => (p.2 % 2 == 1, p.1 % 2 == 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ToricSquareHadamard.natToG

/--
info: def ObeliskV6.Analysis.Memory.ToricSquareHadamard.packNat : ℕ × ℕ → ℕ × ℕ → ℕ :=
fun (x y : ℕ × ℕ) =>
  ObeliskV6.Bridges.ToricSquare.pack (ObeliskV6.Analysis.Memory.ToricSquareHadamard.natToG x)
    (ObeliskV6.Analysis.Memory.ToricSquareHadamard.natToG y)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ToricSquareHadamard.packNat

/--
info: def ObeliskV6.Analysis.Memory.ToricSquareHadamard.prodSquare : List (ℕ × ℕ) → List ℕ :=
fun (S : List (ℕ × ℕ)) =>
  List.flatMap
    (fun (x : ℕ × ℕ) => List.map (fun (y : ℕ × ℕ) => ObeliskV6.Analysis.Memory.ToricSquareHadamard.packNat x y) S) S
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ToricSquareHadamard.prodSquare

/--
info: 'ObeliskV6.Analysis.Memory.ToricSquareHadamard.hadamard_supports_in_magic_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ToricSquareHadamard.hadamard_supports_in_magic_square

/--
info: ObeliskV6.Analysis.Memory.ToricSquareHadamard.hadamard_supports_in_magic_square {V : Fin 4 → Fin 3 → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  (∃ (ℓ : Fin 4 → Option (Fin 3)),
      Function.Bijective ℓ ∧
        ℓ 0 = none ∧
          ∀ (j : Fin 4) (k : Fin 3),
            V j k * V 0 k = 1 ↔
              ObeliskV6.Analysis.Memory.HadamardToric.anyon (ℓ j) ∈
                ObeliskV6.Analysis.Memory.HadamardToric.trivialWith
                  (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some k))) ∧
    ObeliskV6.Bridges.ManyCells.isort
          (ObeliskV6.Analysis.Memory.ToricSquareHadamard.prodSquare
            (ObeliskV6.Analysis.Memory.HadamardToric.trivialWith
              (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0)))) =
        [0, 4, 8, 12] ∧
      ObeliskV6.Bridges.ManyCells.isort
            (ObeliskV6.Analysis.Memory.ToricSquareHadamard.prodSquare
              (ObeliskV6.Analysis.Memory.HadamardToric.trivialWith
                (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 1)))) =
          [0, 1, 2, 3] ∧
        ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains
              (ObeliskV6.Bridges.ManyCells.isort
                (ObeliskV6.Analysis.Memory.ToricSquareHadamard.prodSquare
                  (ObeliskV6.Analysis.Memory.HadamardToric.trivialWith
                    (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0))))) =
            true ∧
          ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.contains
                (ObeliskV6.Bridges.ManyCells.isort
                  (ObeliskV6.Analysis.Memory.ToricSquareHadamard.prodSquare
                    (ObeliskV6.Analysis.Memory.HadamardToric.trivialWith
                      (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 1))))) =
              true ∧
            ((ObeliskV6.Analysis.Memory.ToricSquareHadamard.prodSquare
                    (ObeliskV6.Analysis.Memory.HadamardToric.trivialWith
                      (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0)))).all
                fun (v : ℕ) =>
                ObeliskV6.Bridges.Games.SquareCocycle.beta v v == false &&
                  (ObeliskV6.Analysis.Memory.ToricSquareHadamard.prodSquare
                        (ObeliskV6.Analysis.Memory.HadamardToric.trivialWith
                          (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0)))).all
                    fun (w : ℕ) =>
                    (ObeliskV6.Bridges.Games.SquareCocycle.beta v w ^^
                        ObeliskV6.Bridges.Games.SquareCocycle.beta w v) ==
                      false) =
              true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ToricSquareHadamard.hadamard_supports_in_magic_square

/--
info: def ObeliskV6.Analysis.Memory.ToricSquareHadamard.anyonPhase : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Forms.Gauss.GQ :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  if (ObeliskV6.Bridges.ToricDatum.toricDatum.qA a == 0) = true then 1 else ObeliskV6.Forms.Gauss.GQ.I
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ToricSquareHadamard.anyonPhase

/--
info: def ObeliskV6.Analysis.Memory.ToricSquareHadamard.anyonInv : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Forms.Gauss.GQ :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => (ObeliskV6.Analysis.Memory.ToricSquareHadamard.anyonPhase a).conj
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ToricSquareHadamard.anyonInv

/--
info: def ObeliskV6.Analysis.Memory.ToricSquareHadamard.spinSignGQ : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Forms.Gauss.GQ :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Forms.Hermitian.rq (1 - 2 * (↑(ObeliskV6.Bridges.ToricDatum.toricDatum.qA a) : ℚ))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ToricSquareHadamard.spinSignGQ

/--
info: 'ObeliskV6.Analysis.Memory.ToricSquareHadamard.crossing_hopf_matches_toric_spin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ToricSquareHadamard.crossing_hopf_matches_toric_spin

/--
info: ObeliskV6.Analysis.Memory.ToricSquareHadamard.crossing_hopf_matches_toric_spin (a : ObeliskV6.Cocycles.Z2xZ2.G) :
  have A := ObeliskV6.Analysis.Memory.ToricSquareHadamard.anyonPhase a;
  have B := ObeliskV6.Analysis.Memory.ToricSquareHadamard.anyonInv a;
  A * B = 1 ∧
    A * A = ObeliskV6.Analysis.Memory.ToricSquareHadamard.spinSignGQ a ∧
      ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B)
          (ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
            (ObeliskV6.Fusion.Crossing.cross A B)) =
        ObeliskV6.Analysis.Memory.ToricSquareHadamard.spinSignGQ a *
          ObeliskV6.Fusion.Crossing.close2 (ObeliskV6.Fusion.Crossing.loop A B) ObeliskV6.Fusion.Crossing.Two.unit
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ToricSquareHadamard.crossing_hopf_matches_toric_spin

/--
info: def ObeliskV6.Analysis.Memory.ToricSquareHadamard.braidRat : Fin 2 → Fin 2 → ℚ :=
fun (a b : Fin 2) =>
  if
      ObeliskV6.Analysis.Memory.HadamardToric.pairBit
          (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some ⟨(↑a : ℕ), ⋯⟩))
          (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some ⟨(↑b : ℕ), ⋯⟩)) =
        0 then
    1
  else -1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ToricSquareHadamard.braidRat

/--
info: 'ObeliskV6.Analysis.Memory.ToricSquareHadamard.holonomy_monodromy_is_toric_braid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ToricSquareHadamard.holonomy_monodromy_is_toric_braid

/--
info: ObeliskV6.Analysis.Memory.ToricSquareHadamard.holonomy_monodromy_is_toric_braid (a b : Fin 2) :
  (↑(ObeliskV6.Analysis.Memory.ToricSquareHadamard.braidRat a b) : ℝ) =
      ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some ⟨(↑a : ℕ), ⋯⟩))
        (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some ⟨(↑b : ℕ), ⋯⟩)) ∧
    have H :=
      ObeliskV6.Bridges.SelfDualHolonomy.mat
        (ObeliskV6.Bridges.SelfDualHolonomy.app
          (ObeliskV6.Bridges.MemoryHolonomy.embed
            ((ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality a).mul
              (ObeliskV6.Analysis.Memory.ToricAnyonMemory.bosonDuality b))));
    ObeliskV6.Forms.HarmonicQuadruple.M2.mul H H =
      ObeliskV6.Forms.Hermitian.smulM
        (ObeliskV6.Forms.Hermitian.rq (ObeliskV6.Analysis.Memory.ToricSquareHadamard.braidRat a b))
        ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ToricSquareHadamard.holonomy_monodromy_is_toric_braid
