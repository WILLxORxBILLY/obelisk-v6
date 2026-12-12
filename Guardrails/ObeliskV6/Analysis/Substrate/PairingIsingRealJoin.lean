import ObeliskV6.Analysis.Substrate.PairingIsingRealJoin

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingIsingRealJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingIsingRealJoin — `ObeliskV6/Analysis/Substrate/PairingIsingRealJoin.lean` -/

/--
info: def Obelisk.Substrate.PairingIsingReal.realOf : Obelisk.Readings.Pairing.PairingIsing.Scalar → ℝ :=
fun (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) => (↑a.rat : ℝ) + (↑a.root : ℝ) * √2
-/
#guard_msgs in
#print Obelisk.Substrate.PairingIsingReal.realOf

/--
info: 'Obelisk.Substrate.PairingIsingReal.sqrt_two_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.sqrt_two_mul_self

/--
info: Obelisk.Substrate.PairingIsingReal.sqrt_two_mul_self : √2 * √2 = 2
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.sqrt_two_mul_self

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_add

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_add (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Substrate.PairingIsingReal.realOf (a + b) =
    Obelisk.Substrate.PairingIsingReal.realOf a + Obelisk.Substrate.PairingIsingReal.realOf b
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_add

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_mul

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_mul (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Substrate.PairingIsingReal.realOf (a * b) =
    Obelisk.Substrate.PairingIsingReal.realOf a * Obelisk.Substrate.PairingIsingReal.realOf b
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_mul

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_neg

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_neg (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Substrate.PairingIsingReal.realOf (-a) = -Obelisk.Substrate.PairingIsingReal.realOf a
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_neg

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_sub

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_sub (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Substrate.PairingIsingReal.realOf (a - b) =
    Obelisk.Substrate.PairingIsingReal.realOf a - Obelisk.Substrate.PairingIsingReal.realOf b
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_sub

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_zero

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_zero : Obelisk.Substrate.PairingIsingReal.realOf 0 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_zero

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_one

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_one : Obelisk.Substrate.PairingIsingReal.realOf 1 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_one

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_pow

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_pow (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (k : ℕ) :
  Obelisk.Substrate.PairingIsingReal.realOf (a ^ k) = Obelisk.Substrate.PairingIsingReal.realOf a ^ k
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_pow

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_delta

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_delta :
  Obelisk.Substrate.PairingIsingReal.realOf Obelisk.Readings.Pairing.PairingIsing.Scalar.delta = √2
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_delta

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_invDelta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_invDelta

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_invDelta :
  Obelisk.Substrate.PairingIsingReal.realOf Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta = √2 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_invDelta

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_metricWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_metricWeight

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_metricWeight (m : ℕ) :
  Obelisk.Substrate.PairingIsingReal.realOf (Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight m) = (√2 / 2) ^ m
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_metricWeight

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_injective

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_injective : Function.Injective Obelisk.Substrate.PairingIsingReal.realOf
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_injective

/--
info: 'Obelisk.Substrate.PairingIsingReal.realOf_cubeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realOf_cubeSum

/--
info: Obelisk.Substrate.PairingIsingReal.realOf_cubeSum (n : ℕ)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Substrate.PairingIsingReal.realOf (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n f) =
    ∑ x : Obelisk.Readings.Pairing.PairingIsing.Cube n, Obelisk.Substrate.PairingIsingReal.realOf (f x)
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realOf_cubeSum

/--
info: def Obelisk.Substrate.PairingIsingReal.weight : ℕ → ℝ :=
fun (n : ℕ) => (√2 / 2) ^ (n + 1)
-/
#guard_msgs in
#print Obelisk.Substrate.PairingIsingReal.weight

/--
info: 'Obelisk.Substrate.PairingIsingReal.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.weight_pos

/--
info: Obelisk.Substrate.PairingIsingReal.weight_pos (n : ℕ) : 0 < Obelisk.Substrate.PairingIsingReal.weight n
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.weight_pos

/--
info: def Obelisk.Substrate.PairingIsingReal.realState : (n : ℕ) →
  ObeliskV6.Bridges.PairingIsingLinear.Matching n → Obelisk.Readings.Pairing.PairingIsing.Cube n → ℝ :=
fun (n : ℕ) (p : ObeliskV6.Bridges.PairingIsingLinear.Matching n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Substrate.PairingIsingReal.realOf (ObeliskV6.Bridges.PairingIsingLinear.state n p x)
-/
#guard_msgs in
#print Obelisk.Substrate.PairingIsingReal.realState

/--
info: 'Obelisk.Substrate.PairingIsingReal.sqrt_two_pow_loops' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.sqrt_two_pow_loops

/--
info: Obelisk.Substrate.PairingIsingReal.sqrt_two_pow_loops (n : ℕ) (p q : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  √2 ^ ObeliskV6.Bridges.PairingGram.loops p.raw q.raw =
    Obelisk.Substrate.PairingIsingReal.weight n *
      ∑ x : Obelisk.Readings.Pairing.PairingIsing.Cube n,
        Obelisk.Substrate.PairingIsingReal.realState n p x * Obelisk.Substrate.PairingIsingReal.realState n q x
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.sqrt_two_pow_loops

/--
info: def Obelisk.Substrate.PairingIsingReal.realGram.{u_1} : {ι : Type u_1} →
  (n : ℕ) → (ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) → Matrix ι ι ℝ :=
fun {ι : Type u_1} (n : ℕ) (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) =>
  (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) fun (i j : ι) => √2 ^ ObeliskV6.Bridges.PairingGram.loops (P i).raw (P j).raw
-/
#guard_msgs in
#print Obelisk.Substrate.PairingIsingReal.realGram

/--
info: def Obelisk.Substrate.PairingIsingReal.coordMatrix.{u_1} : {ι : Type u_1} →
  (n : ℕ) →
    (ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) → Matrix (Obelisk.Readings.Pairing.PairingIsing.Cube n) ι ℝ :=
fun {ι : Type u_1} (n : ℕ) (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) =>
  (Matrix.of :
      (Obelisk.Readings.Pairing.PairingIsing.Cube n → ι → ℝ) →
        Matrix (Obelisk.Readings.Pairing.PairingIsing.Cube n) ι ℝ)
    fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (i : ι) =>
    √(Obelisk.Substrate.PairingIsingReal.weight n) * Obelisk.Substrate.PairingIsingReal.realState n (P i) x
-/
#guard_msgs in
#print Obelisk.Substrate.PairingIsingReal.coordMatrix

/--
info: 'Obelisk.Substrate.PairingIsingReal.realGram_eq_transpose_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realGram_eq_transpose_mul

/--
info: Obelisk.Substrate.PairingIsingReal.realGram_eq_transpose_mul.{u_1} {ι : Type u_1} (n : ℕ)
  (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  Obelisk.Substrate.PairingIsingReal.realGram n P =
    (Obelisk.Substrate.PairingIsingReal.coordMatrix n P).transpose * Obelisk.Substrate.PairingIsingReal.coordMatrix n P
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realGram_eq_transpose_mul

/--
info: 'Obelisk.Substrate.PairingIsingReal.realGram_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realGram_posSemidef

/--
info: Obelisk.Substrate.PairingIsingReal.realGram_posSemidef.{u_1} {ι : Type u_1} [Fintype ι] (n : ℕ)
  (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  (Obelisk.Substrate.PairingIsingReal.realGram n P).PosSemidef
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realGram_posSemidef

/--
info: 'Obelisk.Substrate.PairingIsingReal.realGram_quadratic_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realGram_quadratic_nonneg

/--
info: Obelisk.Substrate.PairingIsingReal.realGram_quadratic_nonneg.{u_1} {ι : Type u_1} [Fintype ι] (n : ℕ)
  (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) (c : ι → ℝ) :
  0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * √2 ^ ObeliskV6.Bridges.PairingGram.loops (P i).raw (P j).raw
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realGram_quadratic_nonneg

/--
info: 'Obelisk.Substrate.PairingIsingReal.realGram_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realGram_rank_le

/--
info: Obelisk.Substrate.PairingIsingReal.realGram_rank_le.{u_1} {ι : Type u_1} [Fintype ι] (n : ℕ)
  (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  (Obelisk.Substrate.PairingIsingReal.realGram n P).rank ≤ 2 ^ n
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realGram_rank_le

/--
info: 'Obelisk.Substrate.PairingIsingReal.realize_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realize_mem_span

/--
info: Obelisk.Substrate.PairingIsingReal.realize_mem_span.{u_1} {ι : Type u_1} (n : ℕ)
  (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n) (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n)
  (hc : ∀ ap ∈ c, ∃ (i : ι), P i = ap.2) :
  (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      Obelisk.Substrate.PairingIsingReal.realOf (ObeliskV6.Bridges.PairingIsingLinear.realize n c x)) ∈
    Submodule.span ℝ (Set.range (Obelisk.Substrate.PairingIsingReal.coordMatrix n P).col)
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realize_mem_span

/--
info: 'Obelisk.Substrate.PairingIsingReal.span_cols_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.span_cols_eq_top

/--
info: Obelisk.Substrate.PairingIsingReal.span_cols_eq_top.{u_1} {ι : Type u_1} (n : ℕ)
  (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n)
  (hP :
    ∀ (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n),
      ∃ (i : ι), P i = ObeliskV6.Bridges.PairingIsingRank.intervalMatching n s) :
  Submodule.span ℝ (Set.range (Obelisk.Substrate.PairingIsingReal.coordMatrix n P).col) = ⊤
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.span_cols_eq_top

/--
info: 'Obelisk.Substrate.PairingIsingReal.realGram_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.realGram_rank

/--
info: Obelisk.Substrate.PairingIsingReal.realGram_rank.{u_1} {ι : Type u_1} [Fintype ι] (n : ℕ)
  (P : ι → ObeliskV6.Bridges.PairingIsingLinear.Matching n)
  (hP :
    ∀ (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n),
      ∃ (i : ι), P i = ObeliskV6.Bridges.PairingIsingRank.intervalMatching n s) :
  (Obelisk.Substrate.PairingIsingReal.realGram n P).rank = 2 ^ n
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.realGram_rank

/--
info: def Obelisk.Substrate.PairingIsingReal.intervalFamily : (n : ℕ) →
  Obelisk.Readings.Pairing.PairingIsing.Cube n → ObeliskV6.Bridges.PairingIsingLinear.Matching n :=
fun (n : ℕ) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  ObeliskV6.Bridges.PairingIsingRank.intervalMatching n (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#print Obelisk.Substrate.PairingIsingReal.intervalFamily

/--
info: 'Obelisk.Substrate.PairingIsingReal.intervalFamily_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.intervalFamily_complete

/--
info: Obelisk.Substrate.PairingIsingReal.intervalFamily_complete (n : ℕ)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ∃ (x : Obelisk.Readings.Pairing.PairingIsing.Cube n),
    Obelisk.Substrate.PairingIsingReal.intervalFamily n x = ObeliskV6.Bridges.PairingIsingRank.intervalMatching n s
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.intervalFamily_complete

/--
info: 'Obelisk.Substrate.PairingIsingReal.intervalGram_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.intervalGram_posDef

/--
info: Obelisk.Substrate.PairingIsingReal.intervalGram_posDef (n : ℕ) :
  (Obelisk.Substrate.PairingIsingReal.realGram n (Obelisk.Substrate.PairingIsingReal.intervalFamily n)).PosDef
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.intervalGram_posDef

/--
info: def Obelisk.Substrate.PairingIsingReal.m₁ : ObeliskV6.Bridges.PairingIsingLinear.Matching 1 :=
{ raw := ObeliskV6.Bridges.PairingGram.p₁, valid := Obelisk.Substrate.PairingIsingReal.m₁._proof_1,
  nc := Obelisk.Substrate.PairingIsingReal.m₁._proof_2, size := Obelisk.Substrate.PairingIsingReal.m₁._proof_3 }
-/
#guard_msgs in
#print Obelisk.Substrate.PairingIsingReal.m₁

/--
info: def Obelisk.Substrate.PairingIsingReal.m₂ : ObeliskV6.Bridges.PairingIsingLinear.Matching 1 :=
{ raw := ObeliskV6.Bridges.PairingGram.p₂, valid := Obelisk.Substrate.PairingIsingReal.m₂._proof_1,
  nc := Obelisk.Substrate.PairingIsingReal.m₂._proof_2, size := Obelisk.Substrate.PairingIsingReal.m₂._proof_3 }
-/
#guard_msgs in
#print Obelisk.Substrate.PairingIsingReal.m₂

/--
info: 'Obelisk.Substrate.PairingIsingReal.twoCell_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.twoCell_posDef

/--
info: Obelisk.Substrate.PairingIsingReal.twoCell_posDef :
  (Obelisk.Substrate.PairingIsingReal.realGram 1
      ![Obelisk.Substrate.PairingIsingReal.m₁, Obelisk.Substrate.PairingIsingReal.m₂]).PosDef
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.twoCell_posDef

/--
info: 'Obelisk.Substrate.PairingIsingReal.twoCell_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.PairingIsingReal.twoCell_constant

/--
info: Obelisk.Substrate.PairingIsingReal.twoCell_constant : Obelisk.Substrate.gramCReal √2 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.PairingIsingReal.twoCell_constant
