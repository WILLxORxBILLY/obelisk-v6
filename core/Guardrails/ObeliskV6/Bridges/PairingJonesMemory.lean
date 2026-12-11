import ObeliskV6.Bridges.PairingJonesMemory

/-! # Guard entries for `ObeliskV6.Bridges.PairingJonesMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingJonesMemory — `core/ObeliskV6/Bridges/PairingJonesMemory.lean` -/

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.memoryValue.{u} : {K : Type u} → [Lean.Grind.Field K] → K → K :=
fun {K : Type u} [Lean.Grind.Field K] (d : K) => 4 / (d * d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.memoryValue

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.secSquared.{u} : {K : Type u} →
  [inst : Lean.Grind.Field K] → ObeliskV6.Cited.JonesIndex.CosineSquares K → Nat → K :=
fun {K : Type u} [Lean.Grind.Field K] (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K) (k : Nat) =>
  1 / cosSq.value k
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.secSquared

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet.{u} : {K : Type u} → [Lean.Grind.Field K] → K → K :=
fun {K : Type u} [Lean.Grind.Field K] (d : K) => d * d * (d * d - 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet_eq_loop_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet_eq_loop_gram

/--
info: ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet_eq_loop_gram.{u} {K : Type u} [Lean.Grind.Field K] (d : K) :
  ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet d =
    d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₁ *
        d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₂ ObeliskV6.Bridges.PairingGram.p₂ -
      d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂ *
        d ^ ObeliskV6.Bridges.PairingGram.loops ObeliskV6.Bridges.PairingGram.p₁ ObeliskV6.Bridges.PairingGram.p₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet_eq_loop_gram

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet_ne_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet_ne_zero_iff

/--
info: ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet_ne_zero_iff.{u} {K : Type u} [Lean.Grind.Field K] (d : K)
  (hd : d ≠ 0) : ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet d ≠ 0 ↔ d * d ≠ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet_ne_zero_iff

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.memoryValue_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.memoryValue_ising

/--
info: ObeliskV6.Bridges.PairingJonesMemory.memoryValue_ising.{u} {K : Type u} [Lean.Grind.Field K] (d : K) (h : d * d = 2) :
  ObeliskV6.Bridges.PairingJonesMemory.memoryValue d = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.memoryValue_ising

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.secSquared_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.secSquared_four

/--
info: ObeliskV6.Bridges.PairingJonesMemory.secSquared_four.{u} {K : Type u} [Lean.Grind.Field K]
  (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K) : ObeliskV6.Bridges.PairingJonesMemory.secSquared cosSq 4 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.secSquared_four

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.MemorySpectrum.{u} : {K : Type u} →
  [inst : Lean.Grind.Field K] → [LE K] → [LT K] → ObeliskV6.Cited.JonesIndex.CosineSquares K → K → Prop :=
fun {K : Type u} [Lean.Grind.Field K] [LE K] [LT K] (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K) (I : K) =>
  0 < I ∧ I ≤ 1 ∨ ∃ (k : Nat), 4 ≤ k ∧ I = ObeliskV6.Bridges.PairingJonesMemory.secSquared cosSq k
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.MemorySpectrum

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.ConsistentTwoChannel.{u} : {K : Type u} →
  [Lean.Grind.Field K] → [LE K] → [LT K] → K → Prop :=
fun {K : Type u} [Lean.Grind.Field K] [LE K] [LT K] (d : K) =>
  0 < d ∧
    ObeliskV6.Bridges.PairingIsingPositivity.AllSizePositive d ∧
      ObeliskV6.Bridges.PairingJonesMemory.twoChannelDet d ≠ 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.ConsistentTwoChannel

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.memoryValue_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.memoryValue_continuous

/--
info: ObeliskV6.Bridges.PairingJonesMemory.memoryValue_continuous.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (d : K) (h : 4 ≤ d * d) :
  0 < ObeliskV6.Bridges.PairingJonesMemory.memoryValue d ∧ ObeliskV6.Bridges.PairingJonesMemory.memoryValue d ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.memoryValue_continuous

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.memorySpectrum_of_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.memorySpectrum_of_index

/--
info: ObeliskV6.Bridges.PairingJonesMemory.memorySpectrum_of_index.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K) (d : K) (hd : 0 < d) (hnd : d * d ≠ 1)
  (hindex : ObeliskV6.Cited.JonesIndex.AllowedIndex cosSq (d * d)) :
  ObeliskV6.Bridges.PairingJonesMemory.MemorySpectrum cosSq (ObeliskV6.Bridges.PairingJonesMemory.memoryValue d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.memorySpectrum_of_index

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.memory_quantization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.memory_quantization

/--
info: ObeliskV6.Bridges.PairingJonesMemory.memory_quantization.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K)
  (hJones :
    ObeliskV6.Cited.JonesIndex.PositivityRestriction ObeliskV6.Bridges.PairingIsingPositivity.AllSizePositive cosSq)
  (d : K) (h : ObeliskV6.Bridges.PairingJonesMemory.ConsistentTwoChannel d) :
  ObeliskV6.Bridges.PairingJonesMemory.MemorySpectrum cosSq (ObeliskV6.Bridges.PairingJonesMemory.memoryValue d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.memory_quantization

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.ising_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.ising_consistent

/--
info: ObeliskV6.Bridges.PairingJonesMemory.ising_consistent.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] (d : K) (hd : 0 < d) (hsq : d * d = 2) :
  ObeliskV6.Bridges.PairingJonesMemory.ConsistentTwoChannel d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.ising_consistent

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.ising_fourth_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.ising_fourth_level

/--
info: ObeliskV6.Bridges.PairingJonesMemory.ising_fourth_level.{u} {K : Type u} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K) (d : K) (hd : 0 < d) (hsq : d * d = 2) :
  ObeliskV6.Bridges.PairingJonesMemory.ConsistentTwoChannel d ∧
    ObeliskV6.Bridges.PairingJonesMemory.memoryValue d = 2 ∧
      ObeliskV6.Bridges.PairingJonesMemory.memoryValue d = ObeliskV6.Bridges.PairingJonesMemory.secSquared cosSq 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.ising_fourth_level

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.rational_channel_memory_quantization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.rational_channel_memory_quantization

/--
info: ObeliskV6.Bridges.PairingJonesMemory.rational_channel_memory_quantization
  (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares Rat)
  (hJones :
    ObeliskV6.Cited.JonesIndex.PositivityRestriction ObeliskV6.Bridges.PairingIsingPositivity.AllSizePositive cosSq)
  (d : Rat) (h : ObeliskV6.Bridges.PairingJonesMemory.ConsistentTwoChannel d)
  (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (hX : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality X)
  (hZ : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality Z)
  (hanti :
    ObeliskV6.Bridges.Information.MemoryInvariant.add (X.mul Z) (Z.mul X) =
      { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0,
        d := 2 * ObeliskV6.Bridges.PairingGram.gramC d }) :
  ObeliskV6.Bridges.PairingJonesMemory.MemorySpectrum cosSq (ObeliskV6.Bridges.Information.MemoryInvariant.inv X Z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.rational_channel_memory_quantization

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.channel_memory_squared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.channel_memory_squared

/--
info: ObeliskV6.Bridges.PairingJonesMemory.channel_memory_squared (index : Rat) (h0 : index ≠ 0) (h1 : index ≠ 1)
  (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (hX : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality X)
  (hZ : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality Z)
  (hanti :
    ObeliskV6.Bridges.Information.MemoryInvariant.add (X.mul Z) (Z.mul X) =
      { a := 2 * (2 / index - 1), b := 0, c := 0, d := 2 * (2 / index - 1) }) :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv X Z = 4 / index
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.channel_memory_squared

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.isingX : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.isingX

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.isingZ : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.isingZ

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.isingX_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.isingX_duality

/--
info: ObeliskV6.Bridges.PairingJonesMemory.isingX_duality :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.PairingJonesMemory.isingX
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.isingX_duality

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.isingZ_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.isingZ_duality

/--
info: ObeliskV6.Bridges.PairingJonesMemory.isingZ_duality :
  ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality ObeliskV6.Bridges.PairingJonesMemory.isingZ
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.isingZ_duality

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.ising_anticommutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.ising_anticommutator

/--
info: ObeliskV6.Bridges.PairingJonesMemory.ising_anticommutator :
  ObeliskV6.Bridges.Information.MemoryInvariant.add
      (ObeliskV6.Bridges.PairingJonesMemory.isingX.mul ObeliskV6.Bridges.PairingJonesMemory.isingZ)
      (ObeliskV6.Bridges.PairingJonesMemory.isingZ.mul ObeliskV6.Bridges.PairingJonesMemory.isingX) =
    { a := 0, b := 0, c := 0, d := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.ising_anticommutator

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.ising_channel_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.ising_channel_memory

/--
info: ObeliskV6.Bridges.PairingJonesMemory.ising_channel_memory :
  ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.PairingJonesMemory.isingX
      ObeliskV6.Bridges.PairingJonesMemory.isingZ =
    2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.ising_channel_memory

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.ising_channel_nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.ising_channel_nondegenerate

/--
info: ObeliskV6.Bridges.PairingJonesMemory.ising_channel_nondegenerate :
  ObeliskV6.Forms.HarmonicQuadruple.det
      (ObeliskV6.Bridges.Information.MemoryInvariant.sub ObeliskV6.Bridges.PairingJonesMemory.isingZ
        ObeliskV6.Bridges.PairingJonesMemory.isingX) =
    -2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.ising_channel_nondegenerate

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.channel_memory_quantization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.channel_memory_quantization

/--
info: ObeliskV6.Bridges.PairingJonesMemory.channel_memory_quantization {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K)
  (hJones :
    ObeliskV6.Cited.JonesIndex.PositivityRestriction ObeliskV6.Bridges.PairingIsingPositivity.AllSizePositive cosSq)
  (d : K) (h : ObeliskV6.Bridges.PairingJonesMemory.ConsistentTwoChannel d)
  (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 K) (hX : ObeliskV6.Bridges.PairingChannelMemory.Duality X)
  (hZ : ObeliskV6.Bridges.PairingChannelMemory.Duality Z)
  (hanti :
    ObeliskV6.Bridges.PairingChannelMemory.add (X.mul Z) (Z.mul X) =
      { a := 2 * (2 / (d * d) - 1), b := 0, c := 0, d := 2 * (2 / (d * d) - 1) }) :
  ObeliskV6.Bridges.PairingJonesMemory.MemorySpectrum cosSq (ObeliskV6.Bridges.PairingChannelMemory.invariant X Z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.channel_memory_quantization

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.pauliX : (K : Type) →
  [Lean.Grind.Field K] → ObeliskV6.Forms.HarmonicQuadruple.M2 K :=
fun (K : Type) [Lean.Grind.Field K] => { a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.pauliX

/--
info: def ObeliskV6.Bridges.PairingJonesMemory.pauliZ : (K : Type) →
  [Lean.Grind.Field K] → ObeliskV6.Forms.HarmonicQuadruple.M2 K :=
fun (K : Type) [Lean.Grind.Field K] => { a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingJonesMemory.pauliZ

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.pauliX_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.pauliX_duality

/--
info: ObeliskV6.Bridges.PairingJonesMemory.pauliX_duality (K : Type) [Lean.Grind.Field K] :
  ObeliskV6.Bridges.PairingChannelMemory.Duality (ObeliskV6.Bridges.PairingJonesMemory.pauliX K)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.pauliX_duality

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.pauliZ_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.pauliZ_duality

/--
info: ObeliskV6.Bridges.PairingJonesMemory.pauliZ_duality (K : Type) [Lean.Grind.Field K] :
  ObeliskV6.Bridges.PairingChannelMemory.Duality (ObeliskV6.Bridges.PairingJonesMemory.pauliZ K)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.pauliZ_duality

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.pauli_anticommutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.pauli_anticommutator

/--
info: ObeliskV6.Bridges.PairingJonesMemory.pauli_anticommutator (K : Type) [Lean.Grind.Field K] :
  ObeliskV6.Bridges.PairingChannelMemory.add
      ((ObeliskV6.Bridges.PairingJonesMemory.pauliX K).mul (ObeliskV6.Bridges.PairingJonesMemory.pauliZ K))
      ((ObeliskV6.Bridges.PairingJonesMemory.pauliZ K).mul (ObeliskV6.Bridges.PairingJonesMemory.pauliX K)) =
    { a := 0, b := 0, c := 0, d := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.pauli_anticommutator

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.pauli_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.pauli_separation

/--
info: ObeliskV6.Bridges.PairingJonesMemory.pauli_separation (K : Type) [Lean.Grind.Field K] :
  ObeliskV6.Bridges.PairingChannelMemory.det
      (ObeliskV6.Bridges.PairingChannelMemory.sub (ObeliskV6.Bridges.PairingJonesMemory.pauliZ K)
        (ObeliskV6.Bridges.PairingJonesMemory.pauliX K)) =
    -2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.pauli_separation

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.pauli_pairing_anticommutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.pauli_pairing_anticommutator

/--
info: ObeliskV6.Bridges.PairingJonesMemory.pauli_pairing_anticommutator (K : Type) [Lean.Grind.Field K]
  [Lean.Grind.IsCharP K 0] (d : K) (hsq : d * d = 2) :
  ObeliskV6.Bridges.PairingChannelMemory.add
      ((ObeliskV6.Bridges.PairingJonesMemory.pauliX K).mul (ObeliskV6.Bridges.PairingJonesMemory.pauliZ K))
      ((ObeliskV6.Bridges.PairingJonesMemory.pauliZ K).mul (ObeliskV6.Bridges.PairingJonesMemory.pauliX K)) =
    { a := 2 * (2 / (d * d) - 1), b := 0, c := 0, d := 2 * (2 / (d * d) - 1) }
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.pauli_pairing_anticommutator

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.pauli_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.pauli_memory

/--
info: ObeliskV6.Bridges.PairingJonesMemory.pauli_memory (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] :
  ObeliskV6.Bridges.PairingChannelMemory.invariant (ObeliskV6.Bridges.PairingJonesMemory.pauliX K)
      (ObeliskV6.Bridges.PairingJonesMemory.pauliZ K) =
    2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.pauli_memory

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.ising_exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.ising_exact_witness

/--
info: ObeliskV6.Bridges.PairingJonesMemory.ising_exact_witness :
  (∀ (m : Nat) (c : ObeliskV6.Bridges.PairingIsingPositivity.FormalSumK Obelisk.Readings.Pairing.PairingIsing.Scalar m),
      ObeliskV6.Bridges.PairingIsingPositivity.PositiveCone
        (ObeliskV6.Bridges.PairingIsingPositivity.loopGramAt Obelisk.Readings.Pairing.PairingIsing.Scalar.delta m c
          c)) ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.PairingJonesMemory.isingX
          ObeliskV6.Bridges.PairingJonesMemory.isingZ =
        2 ∧
      ObeliskV6.Forms.HarmonicQuadruple.det
          (ObeliskV6.Bridges.Information.MemoryInvariant.sub ObeliskV6.Bridges.PairingJonesMemory.isingZ
            ObeliskV6.Bridges.PairingJonesMemory.isingX) =
        -2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.ising_exact_witness

/--
info: 'ObeliskV6.Bridges.PairingJonesMemory.ising_all_size_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingJonesMemory.ising_all_size_memory

/--
info: ObeliskV6.Bridges.PairingJonesMemory.ising_all_size_memory {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  (cosSq : ObeliskV6.Cited.JonesIndex.CosineSquares K) (d : K) (hd : 0 < d) (hsq : d * d = 2) :
  ObeliskV6.Bridges.PairingJonesMemory.ConsistentTwoChannel d ∧
    ObeliskV6.Bridges.PairingChannelMemory.add
          ((ObeliskV6.Bridges.PairingJonesMemory.pauliX K).mul (ObeliskV6.Bridges.PairingJonesMemory.pauliZ K))
          ((ObeliskV6.Bridges.PairingJonesMemory.pauliZ K).mul (ObeliskV6.Bridges.PairingJonesMemory.pauliX K)) =
        { a := 2 * (2 / (d * d) - 1), b := 0, c := 0, d := 2 * (2 / (d * d) - 1) } ∧
      ObeliskV6.Bridges.PairingChannelMemory.invariant (ObeliskV6.Bridges.PairingJonesMemory.pauliX K)
            (ObeliskV6.Bridges.PairingJonesMemory.pauliZ K) =
          ObeliskV6.Bridges.PairingJonesMemory.memoryValue d ∧
        ObeliskV6.Bridges.PairingChannelMemory.invariant (ObeliskV6.Bridges.PairingJonesMemory.pauliX K)
            (ObeliskV6.Bridges.PairingJonesMemory.pauliZ K) =
          ObeliskV6.Bridges.PairingJonesMemory.secSquared cosSq 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingJonesMemory.ising_all_size_memory
