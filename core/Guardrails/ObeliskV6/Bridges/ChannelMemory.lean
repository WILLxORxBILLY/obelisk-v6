import ObeliskV6.Bridges.ChannelMemory

/-! # Guard entries for `ObeliskV6.Bridges.ChannelMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ChannelMemory — `core/ObeliskV6/Bridges/ChannelMemory.lean` -/

/--
info: 'ObeliskV6.Bridges.ChannelMemory.trace_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChannelMemory.trace_comm

/--
info: ObeliskV6.Bridges.ChannelMemory.trace_comm (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.Information.MemoryInvariant.trace (A.mul B) =
    ObeliskV6.Bridges.Information.MemoryInvariant.trace (B.mul A)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChannelMemory.trace_comm

/--
info: 'ObeliskV6.Bridges.ChannelMemory.anticomm_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChannelMemory.anticomm_trace

/--
info: ObeliskV6.Bridges.ChannelMemory.anticomm_trace (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (c : Rat)
  (h :
    ObeliskV6.Bridges.Information.MemoryInvariant.add (X.mul Z) (Z.mul X) =
      { a := 2 * c, b := 0, c := 0, d := 2 * c }) :
  ObeliskV6.Bridges.Information.MemoryInvariant.g X Z = c
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChannelMemory.anticomm_trace

/--
info: 'ObeliskV6.Bridges.ChannelMemory.channel_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChannelMemory.channel_memory

/--
info: ObeliskV6.Bridges.ChannelMemory.channel_memory (d : Rat) (hd : d ≠ 0) (X Z : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hX : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality X)
  (hZ : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality Z)
  (hanti :
    ObeliskV6.Bridges.Information.MemoryInvariant.add (X.mul Z) (Z.mul X) =
      { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0,
        d := 2 * ObeliskV6.Bridges.PairingGram.gramC d })
  (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g X Z ≠ 1) :
  ObeliskV6.Bridges.Information.MemoryInvariant.g X Z = ObeliskV6.Bridges.PairingGram.gramC d ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.inv X Z = 4 / d ^ 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChannelMemory.channel_memory

/--
info: 'ObeliskV6.Bridges.ChannelMemory.two_cell_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChannelMemory.two_cell_value

/--
info: ObeliskV6.Bridges.ChannelMemory.two_cell_value (d : Rat) (hd : d ≠ 0) :
  ObeliskV6.Bridges.PairingGram.det
        (ObeliskV6.Bridges.PairingGram.gram d [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]) =
      0 ↔
    4 / d ^ 2 = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChannelMemory.two_cell_value

/--
info: 'ObeliskV6.Bridges.ChannelMemory.three_cell_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChannelMemory.three_cell_value

/--
info: ObeliskV6.Bridges.ChannelMemory.three_cell_value (d : Rat) (hd : 0 < d) :
  ObeliskV6.Bridges.PairingGram.det
        (ObeliskV6.Bridges.PairingGram.gram d (ObeliskV6.Bridges.PairingGram.ncPairings 6)) =
      0 ↔
    4 / d ^ 2 = 4 ∨ 4 / d ^ 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChannelMemory.three_cell_value
