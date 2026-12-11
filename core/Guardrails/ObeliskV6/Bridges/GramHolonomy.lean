import ObeliskV6.Bridges.GramHolonomy

/-! # Guard entries for `ObeliskV6.Bridges.GramHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.GramHolonomy — `core/ObeliskV6/Bridges/GramHolonomy.lean` -/

/--
info: 'ObeliskV6.Bridges.GramHolonomy.channel_holonomy_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.channel_holonomy_trace

/--
info: ObeliskV6.Bridges.GramHolonomy.channel_holonomy_trace (d : Rat) (hd : d ≠ 0) (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hanti :
    ObeliskV6.Bridges.Information.MemoryInvariant.add (A.matrix.mul B.matrix) (B.matrix.mul A.matrix) =
      { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0,
        d := 2 * ObeliskV6.Bridges.PairingGram.gramC d }) :
  ObeliskV6.Bridges.SelfDualHolonomy.mat
        (ObeliskV6.Bridges.SelfDualHolonomy.app (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix))) =
      ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix) ∧
    (∀ (v : Rat × Rat),
        ObeliskV6.Bridges.SharedPortMemory.loop (ObeliskV6.Bridges.SharedPortMemory.ap A)
            (ObeliskV6.Bridges.SharedPortMemory.ap B) v =
          ObeliskV6.Bridges.Information.PortCost.mv (A.matrix.mul B.matrix) v) ∧
      (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).a.re +
            (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).d.re =
          2 * ObeliskV6.Bridges.PairingGram.gramC d ∧
        2 * ObeliskV6.Bridges.PairingGram.gramC d = 4 / d ^ 2 - 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.channel_holonomy_trace

/--
info: 'ObeliskV6.Bridges.GramHolonomy.two_cell_gram_iff_holonomy_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.two_cell_gram_iff_holonomy_trace

/--
info: ObeliskV6.Bridges.GramHolonomy.two_cell_gram_iff_holonomy_trace (d : Rat) (hd : d ≠ 0)
  (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hanti :
    ObeliskV6.Bridges.Information.MemoryInvariant.add (A.matrix.mul B.matrix) (B.matrix.mul A.matrix) =
      { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0,
        d := 2 * ObeliskV6.Bridges.PairingGram.gramC d }) :
  ObeliskV6.Bridges.PairingGram.det
        (ObeliskV6.Bridges.PairingGram.gram d [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]) =
      0 ↔
    (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).a.re +
        (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).d.re =
      2
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.two_cell_gram_iff_holonomy_trace

/--
info: 'ObeliskV6.Bridges.GramHolonomy.three_cell_gram_iff_holonomy_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.three_cell_gram_iff_holonomy_trace

/--
info: ObeliskV6.Bridges.GramHolonomy.three_cell_gram_iff_holonomy_trace (d : Rat) (hd : 0 < d)
  (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hanti :
    ObeliskV6.Bridges.Information.MemoryInvariant.add (A.matrix.mul B.matrix) (B.matrix.mul A.matrix) =
      { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0,
        d := 2 * ObeliskV6.Bridges.PairingGram.gramC d }) :
  ObeliskV6.Bridges.PairingGram.det
        (ObeliskV6.Bridges.PairingGram.gram d (ObeliskV6.Bridges.PairingGram.ncPairings 6)) =
      0 ↔
    (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).a.re +
          (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).d.re =
        2 ∨
      (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).a.re +
          (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).d.re =
        0
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.three_cell_gram_iff_holonomy_trace

/--
info: def ObeliskV6.Bridges.GramHolonomy.chanX : Rat → ObeliskV6.Forms.Traceless.Traceless :=
fun (d : Rat) =>
  { a := ObeliskV6.Bridges.PairingGram.gramC d, b := 1,
    c := 1 - ObeliskV6.Bridges.PairingGram.gramC d * ObeliskV6.Bridges.PairingGram.gramC d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.GramHolonomy.chanX

/--
info: 'ObeliskV6.Bridges.GramHolonomy.chanX_realizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.chanX_realizes

/--
info: ObeliskV6.Bridges.GramHolonomy.chanX_realizes (d : Rat) :
  (ObeliskV6.Bridges.GramHolonomy.chanX d).sq = 1 ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.add
        (ObeliskV6.Bridges.SpinBoundary.tZ.matrix.mul (ObeliskV6.Bridges.GramHolonomy.chanX d).matrix)
        ((ObeliskV6.Bridges.GramHolonomy.chanX d).matrix.mul ObeliskV6.Bridges.SpinBoundary.tZ.matrix) =
      { a := 2 * ObeliskV6.Bridges.PairingGram.gramC d, b := 0, c := 0, d := 2 * ObeliskV6.Bridges.PairingGram.gramC d }
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.chanX_realizes

/--
info: def ObeliskV6.Bridges.GramHolonomy.reflLoop : Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (d : Rat) =>
  ObeliskV6.Bridges.SpinBoundary.tZ.matrix.mul
    { a := 0, b := 1, c := ObeliskV6.Bridges.PairingGram.gramC d * ObeliskV6.Bridges.PairingGram.gramC d - 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.GramHolonomy.reflLoop

/--
info: 'ObeliskV6.Bridges.GramHolonomy.reflLoop_sq_gram_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.reflLoop_sq_gram_two

/--
info: ObeliskV6.Bridges.GramHolonomy.reflLoop_sq_gram_two (d : Rat) (hd : d ≠ 0) :
  (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.GramHolonomy.reflLoop d)).sq =
    2 / d ^ 2 * (2 / d ^ 2) * (d ^ 2 - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.reflLoop_sq_gram_two

/--
info: 'ObeliskV6.Bridges.GramHolonomy.reflLoop_port_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.reflLoop_port_iff

/--
info: ObeliskV6.Bridges.GramHolonomy.reflLoop_port_iff (d : Rat) (hd : d ≠ 0) :
  (∃ (u : Rat),
      ∃ (w : Rat),
        ObeliskV6.Forms.SquareClass.IsPort
          (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.GramHolonomy.reflLoop d)) u w) ↔
    ObeliskV6.Forms.SquareClass.IsSquare (d ^ 2 - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.reflLoop_port_iff

/--
info: def ObeliskV6.Bridges.GramHolonomy.isingProbe : Rat → ObeliskV6.Forms.SquareClass.T Rat :=
fun (d : Rat) => { a := 0, b := d, c := -(d * ObeliskV6.Bridges.PairingGram.gramC d) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.GramHolonomy.isingProbe

/--
info: 'ObeliskV6.Bridges.GramHolonomy.isingProbe_sq_gram_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.isingProbe_sq_gram_three

/--
info: ObeliskV6.Bridges.GramHolonomy.isingProbe_sq_gram_three (d : Rat) (hd : d ≠ 0) :
  (ObeliskV6.Bridges.GramHolonomy.isingProbe d).sq = d ^ 2 - 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.isingProbe_sq_gram_three

/--
info: 'ObeliskV6.Bridges.GramHolonomy.isingProbe_port_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.isingProbe_port_iff

/--
info: ObeliskV6.Bridges.GramHolonomy.isingProbe_port_iff (d : Rat) (hd : d ≠ 0) :
  (∃ (u : Rat), ∃ (w : Rat), ObeliskV6.Forms.SquareClass.IsPort (ObeliskV6.Bridges.GramHolonomy.isingProbe d) u w) ↔
    ObeliskV6.Forms.SquareClass.IsSquare (d ^ 2 - 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.isingProbe_port_iff

/--
info: 'ObeliskV6.Bridges.GramHolonomy.gram_zeros_iff_null_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.GramHolonomy.gram_zeros_iff_null_squares

/--
info: ObeliskV6.Bridges.GramHolonomy.gram_zeros_iff_null_squares (d : Rat) (hd : 0 < d) :
  (ObeliskV6.Bridges.PairingGram.det
          (ObeliskV6.Bridges.PairingGram.gram d [ObeliskV6.Bridges.PairingGram.p₁, ObeliskV6.Bridges.PairingGram.p₂]) =
        0 ↔
      (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.GramHolonomy.reflLoop d)).sq = 0) ∧
    (ObeliskV6.Bridges.PairingGram.det
          (ObeliskV6.Bridges.PairingGram.gram d (ObeliskV6.Bridges.PairingGram.ncPairings 6)) =
        0 ↔
      (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.GramHolonomy.reflLoop d)).sq = 0 ∨
        (ObeliskV6.Bridges.GramHolonomy.isingProbe d).sq = 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.GramHolonomy.gram_zeros_iff_null_squares
