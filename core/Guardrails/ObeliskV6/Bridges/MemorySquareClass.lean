import ObeliskV6.Bridges.MemorySquareClass

/-! # Guard entries for `ObeliskV6.Bridges.MemorySquareClass`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MemorySquareClass — `core/ObeliskV6/Bridges/MemorySquareClass.lean` -/

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.sum_sq_is_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.sum_sq_is_inv

/--
info: ObeliskV6.Bridges.MemorySquareClass.sum_sq_is_inv {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.Information.MemoryInvariant.add A B)).sq =
    ObeliskV6.Bridges.Information.MemoryInvariant.inv A B
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.sum_sq_is_inv

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.comm_sq_is_sqc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.comm_sq_is_sqc

/--
info: ObeliskV6.Bridges.MemorySquareClass.comm_sq_is_sqc {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.Information.MemoryInvariant.comm A B)).sq =
      ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B ∧
    ObeliskV6.Bridges.Information.MemoryInvariant.sqc A B =
      ObeliskV6.Bridges.Information.MemoryInvariant.inv A B *
        (ObeliskV6.Bridges.Information.MemoryInvariant.inv A B - 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.comm_sq_is_sqc

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.loop_sq_is_quarter_sqc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.loop_sq_is_quarter_sqc

/--
info: ObeliskV6.Bridges.MemorySquareClass.loop_sq_is_quarter_sqc {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  (ObeliskV6.Bridges.PortSquareClass.tracelessPart (A.mul B)).sq * 4 =
    ObeliskV6.Bridges.Information.MemoryInvariant.inv A B * (ObeliskV6.Bridges.Information.MemoryInvariant.inv A B - 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.loop_sq_is_quarter_sqc

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.sum_port_iff_inv_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.sum_port_iff_inv_square

/--
info: ObeliskV6.Bridges.MemorySquareClass.sum_port_iff_inv_square {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  (∃ (u : Rat),
      ∃ (w : Rat),
        ObeliskV6.Forms.SquareClass.IsPort
          (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.Information.MemoryInvariant.add A B)) u
          w) ↔
    ObeliskV6.Forms.SquareClass.IsSquare (ObeliskV6.Bridges.Information.MemoryInvariant.inv A B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.sum_port_iff_inv_square

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.sum_escape_iff_inv_not_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.sum_escape_iff_inv_not_square

/--
info: ObeliskV6.Bridges.MemorySquareClass.sum_escape_iff_inv_not_square {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1) :
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
      (ObeliskV6.Forms.SquareClass.act
        (ObeliskV6.Bridges.PortSquareClass.tracelessPart (ObeliskV6.Bridges.Information.MemoryInvariant.add A B))) ↔
    ¬ObeliskV6.Forms.SquareClass.IsSquare (ObeliskV6.Bridges.Information.MemoryInvariant.inv A B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.sum_escape_iff_inv_not_square

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.s3_sum_has_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.s3_sum_has_port

/--
info: ObeliskV6.Bridges.MemorySquareClass.s3_sum_has_port :
  ∃ (u : Rat),
    ∃ (w : Rat),
      ObeliskV6.Forms.SquareClass.IsPort
        (ObeliskV6.Bridges.PortSquareClass.tracelessPart
          (ObeliskV6.Bridges.Information.MemoryInvariant.add ObeliskV6.Bridges.Information.MemoryInvariant.t23
            ObeliskV6.Bridges.Information.MemoryInvariant.t13))
        u w
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.s3_sum_has_port

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.rat_two_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.rat_two_not_square

/--
info: ObeliskV6.Bridges.MemorySquareClass.rat_two_not_square : ¬ObeliskV6.Forms.SquareClass.IsSquare 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.rat_two_not_square

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.q8_mirror_escapes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.q8_mirror_escapes

/--
info: ObeliskV6.Bridges.MemorySquareClass.q8_mirror_escapes :
  (¬∃ (u : Rat),
        ∃ (w : Rat),
          ObeliskV6.Forms.SquareClass.IsPort
            (ObeliskV6.Bridges.PortSquareClass.tracelessPart
              (ObeliskV6.Bridges.Information.MemoryInvariant.add ObeliskV6.Bridges.SpinBoundary.tX.matrix
                ObeliskV6.Bridges.SpinBoundary.tZ.matrix))
            u w) ∧
    ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
      (ObeliskV6.Forms.SquareClass.act
        (ObeliskV6.Bridges.PortSquareClass.tracelessPart
          (ObeliskV6.Bridges.Information.MemoryInvariant.add ObeliskV6.Bridges.SpinBoundary.tX.matrix
            ObeliskV6.Bridges.SpinBoundary.tZ.matrix)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.q8_mirror_escapes

/--
info: 'ObeliskV6.Bridges.MemorySquareClass.elliptic_loop_keeps_no_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemorySquareClass.elliptic_loop_keeps_no_line

/--
info: ObeliskV6.Bridges.MemorySquareClass.elliptic_loop_keeps_no_line {A B : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hA : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality A)
  (hB : ObeliskV6.Bridges.Information.MemoryInvariant.IsDuality B)
  (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g A B ≠ 1)
  (h0 : 0 < ObeliskV6.Bridges.Information.MemoryInvariant.inv A B)
  (h4 : ObeliskV6.Bridges.Information.MemoryInvariant.inv A B < 4) :
  (ObeliskV6.Bridges.PortSquareClass.tracelessPart (A.mul B)).sq < 0 ∧
    ∀ (p : Obelisk.ExteriorField.Port Rat), p.u ≠ 0 ∨ p.v ≠ 0 → ¬ObeliskV6.Bridges.PortStabiliser.Keeps (A.mul B) p
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemorySquareClass.elliptic_loop_keeps_no_line
