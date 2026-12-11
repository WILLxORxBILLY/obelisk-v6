import ObeliskV6.Bridges.MemoryHolonomy

/-! # Guard entries for `ObeliskV6.Bridges.MemoryHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MemoryHolonomy — `core/ObeliskV6/Bridges/MemoryHolonomy.lean` -/

/--
info: def ObeliskV6.Bridges.MemoryHolonomy.embed : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 ObeliskV6.Forms.Gauss.GQ :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := ObeliskV6.Forms.Gauss.GQ.ofRat M.a, b := ObeliskV6.Forms.Gauss.GQ.ofRat M.b,
    c := ObeliskV6.Forms.Gauss.GQ.ofRat M.c, d := ObeliskV6.Forms.Gauss.GQ.ofRat M.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryHolonomy.embed

/--
info: 'ObeliskV6.Bridges.MemoryHolonomy.memory_is_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryHolonomy.memory_is_holonomy

/--
info: ObeliskV6.Bridges.MemoryHolonomy.memory_is_holonomy (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (hg : ObeliskV6.Bridges.Information.MemoryInvariant.g A.matrix B.matrix ≠ 1) :
  ObeliskV6.Bridges.SelfDualHolonomy.mat
        (ObeliskV6.Bridges.SelfDualHolonomy.app (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix))) =
      ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix) ∧
    (∀ (v : Rat × Rat),
        ObeliskV6.Bridges.SharedPortMemory.loop (ObeliskV6.Bridges.SharedPortMemory.ap A)
            (ObeliskV6.Bridges.SharedPortMemory.ap B) v =
          ObeliskV6.Bridges.Information.PortCost.mv (A.matrix.mul B.matrix) v) ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.inv A.matrix B.matrix =
        2 + (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).a.re +
          (ObeliskV6.Bridges.MemoryHolonomy.embed (A.matrix.mul B.matrix)).d.re
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryHolonomy.memory_is_holonomy
