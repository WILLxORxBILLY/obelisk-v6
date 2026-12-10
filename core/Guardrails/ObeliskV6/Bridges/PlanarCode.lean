import ObeliskV6.Bridges.PlanarCode

/-! # Guard entries for `ObeliskV6.Bridges.PlanarCode`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PlanarCode — `ObeliskV6/Bridges/PlanarCode.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.PlanarCode.Edge : Type :=
Bool × Nat × Nat
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.Edge

/--
info: def ObeliskV6.Bridges.PlanarCode.hE : Nat → Nat → ObeliskV6.Bridges.PlanarCode.Edge :=
fun (r c : Nat) => (false, r, c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.hE

/--
info: def ObeliskV6.Bridges.PlanarCode.vE : Nat → Nat → ObeliskV6.Bridges.PlanarCode.Edge :=
fun (r c : Nat) => (true, r, c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.vE

/--
info: def ObeliskV6.Bridges.PlanarCode.xCheck : Nat → Nat → List ObeliskV6.Bridges.PlanarCode.Edge :=
fun (r c : Nat) =>
  ([ObeliskV6.Bridges.PlanarCode.hE r c, ObeliskV6.Bridges.PlanarCode.hE r (c + 1)] ++
      if r > 0 then [ObeliskV6.Bridges.PlanarCode.vE (r - 1) c] else []) ++
    if r < 2 then [ObeliskV6.Bridges.PlanarCode.vE r c] else []
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.xCheck

/--
info: def ObeliskV6.Bridges.PlanarCode.zCheck : Nat → Nat → List ObeliskV6.Bridges.PlanarCode.Edge :=
fun (r c : Nat) =>
  ([ObeliskV6.Bridges.PlanarCode.hE r c, ObeliskV6.Bridges.PlanarCode.hE (r + 1) c] ++
      if c > 0 then [ObeliskV6.Bridges.PlanarCode.vE r (c - 1)] else []) ++
    if c < 2 then [ObeliskV6.Bridges.PlanarCode.vE r c] else []
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.zCheck

/--
info: def ObeliskV6.Bridges.PlanarCode.xChecks : List (List ObeliskV6.Bridges.PlanarCode.Edge) :=
[ObeliskV6.Bridges.PlanarCode.xCheck 0 0, ObeliskV6.Bridges.PlanarCode.xCheck 0 1,
  ObeliskV6.Bridges.PlanarCode.xCheck 1 0, ObeliskV6.Bridges.PlanarCode.xCheck 1 1,
  ObeliskV6.Bridges.PlanarCode.xCheck 2 0, ObeliskV6.Bridges.PlanarCode.xCheck 2 1]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.xChecks

/--
info: def ObeliskV6.Bridges.PlanarCode.zChecks : List (List ObeliskV6.Bridges.PlanarCode.Edge) :=
[ObeliskV6.Bridges.PlanarCode.zCheck 0 0, ObeliskV6.Bridges.PlanarCode.zCheck 0 1,
  ObeliskV6.Bridges.PlanarCode.zCheck 0 2, ObeliskV6.Bridges.PlanarCode.zCheck 1 0,
  ObeliskV6.Bridges.PlanarCode.zCheck 1 1, ObeliskV6.Bridges.PlanarCode.zCheck 1 2]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.zChecks

/--
info: def ObeliskV6.Bridges.PlanarCode.zBar : List ObeliskV6.Bridges.PlanarCode.Edge :=
[ObeliskV6.Bridges.PlanarCode.hE 0 0, ObeliskV6.Bridges.PlanarCode.hE 0 1, ObeliskV6.Bridges.PlanarCode.hE 0 2]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.zBar

/--
info: def ObeliskV6.Bridges.PlanarCode.xBar : List ObeliskV6.Bridges.PlanarCode.Edge :=
[ObeliskV6.Bridges.PlanarCode.hE 0 0, ObeliskV6.Bridges.PlanarCode.hE 1 0, ObeliskV6.Bridges.PlanarCode.hE 2 0]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.xBar

/--
info: def ObeliskV6.Bridges.PlanarCode.phi : ObeliskV6.Bridges.PlanarCode.Edge → ObeliskV6.Bridges.PlanarCode.Edge :=
fun (e : ObeliskV6.Bridges.PlanarCode.Edge) => (e.fst, ObeliskV6.Forms.Orthogonal.exch e.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.phi

/--
info: def ObeliskV6.Bridges.PlanarCode.overlap : List ObeliskV6.Bridges.PlanarCode.Edge →
  List ObeliskV6.Bridges.PlanarCode.Edge → Nat :=
fun (s t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
  (List.filter (fun (e : ObeliskV6.Bridges.PlanarCode.Edge) => t.contains e) s).length
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.overlap

/--
info: def ObeliskV6.Bridges.PlanarCode.sameSet : List ObeliskV6.Bridges.PlanarCode.Edge →
  List ObeliskV6.Bridges.PlanarCode.Edge → Bool :=
fun (s t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
  (s.all fun (e : ObeliskV6.Bridges.PlanarCode.Edge) => t.contains e) &&
    t.all fun (e : ObeliskV6.Bridges.PlanarCode.Edge) => s.contains e
-/
#guard_msgs in
#print ObeliskV6.Bridges.PlanarCode.sameSet

/--
info: 'ObeliskV6.Bridges.PlanarCode.css' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.css

/--
info: ObeliskV6.Bridges.PlanarCode.css :
  (ObeliskV6.Bridges.PlanarCode.xChecks.all fun (s : List ObeliskV6.Bridges.PlanarCode.Edge) =>
      ObeliskV6.Bridges.PlanarCode.zChecks.all fun (t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
        ObeliskV6.Bridges.PlanarCode.overlap s t % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.css

/--
info: 'ObeliskV6.Bridges.PlanarCode.phi_X_to_Z' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.phi_X_to_Z

/--
info: ObeliskV6.Bridges.PlanarCode.phi_X_to_Z :
  (ObeliskV6.Bridges.PlanarCode.xChecks.all fun (s : List ObeliskV6.Bridges.PlanarCode.Edge) =>
      ObeliskV6.Bridges.PlanarCode.zChecks.any fun (t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
        ObeliskV6.Bridges.PlanarCode.sameSet (List.map ObeliskV6.Bridges.PlanarCode.phi s) t) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.phi_X_to_Z

/--
info: 'ObeliskV6.Bridges.PlanarCode.phi_Z_to_X' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.phi_Z_to_X

/--
info: ObeliskV6.Bridges.PlanarCode.phi_Z_to_X :
  (ObeliskV6.Bridges.PlanarCode.zChecks.all fun (s : List ObeliskV6.Bridges.PlanarCode.Edge) =>
      ObeliskV6.Bridges.PlanarCode.xChecks.any fun (t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
        ObeliskV6.Bridges.PlanarCode.sameSet (List.map ObeliskV6.Bridges.PlanarCode.phi s) t) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.phi_Z_to_X

/--
info: 'ObeliskV6.Bridges.PlanarCode.phi_logicals' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.phi_logicals

/--
info: ObeliskV6.Bridges.PlanarCode.phi_logicals :
  ObeliskV6.Bridges.PlanarCode.sameSet (List.map ObeliskV6.Bridges.PlanarCode.phi ObeliskV6.Bridges.PlanarCode.zBar)
        ObeliskV6.Bridges.PlanarCode.xBar =
      true ∧
    ObeliskV6.Bridges.PlanarCode.sameSet (List.map ObeliskV6.Bridges.PlanarCode.phi ObeliskV6.Bridges.PlanarCode.xBar)
        ObeliskV6.Bridges.PlanarCode.zBar =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.phi_logicals

/--
info: 'ObeliskV6.Bridges.PlanarCode.phi_alone_not_symmetry' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PlanarCode.phi_alone_not_symmetry

/--
info: ObeliskV6.Bridges.PlanarCode.phi_alone_not_symmetry :
  (ObeliskV6.Bridges.PlanarCode.zChecks.any fun (t : List ObeliskV6.Bridges.PlanarCode.Edge) =>
      ObeliskV6.Bridges.PlanarCode.overlap
            (List.map ObeliskV6.Bridges.PlanarCode.phi (ObeliskV6.Bridges.PlanarCode.xCheck 0 0)) t %
          2 ==
        1) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PlanarCode.phi_alone_not_symmetry
