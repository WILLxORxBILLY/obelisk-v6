import ObeliskV6.Bridges.PairingCapLoops

/-! # Guard entries for `ObeliskV6.Bridges.PairingCapLoops`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingCapLoops — `core/ObeliskV6/Bridges/PairingCapLoops.lean` -/

/--
info: structure ObeliskV6.Bridges.PairingCapLoops.CapData {m n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m)
  (R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) : Type
number of parameters: 6
fields:
  ObeliskV6.Bridges.PairingCapLoops.CapData.u : Fin m
  ObeliskV6.Bridges.PairingCapLoops.CapData.v : Fin m
  ObeliskV6.Bridges.PairingCapLoops.CapData.distinct : self.u ≠ self.v
  ObeliskV6.Bridges.PairingCapLoops.CapData.cup : P.mate self.u = self.v
  ObeliskV6.Bridges.PairingCapLoops.CapData.embed : Fin n → Fin m
  ObeliskV6.Bridges.PairingCapLoops.CapData.injective : Function.Injective self.embed
  ObeliskV6.Bridges.PairingCapLoops.CapData.avoids_u : ∀ (i : Fin n), self.embed i ≠ self.u
  ObeliskV6.Bridges.PairingCapLoops.CapData.avoids_v : ∀ (i : Fin n), self.embed i ≠ self.v
  ObeliskV6.Bridges.PairingCapLoops.CapData.covers : ∀ (x : Fin m),
      x = self.u ∨ x = self.v ∨ ∃ (i : Fin n), self.embed i = x
  ObeliskV6.Bridges.PairingCapLoops.CapData.p_map : ∀ (i : Fin n), self.embed (R.mate i) = P.mate (self.embed i)
  ObeliskV6.Bridges.PairingCapLoops.CapData.q_map : ∀ (i : Fin n),
      self.embed (S.mate i) =
        if Q.mate (self.embed i) = self.u then Q.mate self.v
        else if Q.mate (self.embed i) = self.v then Q.mate self.u else Q.mate (self.embed i)
constructor:
  ObeliskV6.Bridges.PairingCapLoops.CapData.mk {m n : Nat}
    {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} (u v : Fin m) (distinct : u ≠ v)
    (cup : P.mate u = v) (embed : Fin n → Fin m) (injective : Function.Injective embed)
    (avoids_u : ∀ (i : Fin n), embed i ≠ u) (avoids_v : ∀ (i : Fin n), embed i ≠ v)
    (covers : ∀ (x : Fin m), x = u ∨ x = v ∨ ∃ (i : Fin n), embed i = x)
    (p_map : ∀ (i : Fin n), embed (R.mate i) = P.mate (embed i))
    (q_map :
      ∀ (i : Fin n),
        embed (S.mate i) =
          if Q.mate (embed i) = u then Q.mate v else if Q.mate (embed i) = v then Q.mate u else Q.mate (embed i)) :
    ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.CapData

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.p_v' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.p_v

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.p_v {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) : P.mate C.v = C.u
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.p_v

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.q_v' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.q_v

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.q_v {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hshared : Q.mate C.u = C.v) : Q.mate C.v = C.u
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.q_v

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.lift_connected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.lift_connected

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.lift_connected {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) {i j : Fin n}
  (h : ObeliskV6.Bridges.PairingLoopSemantics.Connected R S i j) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q (C.embed i) (C.embed j)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.lift_connected

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.shared_q_map' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.shared_q_map

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.shared_q_map {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hshared : Q.mate C.u = C.v) (i : Fin n) :
  C.embed (S.mate i) = Q.mate (C.embed i)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.shared_q_map

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.shared_reflect_connected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.shared_reflect_connected

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.shared_reflect_connected {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hshared : Q.mate C.u = C.v) {i j : Fin n}
  (h : ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q (C.embed i) (C.embed j)) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected R S i j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.shared_reflect_connected

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.shared_component' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.shared_component

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.shared_component {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hshared : Q.mate C.u = C.v) {x : Fin m}
  (h : ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q C.u x) : x = C.u ∨ x = C.v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.shared_component

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.survivor_index' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.survivor_index

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.survivor_index {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (x : Fin m) (hu : x ≠ C.u) (hv : x ≠ C.v) :
  ∃ (i : Fin n), C.embed i = x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.survivor_index

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.left_index_exists' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.left_index_exists

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.left_index_exists {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  ∃ (i : Fin n), C.embed i = Q.mate C.u
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.left_index_exists

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.right_index_exists' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.right_index_exists

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.right_index_exists {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  ∃ (i : Fin n), C.embed i = Q.mate C.v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.right_index_exists

/--
info: def ObeliskV6.Bridges.PairingCapLoops.CapData.leftAnchor : {m n : Nat} →
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m} →
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} →
      (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) → Q.mate C.u ≠ C.v → Fin n :=
fun {m n : Nat} {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
    (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) =>
  Classical.choose ⋯
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.CapData.leftAnchor

/--
info: def ObeliskV6.Bridges.PairingCapLoops.CapData.rightAnchor : {m n : Nat} →
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m} →
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} →
      (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) → Q.mate C.u ≠ C.v → Fin n :=
fun {m n : Nat} {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
    (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) =>
  Classical.choose ⋯
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.CapData.rightAnchor

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.embed_leftAnchor' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.embed_leftAnchor

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.embed_leftAnchor {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  C.embed (C.leftAnchor hopen) = Q.mate C.u
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.embed_leftAnchor

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.embed_rightAnchor' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.embed_rightAnchor

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.embed_rightAnchor {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  C.embed (C.rightAnchor hopen) = Q.mate C.v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.embed_rightAnchor

/--
info: def ObeliskV6.Bridges.PairingCapLoops.CapData.retract : {m n : Nat} →
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m} →
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} →
      (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) → Q.mate C.u ≠ C.v → Fin m → Fin n :=
fun {m n : Nat} {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
    (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) (x : Fin m) =>
  if hu : x = C.u then C.leftAnchor hopen else if hv : x = C.v then C.rightAnchor hopen else Classical.choose ⋯
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.CapData.retract

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.retract_u' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.retract_u

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.retract_u {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  C.retract hopen C.u = C.leftAnchor hopen
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.retract_u

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.retract_v' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.retract_v

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.retract_v {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  C.retract hopen C.v = C.rightAnchor hopen
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.retract_v

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.retract_embed' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.retract_embed

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.retract_embed {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) (i : Fin n) :
  C.retract hopen (C.embed i) = i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.retract_embed

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.anchor_edge' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.anchor_edge

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.anchor_edge {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  S.mate (C.leftAnchor hopen) = C.rightAnchor hopen
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.anchor_edge

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.anchor_edge_back' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.anchor_edge_back

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.anchor_edge_back {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  S.mate (C.rightAnchor hopen) = C.leftAnchor hopen
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.anchor_edge_back

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.retract_p_edge' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.retract_p_edge

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.retract_p_edge {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) (x : Fin m) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected R S (C.retract hopen x) (C.retract hopen (P.mate x))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.retract_p_edge

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.retract_q_edge' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.retract_q_edge

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.retract_q_edge {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) (x : Fin m) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected R S (C.retract hopen x) (C.retract hopen (Q.mate x))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.retract_q_edge

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.retract_connected' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.retract_connected

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.retract_connected {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) {x y : Fin m}
  (h : ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q x y) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected R S (C.retract hopen x) (C.retract hopen y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.retract_connected

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.reflect_connected' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.reflect_connected

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.reflect_connected {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) {i j : Fin n}
  (h : ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q (C.embed i) (C.embed j)) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected R S i j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.reflect_connected

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.connected_embed_iff' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.connected_embed_iff

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.connected_embed_iff {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (i j : Fin n) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q (C.embed i) (C.embed j) ↔
    ObeliskV6.Bridges.PairingLoopSemantics.Connected R S i j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.connected_embed_iff

/--
info: def ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass : {m n : Nat} →
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m} →
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} →
      ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S →
        Quotient (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid R S) →
          Quotient (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid P Q) :=
fun {m n : Nat} {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
    (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) =>
  Quotient.lift
    (fun (i : Fin n) => Quotient.mk (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid P Q) (C.embed i)) ⋯
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass_injective

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass_injective {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) : Function.Injective C.includeClass
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass_injective

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass_surjective' depends on axioms: [Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass_surjective

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass_surjective {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  Function.Surjective C.includeClass
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.includeClass_surjective

/--
info: def ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup : {m n : Nat} →
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m} →
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} →
      ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S →
        Option (Quotient (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid R S)) →
          Quotient (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid P Q) :=
fun {m n : Nat} {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
    {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
    (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S)
    (x : Option (Quotient (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid R S))) =>
  match x with
  | none => Quotient.mk (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid P Q) C.u
  | some c => C.includeClass c
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup_injective

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup_injective {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hshared : Q.mate C.u = C.v) :
  Function.Injective C.includeWithCup
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup_injective

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup_surjective' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup_surjective

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup_surjective {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) : Function.Surjective C.includeWithCup
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.includeWithCup_surjective

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.loops_unshared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.loops_unshared

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.loops_unshared {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hopen : Q.mate C.u ≠ C.v) :
  ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) =
    ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode R)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode S)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.loops_unshared

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.loops_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.loops_shared

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.loops_shared {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) (hshared : Q.mate C.u = C.v) :
  ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) =
    ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode R)
        (ObeliskV6.Bridges.PairingLoopSemantics.encode S) +
      1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.loops_shared

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.CapData.loops_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.CapData.loops_recurrence

/--
info: ObeliskV6.Bridges.PairingCapLoops.CapData.loops_recurrence {m n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m}
  {R S : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n}
  (C : ObeliskV6.Bridges.PairingCapLoops.CapData P Q R S) :
  ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) =
    ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode R)
        (ObeliskV6.Bridges.PairingLoopSemantics.encode S) +
      if Q.mate C.u = C.v then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.CapData.loops_recurrence

/--
info: def ObeliskV6.Bridges.PairingCapLoops.cupLeft : {m : Nat} → (r : Nat) → r + 1 < m → Fin m :=
fun {m : Nat} (r : Nat) (hr : r + 1 < m) => ⟨r, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.cupLeft

/--
info: def ObeliskV6.Bridges.PairingCapLoops.cupRight : {m : Nat} → (r : Nat) → r + 1 < m → Fin m :=
fun {m : Nat} (r : Nat) (hr : r + 1 < m) => ⟨r + 1, hr⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.cupRight

/--
info: def ObeliskV6.Bridges.PairingCapLoops.includeEndpoint : {m : Nat} → (r : Nat) → r + 1 < m → Fin (m - 2) → Fin m :=
fun {m : Nat} (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) => ⟨ObeliskV6.Bridges.PairingCapSurgery.skip r (↑i : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.includeEndpoint

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.includeEndpoint_ne_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.includeEndpoint_ne_left

/--
info: ObeliskV6.Bridges.PairingCapLoops.includeEndpoint_ne_left {m : Nat} (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
  ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr i ≠ ObeliskV6.Bridges.PairingCapLoops.cupLeft r hr
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.includeEndpoint_ne_left

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.includeEndpoint_ne_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.includeEndpoint_ne_right

/--
info: ObeliskV6.Bridges.PairingCapLoops.includeEndpoint_ne_right {m : Nat} (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
  ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr i ≠ ObeliskV6.Bridges.PairingCapLoops.cupRight r hr
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.includeEndpoint_ne_right

/--
info: def ObeliskV6.Bridges.PairingCapLoops.capMatching : {m : Nat} →
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m →
    (r : Nat) → r + 1 < m → ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching (m - 2) :=
fun {m : Nat} (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m) (r : Nat) (hr : r + 1 < m) =>
  ObeliskV6.Bridges.PairingLoopSemantics.ofValid
    (ObeliskV6.Bridges.PairingCapSurgery.cap (ObeliskV6.Bridges.PairingLoopSemantics.encode P) r) ⋯ ⋯
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.capMatching

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.encode_capMatching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.encode_capMatching

/--
info: ObeliskV6.Bridges.PairingCapLoops.encode_capMatching {m : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m) (r : Nat) (hr : r + 1 < m) :
  ObeliskV6.Bridges.PairingLoopSemantics.encode (ObeliskV6.Bridges.PairingCapLoops.capMatching P r hr) =
    ObeliskV6.Bridges.PairingCapSurgery.cap (ObeliskV6.Bridges.PairingLoopSemantics.encode P) r
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.encode_capMatching

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.capMatching_mate_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.capMatching_mate_val

/--
info: ObeliskV6.Bridges.PairingCapLoops.capMatching_mate_val {m : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m) (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
  (↑((ObeliskV6.Bridges.PairingCapLoops.capMatching P r hr).mate i) : Nat) =
    ObeliskV6.Bridges.PairingCapSurgery.capPartner (ObeliskV6.Bridges.PairingLoopSemantics.encode P) r (↑i : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.capMatching_mate_val

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.capMatching_embed_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.capMatching_embed_val

/--
info: ObeliskV6.Bridges.PairingCapLoops.capMatching_embed_val {m : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m) (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
  (↑(ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr
          ((ObeliskV6.Bridges.PairingCapLoops.capMatching P r hr).mate i)) :
      Nat) =
    ObeliskV6.Bridges.PairingCapSurgery.splice (ObeliskV6.Bridges.PairingLoopSemantics.encode P) r
      (↑(ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr i) : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.capMatching_embed_val

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.capMatching_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.capMatching_map

/--
info: ObeliskV6.Bridges.PairingCapLoops.capMatching_map {m : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m) (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
  ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr
      ((ObeliskV6.Bridges.PairingCapLoops.capMatching P r hr).mate i) =
    if
        P.mate (ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr i) =
          ObeliskV6.Bridges.PairingCapLoops.cupLeft r hr then
      P.mate (ObeliskV6.Bridges.PairingCapLoops.cupRight r hr)
    else
      if
          P.mate (ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr i) =
            ObeliskV6.Bridges.PairingCapLoops.cupRight r hr then
        P.mate (ObeliskV6.Bridges.PairingCapLoops.cupLeft r hr)
      else P.mate (ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr i)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.capMatching_map

/--
info: def ObeliskV6.Bridges.PairingCapLoops.capData : {m : Nat} →
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m) →
    (r : Nat) →
      (hr : r + 1 < m) →
        P.mate (ObeliskV6.Bridges.PairingCapLoops.cupLeft r hr) = ObeliskV6.Bridges.PairingCapLoops.cupRight r hr →
          ObeliskV6.Bridges.PairingCapLoops.CapData P Q (ObeliskV6.Bridges.PairingCapLoops.capMatching P r hr)
            (ObeliskV6.Bridges.PairingCapLoops.capMatching Q r hr) :=
fun {m : Nat} (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m) (r : Nat) (hr : r + 1 < m)
    (hcup :
      P.mate (ObeliskV6.Bridges.PairingCapLoops.cupLeft r hr) = ObeliskV6.Bridges.PairingCapLoops.cupRight r hr) =>
  { u := ObeliskV6.Bridges.PairingCapLoops.cupLeft r hr, v := ObeliskV6.Bridges.PairingCapLoops.cupRight r hr,
    distinct := ⋯, cup := hcup, embed := ObeliskV6.Bridges.PairingCapLoops.includeEndpoint r hr, injective := ⋯,
    avoids_u := ⋯, avoids_v := ⋯, covers := ⋯, p_map := ⋯, q_map := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapLoops.capData

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.loops_capMatching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.loops_capMatching

/--
info: ObeliskV6.Bridges.PairingCapLoops.loops_capMatching {m : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching m) (r : Nat) (hr : r + 1 < m)
  (hcup : P.mate (ObeliskV6.Bridges.PairingCapLoops.cupLeft r hr) = ObeliskV6.Bridges.PairingCapLoops.cupRight r hr) :
  ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) =
    ObeliskV6.Bridges.PairingGram.loops
        (ObeliskV6.Bridges.PairingCapSurgery.cap (ObeliskV6.Bridges.PairingLoopSemantics.encode P) r)
        (ObeliskV6.Bridges.PairingCapSurgery.cap (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) r) +
      if ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) r = r + 1 then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.loops_capMatching

/--
info: 'ObeliskV6.Bridges.PairingCapLoops.loops_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapLoops.loops_cap

/--
info: ObeliskV6.Bridges.PairingCapLoops.loops_cap (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (hlen : List.length q = List.length p) (r : Nat) (hr : r + 1 < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p r = r + 1) :
  ObeliskV6.Bridges.PairingGram.loops p q =
    ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingCapSurgery.cap p r)
        (ObeliskV6.Bridges.PairingCapSurgery.cap q r) +
      if ObeliskV6.Bridges.PairingGram.partner q r = r + 1 then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapLoops.loops_cap
