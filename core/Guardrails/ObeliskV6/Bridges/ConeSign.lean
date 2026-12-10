import ObeliskV6.Bridges.ConeSign

/-! # Guard entries for `ObeliskV6.Bridges.ConeSign`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ConeSign — `core/ObeliskV6/Bridges/ConeSign.lean` -/

/--
info: 'ObeliskV6.Bridges.ConeSign.sq_pos'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.sq_pos'

/--
info: ObeliskV6.Bridges.ConeSign.sq_pos' (x : Rat) (hx : x ≠ 0) : 0 < x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.sq_pos'

/--
info: @[reducible] def ObeliskV6.Bridges.ConeSign.Pt : Type :=
Rat × Rat
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.Pt

/--
info: def ObeliskV6.Bridges.ConeSign.conj : ObeliskV6.Bridges.ConeSign.Pt → ObeliskV6.Bridges.ConeSign.Pt :=
fun (u : ObeliskV6.Bridges.ConeSign.Pt) => (u.fst, -u.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.conj

/--
info: def ObeliskV6.Bridges.ConeSign.cPair : ObeliskV6.Bridges.ConeSign.Pt × ObeliskV6.Bridges.ConeSign.Pt →
  ObeliskV6.Bridges.ConeSign.Pt × ObeliskV6.Bridges.ConeSign.Pt :=
fun (p : ObeliskV6.Bridges.ConeSign.Pt × ObeliskV6.Bridges.ConeSign.Pt) =>
  (ObeliskV6.Bridges.ConeSign.conj p.fst, ObeliskV6.Bridges.ConeSign.conj p.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.cPair

/--
info: def ObeliskV6.Bridges.ConeSign.fPair : ObeliskV6.Bridges.ConeSign.Pt × ObeliskV6.Bridges.ConeSign.Pt →
  ObeliskV6.Bridges.ConeSign.Pt × ObeliskV6.Bridges.ConeSign.Pt :=
fun (p : ObeliskV6.Bridges.ConeSign.Pt × ObeliskV6.Bridges.ConeSign.Pt) => (p.snd, p.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.fPair

/--
info: 'ObeliskV6.Bridges.ConeSign.real_pair_fixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.real_pair_fixed

/--
info: ObeliskV6.Bridges.ConeSign.real_pair_fixed (x y : Rat) :
  ObeliskV6.Bridges.ConeSign.cPair ((x, 0), y, 0) = ((x, 0), y, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.real_pair_fixed

/--
info: 'ObeliskV6.Bridges.ConeSign.conj_pair_swapped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.conj_pair_swapped

/--
info: ObeliskV6.Bridges.ConeSign.conj_pair_swapped (u : ObeliskV6.Bridges.ConeSign.Pt) :
  ObeliskV6.Bridges.ConeSign.cPair (u, ObeliskV6.Bridges.ConeSign.conj u) =
    ObeliskV6.Bridges.ConeSign.fPair (u, ObeliskV6.Bridges.ConeSign.conj u)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.conj_pair_swapped

/--
info: 'ObeliskV6.Bridges.ConeSign.fixed_iff_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.fixed_iff_real

/--
info: ObeliskV6.Bridges.ConeSign.fixed_iff_real (u v : ObeliskV6.Bridges.ConeSign.Pt) :
  ObeliskV6.Bridges.ConeSign.cPair (u, v) = (u, v) ↔ u.snd = 0 ∧ v.snd = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.fixed_iff_real

/--
info: 'ObeliskV6.Bridges.ConeSign.swapped_iff_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.swapped_iff_conj

/--
info: ObeliskV6.Bridges.ConeSign.swapped_iff_conj (u v : ObeliskV6.Bridges.ConeSign.Pt) :
  ObeliskV6.Bridges.ConeSign.cPair (u, v) = ObeliskV6.Bridges.ConeSign.fPair (u, v) ↔
    v = ObeliskV6.Bridges.ConeSign.conj u
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.swapped_iff_conj

/--
info: 'ObeliskV6.Bridges.ConeSign.real_pair_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.real_pair_disc

/--
info: ObeliskV6.Bridges.ConeSign.real_pair_disc (x₁ x₂ : Rat) (h : x₁ ≠ x₂) : 0 < (x₁ + x₂) * (x₁ + x₂) - 4 * (x₁ * x₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.real_pair_disc

/--
info: 'ObeliskV6.Bridges.ConeSign.conj_pair_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.conj_pair_disc

/--
info: ObeliskV6.Bridges.ConeSign.conj_pair_disc (x y : Rat) (h : y ≠ 0) : 2 * x * (2 * x) - 4 * (x * x + y * y) < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.conj_pair_disc

/--
info: @[reducible] def ObeliskV6.Bridges.ConeSign.K : Type :=
Bool × Bool
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.K

/--
info: def ObeliskV6.Bridges.ConeSign.chi : Int → Int → ObeliskV6.Bridges.ConeSign.K → Int :=
fun (s t : Int) (g : ObeliskV6.Bridges.ConeSign.K) => (if g.fst = true then s else 1) * if g.snd = true then t else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.chi

/--
info: def ObeliskV6.Bridges.ConeSign.outside : ObeliskV6.Bridges.ConeSign.K :=
(false, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.outside

/--
info: def ObeliskV6.Bridges.ConeSign.inside : ObeliskV6.Bridges.ConeSign.K :=
(true, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.inside

/--
info: 'ObeliskV6.Bridges.ConeSign.ordering_ratio' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.ordering_ratio

/--
info: ObeliskV6.Bridges.ConeSign.ordering_ratio (t : Int) (ht : t = 1 ∨ t = -1) :
  ObeliskV6.Bridges.ConeSign.chi (-1) t ObeliskV6.Bridges.ConeSign.inside =
    -ObeliskV6.Bridges.ConeSign.chi (-1) t ObeliskV6.Bridges.ConeSign.outside
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.ordering_ratio

/--
info: 'ObeliskV6.Bridges.ConeSign.ordering_line' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.ordering_line

/--
info: ObeliskV6.Bridges.ConeSign.ordering_line :
  ObeliskV6.Bridges.ConeSign.chi (-1) 1 ObeliskV6.Bridges.ConeSign.outside = 1 ∧
    ObeliskV6.Bridges.ConeSign.chi (-1) 1 ObeliskV6.Bridges.ConeSign.inside = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.ordering_line

/--
info: def ObeliskV6.Bridges.ConeSign.bsign : Nat → Nat → Int :=
fun (A B : Nat) =>
  have s :=
    List.foldl
      (fun (acc i : Nat) =>
        if A.testBit i = true then acc + List.countP (fun (j : Nat) => B.testBit j) (List.range i) else acc)
      0 (List.range 4);
  have t := List.countP (fun (i : Nat) => A.testBit i && B.testBit i) (List.range 4);
  if (s + t) % 2 = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.bsign

/--
info: def ObeliskV6.Bridges.ConeSign.bmul : Int × Nat → Int × Nat → Int × Nat :=
fun (x y : Int × Nat) => (x.fst * y.fst * ObeliskV6.Bridges.ConeSign.bsign x.snd y.snd, x.snd ^^^ y.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.bmul

/--
info: def ObeliskV6.Bridges.ConeSign.Fhat : Int × Nat :=
ObeliskV6.Bridges.ConeSign.bmul (1, 4) (1, 8)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.Fhat

/--
info: def ObeliskV6.Bridges.ConeSign.chat : Int × Nat :=
ObeliskV6.Bridges.ConeSign.bmul (1, 2) (1, 8)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.chat

/--
info: 'ObeliskV6.Bridges.ConeSign.quaternion_lift' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.quaternion_lift

/--
info: ObeliskV6.Bridges.ConeSign.quaternion_lift :
  ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.ConeSign.Fhat = (-1, 0) ∧
    ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.chat ObeliskV6.Bridges.ConeSign.chat = (-1, 0) ∧
      ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.ConeSign.chat =
          (-1 * (ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.chat ObeliskV6.Bridges.ConeSign.Fhat).fst,
            (ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.chat ObeliskV6.Bridges.ConeSign.Fhat).snd) ∧
        ObeliskV6.Bridges.ConeSign.bmul
              (ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.ConeSign.chat)
              (ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.ConeSign.chat) =
            (-1, 0) ∧
          (ObeliskV6.Bridges.ConeSign.bmul ObeliskV6.Bridges.ConeSign.Fhat ObeliskV6.Bridges.ConeSign.chat).snd = 6
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.quaternion_lift

/--
info: def ObeliskV6.Bridges.ConeSign.planes : List Nat :=
[3, 5, 6, 9, 10, 12]
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.planes

/--
info: def ObeliskV6.Bridges.ConeSign.shared : Nat → Nat → Nat :=
fun (P Q : Nat) => List.countP (fun (i : Nat) => P.testBit i && Q.testBit i) (List.range 4)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.shared

/--
info: 'ObeliskV6.Bridges.ConeSign.planes_anticommute_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.planes_anticommute_iff

/--
info: ObeliskV6.Bridges.ConeSign.planes_anticommute_iff (P : Nat) :
  P ∈ ObeliskV6.Bridges.ConeSign.planes →
    ∀ (Q : Nat),
      Q ∈ ObeliskV6.Bridges.ConeSign.planes →
        (ObeliskV6.Bridges.ConeSign.bmul (1, P) (1, Q) =
            (-1 * (ObeliskV6.Bridges.ConeSign.bmul (1, Q) (1, P)).fst,
              (ObeliskV6.Bridges.ConeSign.bmul (1, Q) (1, P)).snd) ↔
          ObeliskV6.Bridges.ConeSign.shared P Q = 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.planes_anticommute_iff

/--
info: @[reducible] def ObeliskV6.Bridges.ConeSign.Quad2 : Type :=
Bool × Bool × Bool
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.Quad2

/--
info: @[reducible] def ObeliskV6.Bridges.ConeSign.Lin2 : Type :=
Bool × Bool
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.Lin2

/--
info: def ObeliskV6.Bridges.ConeSign.lmul : ObeliskV6.Bridges.ConeSign.Lin2 →
  ObeliskV6.Bridges.ConeSign.Lin2 → ObeliskV6.Bridges.ConeSign.Quad2 :=
fun (p q : ObeliskV6.Bridges.ConeSign.Lin2) => (p.fst && q.fst, p.fst && q.snd ^^ p.snd && q.fst, p.snd && q.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.lmul

/--
info: def ObeliskV6.Bridges.ConeSign.qadd : ObeliskV6.Bridges.ConeSign.Quad2 →
  ObeliskV6.Bridges.ConeSign.Quad2 → ObeliskV6.Bridges.ConeSign.Quad2 :=
fun (x y : ObeliskV6.Bridges.ConeSign.Quad2) => (x.fst ^^ y.fst, x.snd.fst ^^ y.snd.fst, x.snd.snd ^^ y.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.qadd

/--
info: def ObeliskV6.Bridges.ConeSign.e2 : List ObeliskV6.Bridges.ConeSign.Lin2 → ObeliskV6.Bridges.ConeSign.Quad2 :=
fun (x : List ObeliskV6.Bridges.ConeSign.Lin2) => List.brecOn x ObeliskV6.Bridges.ConeSign.e2._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.e2

/--
info: def ObeliskV6.Bridges.ConeSign.tangent : List ObeliskV6.Bridges.ConeSign.Lin2 :=
[(false, false), (false, true), (true, false), (true, true)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.tangent

/--
info: 'ObeliskV6.Bridges.ConeSign.w2_tangent' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.w2_tangent

/--
info: ObeliskV6.Bridges.ConeSign.w2_tangent :
  ObeliskV6.Bridges.ConeSign.e2 ObeliskV6.Bridges.ConeSign.tangent = (true, true, true)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.w2_tangent

/--
info: 'ObeliskV6.Bridges.ConeSign.w2_irreducible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.w2_irreducible

/--
info: ObeliskV6.Bridges.ConeSign.w2_irreducible (p₁ p₂ q₁ q₂ : Bool) :
  ObeliskV6.Bridges.ConeSign.lmul (p₁, p₂) (q₁, q₂) ≠ (true, true, true)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.w2_irreducible

/--
info: def ObeliskV6.Bridges.ConeSign.restrict : ObeliskV6.Bridges.ConeSign.Quad2 → ObeliskV6.Bridges.ConeSign.Lin2 → Bool :=
fun (f : ObeliskV6.Bridges.ConeSign.Quad2) (x : ObeliskV6.Bridges.ConeSign.Lin2) =>
  f.fst && x.fst ^^ f.snd.fst && x.fst && x.snd ^^ f.snd.snd && x.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.restrict

/--
info: 'ObeliskV6.Bridges.ConeSign.w2_restrictions' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.w2_restrictions

/--
info: ObeliskV6.Bridges.ConeSign.w2_restrictions :
  ObeliskV6.Bridges.ConeSign.restrict (true, true, true) (true, false) = true ∧
    ObeliskV6.Bridges.ConeSign.restrict (true, true, true) (false, true) = true ∧
      ObeliskV6.Bridges.ConeSign.restrict (true, true, true) (true, true) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.w2_restrictions

/--
info: 'ObeliskV6.Bridges.ConeSign.dihedral_restrictions' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.dihedral_restrictions

/--
info: ObeliskV6.Bridges.ConeSign.dihedral_restrictions :
  ObeliskV6.Bridges.ConeSign.restrict (false, true, false) (true, false) = false ∧
    ObeliskV6.Bridges.ConeSign.restrict (false, true, false) (false, true) = false ∧
      ObeliskV6.Bridges.ConeSign.restrict (false, true, false) (true, true) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.dihedral_restrictions

/--
info: def ObeliskV6.Bridges.ConeSign.lk : Fin 4 → Fin 4 → Nat :=
fun (x y : Fin 4) => (↑x : Nat) * (↑y : Nat) % 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.lk

/--
info: def ObeliskV6.Bridges.ConeSign.qf : Fin 4 → Nat :=
fun (x : Fin 4) => (↑x : Nat) * (↑x : Nat) % 8
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.qf

/--
info: 'ObeliskV6.Bridges.ConeSign.qf_refines' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.qf_refines

/--
info: ObeliskV6.Bridges.ConeSign.qf_refines (x y : Fin 4) :
  (ObeliskV6.Bridges.ConeSign.qf (x + y) + 16 - ObeliskV6.Bridges.ConeSign.qf x - ObeliskV6.Bridges.ConeSign.qf y) % 8 =
    2 * ObeliskV6.Bridges.ConeSign.lk x y % 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.qf_refines

/--
info: 'ObeliskV6.Bridges.ConeSign.lk_nondegenerate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.lk_nondegenerate

/--
info: ObeliskV6.Bridges.ConeSign.lk_nondegenerate (x : Fin 4) : (∀ (y : Fin 4), ObeliskV6.Bridges.ConeSign.lk x y = 0) → x = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.lk_nondegenerate

/--
info: 'ObeliskV6.Bridges.ConeSign.central_fermion' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.central_fermion

/--
info: ObeliskV6.Bridges.ConeSign.central_fermion : ObeliskV6.Bridges.ConeSign.qf 2 = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.central_fermion

/--
info: 'ObeliskV6.Bridges.ConeSign.doubled_boson' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.doubled_boson

/--
info: ObeliskV6.Bridges.ConeSign.doubled_boson :
  (ObeliskV6.Bridges.ConeSign.qf 2 + (8 - ObeliskV6.Bridges.ConeSign.qf 2)) % 8 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.doubled_boson

/--
info: 'ObeliskV6.Bridges.ConeSign.central_character' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.central_character

/--
info: ObeliskV6.Bridges.ConeSign.central_character (x : Fin 4) : ObeliskV6.Bridges.ConeSign.lk 2 x = 2 * ((↑x : Nat) % 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.central_character

/--
info: def ObeliskV6.Bridges.ConeSign.dmul : Fin 4 × Bool → Fin 4 × Bool → Fin 4 × Bool :=
fun (g h : Fin 4 × Bool) => (g.fst + if g.snd = true then -h.fst else h.fst, g.snd ^^ h.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.dmul

/--
info: def ObeliskV6.Bridges.ConeSign.ext : Int → Fin 4 × Bool → Int :=
fun (t : Int) (g : Fin 4 × Bool) => (if (↑g.fst : Nat) % 2 = 0 then 1 else -1) * if g.snd = true then t else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.ext

/--
info: 'ObeliskV6.Bridges.ConeSign.two_extensions' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.two_extensions

/--
info: ObeliskV6.Bridges.ConeSign.two_extensions :
  (∀ (k : Fin 4) (s : Bool) (k' : Fin 4) (s' : Bool),
      ObeliskV6.Bridges.ConeSign.ext 1 (ObeliskV6.Bridges.ConeSign.dmul (k, s) (k', s')) =
        ObeliskV6.Bridges.ConeSign.ext 1 (k, s) * ObeliskV6.Bridges.ConeSign.ext 1 (k', s')) ∧
    ∀ (k : Fin 4) (s : Bool) (k' : Fin 4) (s' : Bool),
      ObeliskV6.Bridges.ConeSign.ext (-1) (ObeliskV6.Bridges.ConeSign.dmul (k, s) (k', s')) =
        ObeliskV6.Bridges.ConeSign.ext (-1) (k, s) * ObeliskV6.Bridges.ConeSign.ext (-1) (k', s')
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.two_extensions

/--
info: def ObeliskV6.Bridges.ConeSign.cubic : Bool → Bool → Bool → Bool :=
fun (a b c : Bool) => a && b && c
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.cubic

/--
info: 'ObeliskV6.Bridges.ConeSign.cubic_neutral' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.cubic_neutral

/--
info: ObeliskV6.Bridges.ConeSign.cubic_neutral (a b c : Bool) :
  a = false ∨ b = false ∨ c = false → ObeliskV6.Bridges.ConeSign.cubic a b c = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.cubic_neutral

/--
info: 'ObeliskV6.Bridges.ConeSign.cubic_odd' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.cubic_odd

/--
info: ObeliskV6.Bridges.ConeSign.cubic_odd : ObeliskV6.Bridges.ConeSign.cubic true true true = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.cubic_odd

/--
info: def ObeliskV6.Bridges.ConeSign.par : Bool × Bool → Bool :=
fun (x : Bool × Bool) => x.fst ^^ x.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.par

/--
info: def ObeliskV6.Bridges.ConeSign.vadd : Bool × Bool → Bool × Bool → Bool × Bool :=
fun (x y : Bool × Bool) => (x.fst ^^ y.fst, x.snd ^^ y.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.vadd

/--
info: def ObeliskV6.Bridges.ConeSign.symCubic : Bool × Bool → Bool × Bool → Bool × Bool → Bool :=
fun (x y z : Bool × Bool) =>
  ObeliskV6.Bridges.ConeSign.par x && ObeliskV6.Bridges.ConeSign.par y && ObeliskV6.Bridges.ConeSign.par z
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeSign.symCubic

/--
info: 'ObeliskV6.Bridges.ConeSign.symCubic_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.symCubic_cocycle

/--
info: ObeliskV6.Bridges.ConeSign.symCubic_cocycle (w₁ w₂ x₁ x₂ y₁ y₂ z₁ z₂ : Bool) :
  have w := (w₁, w₂);
  have x := (x₁, x₂);
  have y := (y₁, y₂);
  have z := (z₁, z₂);
  (ObeliskV6.Bridges.ConeSign.symCubic x y z ^^
        ObeliskV6.Bridges.ConeSign.symCubic w (ObeliskV6.Bridges.ConeSign.vadd x y) z ^^
      (ObeliskV6.Bridges.ConeSign.symCubic w x y ^^
        (ObeliskV6.Bridges.ConeSign.symCubic (ObeliskV6.Bridges.ConeSign.vadd w x) y z ^^
          ObeliskV6.Bridges.ConeSign.symCubic w x (ObeliskV6.Bridges.ConeSign.vadd y z)))) =
    false
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.symCubic_cocycle

/--
info: 'ObeliskV6.Bridges.ConeSign.symCubic_exchange' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.symCubic_exchange

/--
info: ObeliskV6.Bridges.ConeSign.symCubic_exchange (x₁ x₂ y₁ y₂ z₁ z₂ : Bool) :
  ObeliskV6.Bridges.ConeSign.symCubic (x₂, x₁) (y₂, y₁) (z₂, z₁) =
    ObeliskV6.Bridges.ConeSign.symCubic (x₁, x₂) (y₁, y₂) (z₁, z₂)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.symCubic_exchange

/--
info: 'ObeliskV6.Bridges.ConeSign.symCubic_single' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.symCubic_single

/--
info: ObeliskV6.Bridges.ConeSign.symCubic_single (a b c : Bool) :
  ObeliskV6.Bridges.ConeSign.symCubic (a, false) (b, false) (c, false) = ObeliskV6.Bridges.ConeSign.cubic a b c ∧
    ObeliskV6.Bridges.ConeSign.symCubic (false, a) (false, b) (false, c) = ObeliskV6.Bridges.ConeSign.cubic a b c
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.symCubic_single

/--
info: 'ObeliskV6.Bridges.ConeSign.symCubic_diagonal' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeSign.symCubic_diagonal

/--
info: ObeliskV6.Bridges.ConeSign.symCubic_diagonal (a b c : Bool) :
  ObeliskV6.Bridges.ConeSign.symCubic (a, a) (b, b) (c, c) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeSign.symCubic_diagonal
