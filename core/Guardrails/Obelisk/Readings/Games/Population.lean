import Obelisk.Readings.Games.Population

/-! # Guard entries for `Obelisk.Readings.Games.Population`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Population — `core/Obelisk/Readings/Games/Population.lean` -/

/--
info: @[reducible] def Obelisk.Games.Population.Edge : Type :=
Nat × Nat
-/
#guard_msgs in
#print Obelisk.Games.Population.Edge

/--
info: def Obelisk.Games.Population.inE : Nat → Obelisk.Games.Population.Edge → Prop :=
fun (v : Nat) (e : Obelisk.Games.Population.Edge) => v = e.fst ∨ v = e.snd
-/
#guard_msgs in
#print Obelisk.Games.Population.inE

/--
info: def Obelisk.Games.Population.meet : Obelisk.Games.Population.Edge → Obelisk.Games.Population.Edge → Prop :=
fun (e f : Obelisk.Games.Population.Edge) => Obelisk.Games.Population.inE e.fst f ∨ Obelisk.Games.Population.inE e.snd f
-/
#guard_msgs in
#print Obelisk.Games.Population.meet

/--
info: def Obelisk.Games.Population.common : Obelisk.Games.Population.Edge →
  Obelisk.Games.Population.Edge → Obelisk.Games.Population.Edge → Prop :=
fun (e f g : Obelisk.Games.Population.Edge) =>
  Obelisk.Games.Population.inE e.fst f ∧ Obelisk.Games.Population.inE e.fst g ∨
    Obelisk.Games.Population.inE e.snd f ∧ Obelisk.Games.Population.inE e.snd g
-/
#guard_msgs in
#print Obelisk.Games.Population.common

/--
info: def Obelisk.Games.Population.sameEdge : Obelisk.Games.Population.Edge → Obelisk.Games.Population.Edge → Prop :=
fun (e f : Obelisk.Games.Population.Edge) => e.fst = f.fst ∧ e.snd = f.snd ∨ e.fst = f.snd ∧ e.snd = f.fst
-/
#guard_msgs in
#print Obelisk.Games.Population.sameEdge

/--
info: def Obelisk.Games.Population.General : (Nat → Obelisk.ExteriorField.Port Rat) → Prop :=
fun (pt : Nat → Obelisk.ExteriorField.Port Rat) =>
  ∀ (a b : Nat), a ≠ b → Obelisk.ExteriorField.bracket (pt a) (pt b) ≠ 0
-/
#guard_msgs in
#print Obelisk.Games.Population.General

/--
info: def Obelisk.Games.Population.agentEl : (Nat → Obelisk.ExteriorField.Port Rat) →
  Obelisk.Games.Population.Edge → Obelisk.Games.TL Rat :=
fun (pt : Nat → Obelisk.ExteriorField.Port Rat) (e : Obelisk.Games.Population.Edge) =>
  Obelisk.Games.el { p := pt e.fst, q := pt e.snd }
-/
#guard_msgs in
#print Obelisk.Games.Population.agentEl

/--
info: 'Obelisk.Games.Population.agentEl_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.agentEl_at

/--
info: Obelisk.Games.Population.agentEl_at (pt : Nat → Obelisk.ExteriorField.Port Rat) (v : Nat)
  (e : Obelisk.Games.Population.Edge) (h : Obelisk.Games.Population.inE v e) :
  ∃ (x : Nat), Obelisk.Games.Population.agentEl pt e = Obelisk.Games.el { p := pt v, q := pt x }
-/
#guard_msgs in
#check Obelisk.Games.Population.agentEl_at

/--
info: 'Obelisk.Games.Population.star_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.star_zero

/--
info: Obelisk.Games.Population.star_zero (pt : Nat → Obelisk.ExteriorField.Port Rat) (e f g : Obelisk.Games.Population.Edge)
  (h : Obelisk.Games.Population.common e f g) :
  Obelisk.Games.triple (Obelisk.Games.Population.agentEl pt e) (Obelisk.Games.Population.agentEl pt f)
      (Obelisk.Games.Population.agentEl pt g) =
    0
-/
#guard_msgs in
#check Obelisk.Games.Population.star_zero

/--
info: 'Obelisk.Games.Population.shape_case' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.shape_case

/--
info: Obelisk.Games.Population.shape_case (b a c : Nat) (g : Obelisk.Games.Population.Edge)
  (hb : ¬Obelisk.Games.Population.inE b g) (ha : Obelisk.Games.Population.inE a g)
  (hcg : Obelisk.Games.Population.inE c g) (hca : c ≠ a) : a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ (g = (c, a) ∨ g = (a, c))
-/
#guard_msgs in
#check Obelisk.Games.Population.shape_case

/--
info: 'Obelisk.Games.Population.triangle_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.triangle_shape

/--
info: Obelisk.Games.Population.triangle_shape (e f g : Obelisk.Games.Population.Edge)
  (hef : Obelisk.Games.Population.meet e f) (hfg : Obelisk.Games.Population.meet f g)
  (hge : Obelisk.Games.Population.meet g e) (hc : ¬Obelisk.Games.Population.common e f g)
  (sef : ¬Obelisk.Games.Population.sameEdge e f) :
  ∃ (a : Nat),
    ∃ (b : Nat),
      ∃ (c : Nat),
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ (e = (a, b) ∨ e = (b, a)) ∧ (f = (b, c) ∨ f = (c, b)) ∧ (g = (c, a) ∨ g = (a, c))
-/
#guard_msgs in
#check Obelisk.Games.Population.triangle_shape

/--
info: 'Obelisk.Games.Population.triangle_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.triangle_ne

/--
info: Obelisk.Games.Population.triangle_ne (pt : Nat → Obelisk.ExteriorField.Port Rat)
  (hpt : Obelisk.Games.Population.General pt) (e f g : Obelisk.Games.Population.Edge) (he : e.fst ≠ e.snd)
  (hf : f.fst ≠ f.snd) (hg : g.fst ≠ g.snd) (hef : Obelisk.Games.Population.meet e f)
  (hfg : Obelisk.Games.Population.meet f g) (hge : Obelisk.Games.Population.meet g e)
  (hc : ¬Obelisk.Games.Population.common e f g) (sef : ¬Obelisk.Games.Population.sameEdge e f) :
  Obelisk.Games.triple (Obelisk.Games.Population.agentEl pt e) (Obelisk.Games.Population.agentEl pt f)
      (Obelisk.Games.Population.agentEl pt g) ≠
    0
-/
#guard_msgs in
#check Obelisk.Games.Population.triangle_ne

/--
info: def Obelisk.Games.Population.E : List Obelisk.Games.Population.Edge → Nat → Obelisk.Games.Population.Edge :=
fun (es : List Obelisk.Games.Population.Edge) (k : Nat) => es.getD k (0, 0)
-/
#guard_msgs in
#print Obelisk.Games.Population.E

/--
info: def Obelisk.Games.Population.Simple : List Obelisk.Games.Population.Edge → Prop :=
fun (es : List Obelisk.Games.Population.Edge) =>
  (∀ (k : Nat), k < es.length → (Obelisk.Games.Population.E es k).fst ≠ (Obelisk.Games.Population.E es k).snd) ∧
    ∀ (i j : Nat),
      i < es.length →
        j < es.length →
          i ≠ j → ¬Obelisk.Games.Population.sameEdge (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j)
-/
#guard_msgs in
#print Obelisk.Games.Population.Simple

/--
info: def Obelisk.Games.Population.term : List Obelisk.Games.Population.Edge →
  (Nat → Obelisk.ExteriorField.Port Rat) → Nat → Nat → Nat → Rat :=
fun (es : List Obelisk.Games.Population.Edge) (pt : Nat → Obelisk.ExteriorField.Port Rat) (i j k : Nat) =>
  if
      k ≠ i ∧
        k ≠ j ∧
          Obelisk.Games.Population.meet (Obelisk.Games.Population.E es k) (Obelisk.Games.Population.E es i) ∧
            Obelisk.Games.Population.meet (Obelisk.Games.Population.E es k) (Obelisk.Games.Population.E es j) then
    Obelisk.Games.triple (Obelisk.Games.Population.agentEl pt (Obelisk.Games.Population.E es i))
      (Obelisk.Games.Population.agentEl pt (Obelisk.Games.Population.E es j))
      (Obelisk.Games.Population.agentEl pt (Obelisk.Games.Population.E es k))
  else 0
-/
#guard_msgs in
#print Obelisk.Games.Population.term

/--
info: def Obelisk.Games.Population.popN : List Obelisk.Games.Population.Edge →
  (Nat → Obelisk.ExteriorField.Port Rat) → Nat → Nat → Rat :=
fun (es : List Obelisk.Games.Population.Edge) (pt : Nat → Obelisk.ExteriorField.Port Rat) (i j : Nat) =>
  if i ≠ j ∧ Obelisk.Games.Population.meet (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j) then
    Obelisk.sumTo es.length (Obelisk.Games.Population.term es pt i j)
  else 0
-/
#guard_msgs in
#print Obelisk.Games.Population.popN

/--
info: def Obelisk.Games.Population.pop : (es : List Obelisk.Games.Population.Edge) →
  (Nat → Obelisk.ExteriorField.Port Rat) → Obelisk.Games.Table (Fin es.length) Rat :=
fun (es : List Obelisk.Games.Population.Edge) (pt : Nat → Obelisk.ExteriorField.Port Rat) (i j : Fin es.length) =>
  Obelisk.Games.Population.popN es pt (↑i : Nat) (↑j : Nat)
-/
#guard_msgs in
#print Obelisk.Games.Population.pop

/--
info: def Obelisk.Games.Population.HasTriangle : List Obelisk.Games.Population.Edge → Prop :=
fun (es : List Obelisk.Games.Population.Edge) =>
  ∃ (i : Nat),
    ∃ (j : Nat),
      ∃ (k : Nat),
        i < es.length ∧
          j < es.length ∧
            k < es.length ∧
              i ≠ j ∧
                j ≠ k ∧
                  k ≠ i ∧
                    Obelisk.Games.Population.meet (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j) ∧
                      Obelisk.Games.Population.meet (Obelisk.Games.Population.E es j)
                          (Obelisk.Games.Population.E es k) ∧
                        Obelisk.Games.Population.meet (Obelisk.Games.Population.E es k)
                            (Obelisk.Games.Population.E es i) ∧
                          ¬Obelisk.Games.Population.common (Obelisk.Games.Population.E es i)
                              (Obelisk.Games.Population.E es j) (Obelisk.Games.Population.E es k)
-/
#guard_msgs in
#print Obelisk.Games.Population.HasTriangle

/--
info: 'Obelisk.Games.Population.meet_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.meet_symm

/--
info: Obelisk.Games.Population.meet_symm (e f : Obelisk.Games.Population.Edge) :
  Obelisk.Games.Population.meet e f ↔ Obelisk.Games.Population.meet f e
-/
#guard_msgs in
#check Obelisk.Games.Population.meet_symm

/--
info: 'Obelisk.Games.Population.common_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.common_rot

/--
info: Obelisk.Games.Population.common_rot (e f g : Obelisk.Games.Population.Edge) (hef : Obelisk.Games.Population.meet e f)
  (hfg : Obelisk.Games.Population.meet f g) (hge : Obelisk.Games.Population.meet g e) :
  Obelisk.Games.Population.common e f g ↔ Obelisk.Games.Population.common f g e
-/
#guard_msgs in
#check Obelisk.Games.Population.common_rot

/--
info: 'Obelisk.Games.Population.closer_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.closer_unique

/--
info: Obelisk.Games.Population.closer_unique (es : List Obelisk.Games.Population.Edge)
  (hs : Obelisk.Games.Population.Simple es) (i j k k' : Nat) (hk : k < es.length) (hk' : k' < es.length)
  (hij : Obelisk.Games.Population.meet (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j))
  (hki : Obelisk.Games.Population.meet (Obelisk.Games.Population.E es k) (Obelisk.Games.Population.E es i))
  (hkj : Obelisk.Games.Population.meet (Obelisk.Games.Population.E es k) (Obelisk.Games.Population.E es j))
  (hk'i : Obelisk.Games.Population.meet (Obelisk.Games.Population.E es k') (Obelisk.Games.Population.E es i))
  (hk'j : Obelisk.Games.Population.meet (Obelisk.Games.Population.E es k') (Obelisk.Games.Population.E es j))
  (hc :
    ¬Obelisk.Games.Population.common (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j)
        (Obelisk.Games.Population.E es k))
  (hc' :
    ¬Obelisk.Games.Population.common (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j)
        (Obelisk.Games.Population.E es k'))
  (sij : ¬Obelisk.Games.Population.sameEdge (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j)) :
  k = k'
-/
#guard_msgs in
#check Obelisk.Games.Population.closer_unique

/--
info: 'Obelisk.Games.Population.pop_on_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.pop_on_triangle

/--
info: Obelisk.Games.Population.pop_on_triangle (es : List Obelisk.Games.Population.Edge)
  (pt : Nat → Obelisk.ExteriorField.Port Rat) (hs : Obelisk.Games.Population.Simple es) (i j k : Nat)
  (hi : i < es.length) (hj : j < es.length) (hk : k < es.length) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
  (mij : Obelisk.Games.Population.meet (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j))
  (mjk : Obelisk.Games.Population.meet (Obelisk.Games.Population.E es j) (Obelisk.Games.Population.E es k))
  (mki : Obelisk.Games.Population.meet (Obelisk.Games.Population.E es k) (Obelisk.Games.Population.E es i))
  (hc :
    ¬Obelisk.Games.Population.common (Obelisk.Games.Population.E es i) (Obelisk.Games.Population.E es j)
        (Obelisk.Games.Population.E es k)) :
  Obelisk.Games.Population.popN es pt i j =
    Obelisk.Games.triple (Obelisk.Games.Population.agentEl pt (Obelisk.Games.Population.E es i))
      (Obelisk.Games.Population.agentEl pt (Obelisk.Games.Population.E es j))
      (Obelisk.Games.Population.agentEl pt (Obelisk.Games.Population.E es k))
-/
#guard_msgs in
#check Obelisk.Games.Population.pop_on_triangle

/--
info: 'Obelisk.Games.Population.pop_zero_of_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.pop_zero_of_free

/--
info: Obelisk.Games.Population.pop_zero_of_free (es : List Obelisk.Games.Population.Edge)
  (pt : Nat → Obelisk.ExteriorField.Port Rat) (hfree : ¬Obelisk.Games.Population.HasTriangle es) (i j : Nat)
  (hi : i < es.length) (hj : j < es.length) : Obelisk.Games.Population.popN es pt i j = 0
-/
#guard_msgs in
#check Obelisk.Games.Population.pop_zero_of_free

/--
info: 'Obelisk.Games.Population.pop_gradient_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Population.pop_gradient_iff

/--
info: Obelisk.Games.Population.pop_gradient_iff (es : List Obelisk.Games.Population.Edge)
  (pt : Nat → Obelisk.ExteriorField.Port Rat) (hs : Obelisk.Games.Population.Simple es)
  (hpt : Obelisk.Games.Population.General pt) :
  Obelisk.Games.Gradient (Obelisk.Games.Population.pop es pt) ↔ ¬Obelisk.Games.Population.HasTriangle es
-/
#guard_msgs in
#check Obelisk.Games.Population.pop_gradient_iff
