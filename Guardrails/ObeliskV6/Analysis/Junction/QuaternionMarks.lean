import ObeliskV6.Analysis.Junction.QuaternionMarks

/-! # Guard entries for `ObeliskV6.Analysis.Junction.QuaternionMarks`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Junction.QuaternionMarks — `ObeliskV6/Analysis/Junction/QuaternionMarks.lean` -/

/--
info: def Obelisk.Junction.QuaternionMarks.toG : ObeliskV6.Bridges.QuaternionClass.Q → Obelisk.Junction.Seam.G :=
fun (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  match (↑q : ℕ) with
  | 0 => (0, 0, 0)
  | 1 => (1, 1, 0)
  | 2 => (0, 0, 1)
  | 3 => (1, 1, 1)
  | 4 => (2, 2, 0)
  | 5 => (3, 3, 0)
  | 6 => (2, 2, 1)
  | x => (3, 3, 1)
-/
#guard_msgs in
#print Obelisk.Junction.QuaternionMarks.toG

/--
info: 'Obelisk.Junction.QuaternionMarks.toG_gens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.toG_gens

/--
info: Obelisk.Junction.QuaternionMarks.toG_gens :
  Obelisk.Junction.QuaternionMarks.toG 1 = Obelisk.Junction.Seam.gu ∧
    Obelisk.Junction.QuaternionMarks.toG 2 = Obelisk.Junction.Seam.gt ∧
      Obelisk.Junction.QuaternionMarks.toG 4 = Obelisk.Junction.Seam.gp
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.toG_gens

/--
info: 'Obelisk.Junction.QuaternionMarks.toG_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.toG_hom

/--
info: Obelisk.Junction.QuaternionMarks.toG_hom (a b : ObeliskV6.Bridges.QuaternionClass.Q) :
  Obelisk.Junction.QuaternionMarks.toG (ObeliskV6.Bridges.QuaternionClass.mul a b) =
    Obelisk.Junction.Seam.gmul (Obelisk.Junction.QuaternionMarks.toG a) (Obelisk.Junction.QuaternionMarks.toG b)
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.toG_hom

/--
info: 'Obelisk.Junction.QuaternionMarks.toG_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.toG_injective

/--
info: Obelisk.Junction.QuaternionMarks.toG_injective (a b : ObeliskV6.Bridges.QuaternionClass.Q) :
  Obelisk.Junction.QuaternionMarks.toG a = Obelisk.Junction.QuaternionMarks.toG b → a = b
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.toG_injective

/--
info: 'Obelisk.Junction.QuaternionMarks.orientation_is_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.orientation_is_y

/--
info: Obelisk.Junction.QuaternionMarks.orientation_is_y (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  (Obelisk.Junction.QuaternionMarks.toG q).2.2 = (↑(ObeliskV6.Bridges.QuaternionClass.y q) : ZMod 2)
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.orientation_is_y

/--
info: def Obelisk.Junction.QuaternionMarks.chr : ZMod 2 × ZMod 2 → ObeliskV6.Bridges.QuaternionClass.Q → ZMod 2 :=
fun (c : ZMod 2 × ZMod 2) (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  c.1 * (↑(ObeliskV6.Bridges.QuaternionClass.x q) : ZMod 2) + c.2 * (↑(ObeliskV6.Bridges.QuaternionClass.y q) : ZMod 2)
-/
#guard_msgs in
#print Obelisk.Junction.QuaternionMarks.chr

/--
info: def Obelisk.Junction.QuaternionMarks.vchar : ZMod 2 × ZMod 2 → Obelisk.Junction.Seam.Mark → ℤ :=
fun (c : ZMod 2 × ZMod 2) (m : Obelisk.Junction.Seam.Mark) => if c.1 * m.1 + c.2 * m.2 = 0 then 1 else -1
-/
#guard_msgs in
#print Obelisk.Junction.QuaternionMarks.vchar

/--
info: def Obelisk.Junction.QuaternionMarks.sgn : ZMod 2 → ℤ :=
fun (a : ZMod 2) => if a = 0 then 1 else -1
-/
#guard_msgs in
#print Obelisk.Junction.QuaternionMarks.sgn

/--
info: 'Obelisk.Junction.QuaternionMarks.character_states' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.character_states

/--
info: Obelisk.Junction.QuaternionMarks.character_states (c : ZMod 2 × ZMod 2) (q : ObeliskV6.Bridges.QuaternionClass.Q)
  (m : Obelisk.Junction.Seam.Mark) :
  (Obelisk.Junction.Seam.R (Obelisk.Junction.QuaternionMarks.toG q) (m, 0)).1 = 1 ∧
    Obelisk.Junction.QuaternionMarks.vchar c (Obelisk.Junction.Seam.act (Obelisk.Junction.QuaternionMarks.toG q) m) =
      Obelisk.Junction.QuaternionMarks.sgn (Obelisk.Junction.QuaternionMarks.chr c q) *
        Obelisk.Junction.QuaternionMarks.vchar c m
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.character_states

/--
info: 'Obelisk.Junction.QuaternionMarks.vchar_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.vchar_injective

/--
info: Obelisk.Junction.QuaternionMarks.vchar_injective (c d : ZMod 2 × ZMod 2) :
  (∀ (m : Obelisk.Junction.Seam.Mark),
      Obelisk.Junction.QuaternionMarks.vchar c m = Obelisk.Junction.QuaternionMarks.vchar d m) →
    c = d
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.vchar_injective

/--
info: def Obelisk.Junction.QuaternionMarks.oddTrace : ObeliskV6.Bridges.QuaternionClass.Q → ℤ :=
fun (q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  List.foldr
    (fun (m : Obelisk.Junction.Seam.Mark) (acc : ℤ) =>
      (if Obelisk.Junction.Seam.act (Obelisk.Junction.QuaternionMarks.toG q) m = m then
          Obelisk.Junction.Seam.ε (Obelisk.Junction.QuaternionMarks.toG q) m
        else 0) +
        acc)
    0 (List.flatMap (fun (j : ZMod 2) => List.map (fun (s : ZMod 2) => (j, s)) (List.finRange 2)) (List.finRange 2))
-/
#guard_msgs in
#print Obelisk.Junction.QuaternionMarks.oddTrace

/--
info: 'Obelisk.Junction.QuaternionMarks.odd_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.odd_trace

/--
info: Obelisk.Junction.QuaternionMarks.odd_trace (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  Obelisk.Junction.QuaternionMarks.oddTrace q = if q = 0 then 4 else if q = 4 then -4 else 0
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.odd_trace

/--
info: 'Obelisk.Junction.QuaternionMarks.involutions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.involutions

/--
info: Obelisk.Junction.QuaternionMarks.involutions (g : Obelisk.Junction.Seam.G) :
  Obelisk.Junction.Seam.gmul g g = Obelisk.Junction.Seam.gone ↔
    g ∈ [Obelisk.Junction.Seam.gone, (0, 2, 0), (0, 2, 1), (1, 3, 1), (2, 0, 0), (2, 0, 1), (2, 2, 0), (3, 1, 1)]
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.involutions

/--
info: def Obelisk.Junction.QuaternionMarks.els : List Obelisk.Junction.Seam.G :=
List.flatMap
  (fun (x : ZMod 4) =>
    List.flatMap (fun (y : ZMod 4) => List.map (fun (s : ZMod 2) => (x, y, s)) (List.finRange 2)) (List.finRange 4))
  (List.finRange 4)
-/
#guard_msgs in
#print Obelisk.Junction.QuaternionMarks.els

/--
info: 'Obelisk.Junction.QuaternionMarks.mem_els' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.mem_els

/--
info: Obelisk.Junction.QuaternionMarks.mem_els (g : Obelisk.Junction.Seam.G) : g ∈ Obelisk.Junction.QuaternionMarks.els
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.mem_els

/--
info: def Obelisk.Junction.QuaternionMarks.qcond : Obelisk.Junction.Seam.G →
  Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.G → Bool :=
fun (a b c : Obelisk.Junction.Seam.G) =>
  Obelisk.Junction.Seam.gmul a a == Obelisk.Junction.Seam.gmul b b &&
            Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.gmul a a) (Obelisk.Junction.Seam.gmul a a) ==
              Obelisk.Junction.Seam.gone &&
          Obelisk.Junction.Seam.gmul b a ==
            Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.gmul a a) (Obelisk.Junction.Seam.gmul a b) &&
        Obelisk.Junction.Seam.gmul c a == Obelisk.Junction.Seam.gmul a c &&
      Obelisk.Junction.Seam.gmul c b == Obelisk.Junction.Seam.gmul b c &&
    Obelisk.Junction.Seam.gmul c c == Obelisk.Junction.Seam.gone
-/
#guard_msgs in
#print Obelisk.Junction.QuaternionMarks.qcond

/--
info: 'Obelisk.Junction.QuaternionMarks.q8_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.q8_check

/--
info: Obelisk.Junction.QuaternionMarks.q8_check :
  (Obelisk.Junction.QuaternionMarks.els.all fun (a : Obelisk.Junction.Seam.G) =>
      Obelisk.Junction.QuaternionMarks.els.all fun (b : Obelisk.Junction.Seam.G) =>
        Obelisk.Junction.QuaternionMarks.els.all fun (c : Obelisk.Junction.Seam.G) =>
          !Obelisk.Junction.QuaternionMarks.qcond a b c ||
            (Obelisk.Junction.Seam.gmul a a == Obelisk.Junction.Seam.gone || c == Obelisk.Junction.Seam.gone ||
              c == Obelisk.Junction.Seam.gmul a a)) =
    true
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.q8_check

/--
info: 'Obelisk.Junction.QuaternionMarks.q8_central_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.q8_central_involution

/--
info: Obelisk.Junction.QuaternionMarks.q8_central_involution (a b c : Obelisk.Junction.Seam.G)
  (h1 : Obelisk.Junction.Seam.gmul a a = Obelisk.Junction.Seam.gmul b b)
  (h2 : Obelisk.Junction.Seam.gmul a a ≠ Obelisk.Junction.Seam.gone)
  (h3 :
    Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.gmul a a) (Obelisk.Junction.Seam.gmul a a) =
      Obelisk.Junction.Seam.gone)
  (h4 :
    Obelisk.Junction.Seam.gmul b a =
      Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.gmul a a) (Obelisk.Junction.Seam.gmul a b))
  (h5 : Obelisk.Junction.Seam.gmul c a = Obelisk.Junction.Seam.gmul a c)
  (h6 : Obelisk.Junction.Seam.gmul c b = Obelisk.Junction.Seam.gmul b c)
  (h7 : Obelisk.Junction.Seam.gmul c c = Obelisk.Junction.Seam.gone) :
  c = Obelisk.Junction.Seam.gone ∨ c = Obelisk.Junction.Seam.gmul a a
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.q8_central_involution

/--
info: 'Obelisk.Junction.QuaternionMarks.no_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.no_embedding

/--
info: Obelisk.Junction.QuaternionMarks.no_embedding (f : ObeliskV6.Bridges.QuaternionFourClass.G → Obelisk.Junction.Seam.G)
  (hf :
    ∀ (a b : ObeliskV6.Bridges.QuaternionFourClass.G),
      f (ObeliskV6.Bridges.QuaternionFourClass.gmul a b) = Obelisk.Junction.Seam.gmul (f a) (f b)) :
  ¬Function.Injective f
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.no_embedding

/--
info: 'Obelisk.Junction.QuaternionMarks.centraliser_of_Q8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.centraliser_of_Q8

/--
info: Obelisk.Junction.QuaternionMarks.centraliser_of_Q8 (g : Obelisk.Junction.Seam.G) :
  Obelisk.Junction.Seam.gmul g Obelisk.Junction.Seam.gu = Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gu g ∧
      Obelisk.Junction.Seam.gmul g Obelisk.Junction.Seam.gt = Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gt g ↔
    g = (0, 0, 0) ∨ g = (1, 3, 0) ∨ g = (2, 2, 0) ∨ g = (3, 1, 0)
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.centraliser_of_Q8

/--
info: 'Obelisk.Junction.QuaternionMarks.centre_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.centre_square

/--
info: Obelisk.Junction.QuaternionMarks.centre_square :
  Obelisk.Junction.Seam.gmul (1, 3, 0) (1, 3, 0) = Obelisk.Junction.Seam.gp
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.centre_square

/--
info: 'Obelisk.Junction.QuaternionMarks.t_not_central' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.QuaternionMarks.t_not_central

/--
info: Obelisk.Junction.QuaternionMarks.t_not_central :
  Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gt Obelisk.Junction.Seam.gu ≠
    Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gu Obelisk.Junction.Seam.gt
-/
#guard_msgs in
#check Obelisk.Junction.QuaternionMarks.t_not_central
