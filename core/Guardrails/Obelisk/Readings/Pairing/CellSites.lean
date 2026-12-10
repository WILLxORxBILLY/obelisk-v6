import Obelisk.Readings.Pairing.CellSites

/-! # Guard entries for `Obelisk.Readings.Pairing.CellSites`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/CellSites.lean` -/

/--
info: def ObeliskPairing.CellSites.Locality.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Locality.nbhd

/--
info: def ObeliskPairing.CellSites.Locality.ball : {S : Type} → (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x (ObeliskPairing.CellSites.Locality.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Locality.ball

/--
info: def ObeliskPairing.CellSites.Locality.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Locality.IsLocal

/--
info: def ObeliskPairing.CellSites.Locality.ad : {S Op : Type} →
  ObeliskPairing.CellSites.Locality.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.CellSites.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Locality.ad

/--
info: def ObeliskPairing.CellSites.Locality.adPow : {S Op : Type} →
  ObeliskPairing.CellSites.Locality.LocalAlgebra S Op → List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.CellSites.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Nat)
    (x_1 : Op) =>
  Nat.brecOn (motive := fun (x : Nat) => Op → Op) x (ObeliskPairing.CellSites.Locality.adPow._f A H) x_1
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Locality.adPow

/--
info: 'ObeliskPairing.CellSites.Locality.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Locality.ad_supp

/--
info: ObeliskPairing.CellSites.Locality.ad_supp {S Op : Type} (A : ObeliskPairing.CellSites.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.CellSites.Locality.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.CellSites.Locality.ad A H a) (ObeliskPairing.CellSites.Locality.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Locality.ad_supp

/--
info: 'ObeliskPairing.CellSites.Locality.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Locality.adPow_supp

/--
info: ObeliskPairing.CellSites.Locality.adPow_supp {S Op : Type} (A : ObeliskPairing.CellSites.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.CellSites.Locality.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.CellSites.Locality.adPow A H k a) (ObeliskPairing.CellSites.Locality.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Locality.adPow_supp

/--
info: 'ObeliskPairing.CellSites.Locality.outside_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Locality.outside_cone_commutes

/--
info: ObeliskPairing.CellSites.Locality.outside_cone_commutes {S Op : Type}
  (A : ObeliskPairing.CellSites.Locality.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.CellSites.Locality.IsLocal adj t.snd)
  (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(ObeliskPairing.CellSites.Locality.ball adj k X s ∧ Y s)) :
  A.br (ObeliskPairing.CellSites.Locality.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Locality.outside_cone_commutes

/--
info: def ObeliskPairing.CellSites.Cells.Bounded : ObeliskPairing.CellSites.Cells.Ratio →
  ObeliskPairing.CellSites.Cells.Cell → Prop :=
fun (r : ObeliskPairing.CellSites.Cells.Ratio) (c : ObeliskPairing.CellSites.Cells.Cell) =>
  c.x ≤ c.y ∧ r.q * c.y ≤ r.p * c.x
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Cells.Bounded

/--
info: def ObeliskPairing.CellSites.Cells.Crossed : ObeliskPairing.CellSites.Cells.Cell →
  ObeliskPairing.CellSites.Cells.Cell → Prop :=
fun (c d : ObeliskPairing.CellSites.Cells.Cell) => c.x ≤ d.y ∧ d.x ≤ c.y
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Cells.Crossed

/--
info: def ObeliskPairing.CellSites.Cells.touches : ObeliskPairing.CellSites.Cells.Ratio → Nat → Nat → Prop :=
fun (r : ObeliskPairing.CellSites.Cells.Ratio) (x u : Nat) => r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Cells.touches

/--
info: 'ObeliskPairing.CellSites.Cells.crossed_touches' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.crossed_touches

/--
info: ObeliskPairing.CellSites.Cells.crossed_touches (r : ObeliskPairing.CellSites.Cells.Ratio)
  (c d : ObeliskPairing.CellSites.Cells.Cell) (hc : ObeliskPairing.CellSites.Cells.Bounded r c)
  (hd : ObeliskPairing.CellSites.Cells.Bounded r d) (h : ObeliskPairing.CellSites.Cells.Crossed c d) :
  ObeliskPairing.CellSites.Cells.touches r c.x d.x
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.crossed_touches

/--
info: 'ObeliskPairing.CellSites.Cells.swap_touches' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.swap_touches

/--
info: ObeliskPairing.CellSites.Cells.swap_touches (r : ObeliskPairing.CellSites.Cells.Ratio)
  (c d : ObeliskPairing.CellSites.Cells.Cell) (hc : c.x ≤ c.y) (hd : d.x ≤ d.y)
  (h1 : ObeliskPairing.CellSites.Cells.Bounded r { x := c.x, y := d.y })
  (h2 : ObeliskPairing.CellSites.Cells.Bounded r { x := d.x, y := c.y }) :
  ObeliskPairing.CellSites.Cells.touches r c.x d.x
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.swap_touches

/--
info: 'ObeliskPairing.CellSites.Cells.touches_refl' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.touches_refl

/--
info: ObeliskPairing.CellSites.Cells.touches_refl (r : ObeliskPairing.CellSites.Cells.Ratio) (x : Nat) :
  ObeliskPairing.CellSites.Cells.touches r x x
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.touches_refl

/--
info: 'ObeliskPairing.CellSites.Cells.touches_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.touches_symm

/--
info: ObeliskPairing.CellSites.Cells.touches_symm (r : ObeliskPairing.CellSites.Cells.Ratio) {x u : Nat}
  (h : ObeliskPairing.CellSites.Cells.touches r x u) : ObeliskPairing.CellSites.Cells.touches r u x
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.touches_symm

/--
info: 'ObeliskPairing.CellSites.Cells.swap_term_local' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.swap_term_local

/--
info: ObeliskPairing.CellSites.Cells.swap_term_local (r : ObeliskPairing.CellSites.Cells.Ratio) (x u : Nat)
  (h : ObeliskPairing.CellSites.Cells.touches r x u) :
  ObeliskPairing.CellSites.Locality.IsLocal (ObeliskPairing.CellSites.Cells.touches r) fun (s : Nat) => s = x ∨ s = u
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.swap_term_local

/--
info: def ObeliskPairing.CellSites.Cells.Cone : ObeliskPairing.CellSites.Cells.Ratio → Nat → Nat → Nat → Prop :=
fun (r : ObeliskPairing.CellSites.Cells.Ratio) (k x0 u : Nat) => r.q ^ k * x0 ≤ r.p ^ k * u ∧ r.q ^ k * u ≤ r.p ^ k * x0
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Cells.Cone

/--
info: 'ObeliskPairing.CellSites.Cells.grow1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.grow1

/--
info: ObeliskPairing.CellSites.Cells.grow1 {p q k a b c : Nat} (h1 : q ^ k * a ≤ p ^ k * b) (h2 : q * b ≤ p * c) :
  q ^ (k + 1) * a ≤ p ^ (k + 1) * c
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.grow1

/--
info: 'ObeliskPairing.CellSites.Cells.grow2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.grow2

/--
info: ObeliskPairing.CellSites.Cells.grow2 {p q k a b c : Nat} (h1 : q * a ≤ p * b) (h2 : q ^ k * b ≤ p ^ k * c) :
  q ^ (k + 1) * a ≤ p ^ (k + 1) * c
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.grow2

/--
info: 'ObeliskPairing.CellSites.Cells.ball_in_cone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.ball_in_cone

/--
info: ObeliskPairing.CellSites.Cells.ball_in_cone (r : ObeliskPairing.CellSites.Cells.Ratio) (x0 k u : Nat) :
  ObeliskPairing.CellSites.Locality.ball (ObeliskPairing.CellSites.Cells.touches r) k (fun (s : Nat) => s = x0) u →
    ObeliskPairing.CellSites.Cells.Cone r k x0 u
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.ball_in_cone

/--
info: 'ObeliskPairing.CellSites.Cells.cell_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.cell_cone

/--
info: ObeliskPairing.CellSites.Cells.cell_cone {Op : Type} (r : ObeliskPairing.CellSites.Cells.Ratio)
  (A : ObeliskPairing.CellSites.Locality.LocalAlgebra Nat Op) (H : List (Op × (Nat → Prop)))
  (hH :
    ∀ (t : Op × (Nat → Prop)),
      t ∈ H →
        A.SuppIn t.fst t.snd ∧
          ObeliskPairing.CellSites.Locality.IsLocal (ObeliskPairing.CellSites.Cells.touches r) t.snd)
  (a : Op) (x0 : Nat) (ha : A.SuppIn a fun (s : Nat) => s = x0) (k : Nat) :
  A.SuppIn (ObeliskPairing.CellSites.Locality.adPow A H k a) (ObeliskPairing.CellSites.Cells.Cone r k x0)
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.cell_cone

/--
info: 'ObeliskPairing.CellSites.Cells.apex_unreachable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.apex_unreachable

/--
info: ObeliskPairing.CellSites.Cells.apex_unreachable (r : ObeliskPairing.CellSites.Cells.Ratio) (x0 : Nat) (hx0 : 0 < x0)
  (k : Nat) :
  ¬ObeliskPairing.CellSites.Locality.ball (ObeliskPairing.CellSites.Cells.touches r) k (fun (s : Nat) => s = x0) 0
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.apex_unreachable

/--
info: 'ObeliskPairing.CellSites.Cells.flat_cells_cross_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.flat_cells_cross_iff

/--
info: ObeliskPairing.CellSites.Cells.flat_cells_cross_iff (x u : Nat) :
  ObeliskPairing.CellSites.Cells.Crossed { x := x, y := x } { x := u, y := u } ↔ x = u
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.flat_cells_cross_iff

/--
info: def ObeliskPairing.CellSites.Cells.three : ObeliskPairing.CellSites.Cells.Ratio :=
{ p := 3, q := 1, q_pos := ObeliskPairing.CellSites.Cells.three._proof_1,
  q_le_p := ObeliskPairing.CellSites.Cells.three._proof_2 }
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Cells.three

/--
info: 'ObeliskPairing.CellSites.Cells.sharp_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.sharp_reach

/--
info: ObeliskPairing.CellSites.Cells.sharp_reach (k : Nat) :
  ObeliskPairing.CellSites.Locality.ball (ObeliskPairing.CellSites.Cells.touches ObeliskPairing.CellSites.Cells.three) k
    (fun (s : Nat) => s = 1) (3 ^ k)
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.sharp_reach

/--
info: 'ObeliskPairing.CellSites.Cells.sharp_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.CellSites.Cells.sharp_bound

/--
info: ObeliskPairing.CellSites.Cells.sharp_bound (k u : Nat)
  (h :
    ObeliskPairing.CellSites.Locality.ball (ObeliskPairing.CellSites.Cells.touches ObeliskPairing.CellSites.Cells.three)
      k (fun (s : Nat) => s = 1) u) :
  u ≤ 3 ^ k
-/
#guard_msgs in
#check ObeliskPairing.CellSites.Cells.sharp_bound

/-! ## Obelisk.Readings.Pairing.CellSites — `Obelisk/Readings/Pairing/CellSites.lean` -/

/--
info: structure ObeliskPairing.CellSites.Locality.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  ObeliskPairing.CellSites.Locality.LocalAlgebra.zero : Op
  ObeliskPairing.CellSites.Locality.LocalAlgebra.add : Op → Op → Op
  ObeliskPairing.CellSites.Locality.LocalAlgebra.br : Op → Op → Op
  ObeliskPairing.CellSites.Locality.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  ObeliskPairing.CellSites.Locality.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  ObeliskPairing.CellSites.Locality.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  ObeliskPairing.CellSites.Locality.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  ObeliskPairing.CellSites.Locality.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  ObeliskPairing.CellSites.Locality.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  ObeliskPairing.CellSites.Locality.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    ObeliskPairing.CellSites.Locality.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Locality.LocalAlgebra

/--
info: structure ObeliskPairing.CellSites.Cells.Ratio : Type
number of parameters: 0
fields:
  ObeliskPairing.CellSites.Cells.Ratio.p : Nat
  ObeliskPairing.CellSites.Cells.Ratio.q : Nat
  ObeliskPairing.CellSites.Cells.Ratio.q_pos : 0 < self.q
  ObeliskPairing.CellSites.Cells.Ratio.q_le_p : self.q ≤ self.p
constructor:
  ObeliskPairing.CellSites.Cells.Ratio.mk (p q : Nat) (q_pos : 0 < q) (q_le_p : q ≤ p) :
    ObeliskPairing.CellSites.Cells.Ratio
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Cells.Ratio

/--
info: structure ObeliskPairing.CellSites.Cells.Cell : Type
number of parameters: 0
fields:
  ObeliskPairing.CellSites.Cells.Cell.x : Nat
  ObeliskPairing.CellSites.Cells.Cell.y : Nat
constructor:
  ObeliskPairing.CellSites.Cells.Cell.mk (x y : Nat) : ObeliskPairing.CellSites.Cells.Cell
-/
#guard_msgs in
#print ObeliskPairing.CellSites.Cells.Cell
