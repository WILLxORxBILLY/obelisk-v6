import ObeliskV6.Bridges.QuaternionResolution

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionResolution`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionResolution — `core/ObeliskV6/Bridges/QuaternionResolution.lean` -/

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_nil

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_nil {n : Nat} (F : Fin n → Nat → Rat) :
  ObeliskV6.Cited.Comparison.evalP F [] = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_nil

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_cons

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_cons {n : Nat} (F : Fin n → Nat → Rat) (t : Int × Fin n × Nat)
  (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (t :: x) =
    (↑t.fst : Rat) * F t.snd.fst t.snd.snd + ObeliskV6.Cited.Comparison.evalP F x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_cons

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_append

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_append {n : Nat} (F : Fin n → Nat → Rat)
  (x y : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (x ++ y) =
    ObeliskV6.Cited.Comparison.evalP F x + ObeliskV6.Cited.Comparison.evalP F y
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_append

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_nil

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_nil {n : Nat} (F : Fin n → List (Fin n) → Rat) :
  ObeliskV6.Cited.Comparison.evalB F [] = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_nil

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_cons

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_cons {n : Nat} (F : Fin n → List (Fin n) → Rat)
  (t : Int × Fin n × List (Fin n)) (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (t :: x) =
    (↑t.fst : Rat) * F t.snd.fst t.snd.snd + ObeliskV6.Cited.Comparison.evalB F x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_cons

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_append

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_append {n : Nat} (F : Fin n → List (Fin n) → Rat)
  (x y : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (x ++ y) =
    ObeliskV6.Cited.Comparison.evalB F x + ObeliskV6.Cited.Comparison.evalB F y
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_append

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_congr

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_congr {n : Nat} (F F' : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.PChain n)
  (h : ∀ (t : Int × Fin n × Nat), t ∈ x → F t.snd.fst t.snd.snd = F' t.snd.fst t.snd.snd) :
  ObeliskV6.Cited.Comparison.evalP F x = ObeliskV6.Cited.Comparison.evalP F' x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_congr

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_const

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_const {n : Nat} (c : Rat) (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP (fun (x : Fin n) (x_1 : Nat) => c) x =
    c * ObeliskV6.Cited.Comparison.evalP (fun (x : Fin n) (x_1 : Nat) => 1) x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_const

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_zero

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_zero {n : Nat} (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB (fun (x : Fin n) (x_1 : List (Fin n)) => 0) x = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_zero

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_actP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_actP

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_actP {n : Nat} (mul : Fin n → Fin n → Fin n) (F : Fin n → Nat → Rat)
  (c : Int) (g : Fin n) (y : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Cited.Comparison.actP mul c g y) =
    (↑c : Rat) * ObeliskV6.Cited.Comparison.evalP (fun (g' : Fin n) (i : Nat) => F (mul g g') i) y
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_actP

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_dP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_dP

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_dP {n : Nat} (mul : Fin n → Fin n → Fin n)
  (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n) (k : Nat) (F : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Cited.Comparison.dP mul D k x) =
    ObeliskV6.Cited.Comparison.evalP
      (fun (g : Fin n) (i : Nat) =>
        ObeliskV6.Cited.Comparison.evalP (fun (g' : Fin n) (i' : Nat) => F (mul g g') i') (D k i))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_dP

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_scale

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_scale {n : Nat} (F : Fin n → Nat → Rat) (c : Int)
  (y : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (List.map (fun (s : Int × Fin n × Nat) => (c * s.fst, s.snd)) y) =
    (↑c : Rat) * ObeliskV6.Cited.Comparison.evalP F y
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_scale

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_sigP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_sigP

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_sigP {n : Nat}
  (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (k : Nat) (F : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Cited.Comparison.sigP S k x) =
    ObeliskV6.Cited.Comparison.evalP (fun (g : Fin n) (j : Nat) => ObeliskV6.Cited.Comparison.evalP F (S k g j)) x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_sigP

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_actB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_actB

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_actB {n : Nat} (mul : Fin n → Fin n → Fin n)
  (F : Fin n → List (Fin n) → Rat) (c : Int) (g : Fin n) (y : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.actB mul c g y) =
    (↑c : Rat) * ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (u : List (Fin n)) => F (mul g g') u) y
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_actB

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_phiP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_phiP

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_phiP {n : Nat} (mul : Fin n → Fin n → Fin n)
  (Φk : Nat → ObeliskV6.Cited.Comparison.BChain n) (F : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.phiP mul Φk x) =
    ObeliskV6.Cited.Comparison.evalP
      (fun (g : Fin n) (i : Nat) =>
        ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (u : List (Fin n)) => F (mul g g') u) (Φk i))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_phiP

/--
info: def ObeliskV6.Bridges.QuaternionResolution.sB : {n : Nat} →
  Fin n → ObeliskV6.Cited.Comparison.BChain n → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (e : Fin n) (x : ObeliskV6.Cited.Comparison.BChain n) =>
  List.map (fun (t : Int × Fin n × List (Fin n)) => (t.fst, e, t.snd.fst :: t.snd.snd)) x
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.sB

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_sB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_sB

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_sB {n : Nat} (e : Fin n) (F : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Bridges.QuaternionResolution.sB e x) =
    ObeliskV6.Cited.Comparison.evalB (fun (g : Fin n) (u : List (Fin n)) => F e (g :: u)) x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_sB

/--
info: def ObeliskV6.Bridges.QuaternionResolution.tailSum : {n : Nat} →
  (List (Fin n) → Rat) → List (Int × List (Fin n)) → Rat :=
fun {n : Nat} (w : List (Fin n) → Rat) (L : List (Int × List (Fin n))) =>
  (List.map (fun (s : Int × List (Fin n)) => (↑s.fst : Rat) * w s.snd) L).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.tailSum

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_faces

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_faces {n : Nat} (F : Fin n → List (Fin n) → Rat) (c : Int) (h : Fin n)
  (L : List (Int × List (Fin n))) :
  ObeliskV6.Cited.Comparison.evalB F (List.map (fun (s : Int × List (Fin n)) => (c * s.fst, h, s.snd)) L) =
    (↑c : Rat) * ObeliskV6.Bridges.QuaternionResolution.tailSum (F h) L
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_faces

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.tailSum_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.tailSum_neg

/--
info: ObeliskV6.Bridges.QuaternionResolution.tailSum_neg {n : Nat} (w : List (Fin n) → Rat) (a : Fin n)
  (L : List (Int × List (Fin n))) :
  ObeliskV6.Bridges.QuaternionResolution.tailSum w (List.map (fun (s : Int × List (Fin n)) => (-s.fst, a :: s.snd)) L) =
    -ObeliskV6.Bridges.QuaternionResolution.tailSum (fun (u : List (Fin n)) => w (a :: u)) L
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.tailSum_neg

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.sB_faces' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.sB_faces

/--
info: ObeliskV6.Bridges.QuaternionResolution.sB_faces {n : Nat} (e : Fin n) (c : Int) (g : Fin n)
  (L : List (Int × List (Fin n))) :
  ObeliskV6.Bridges.QuaternionResolution.sB e (List.map (fun (s : Int × List (Fin n)) => (c * s.fst, g, s.snd)) L) =
    List.map (fun (s : Int × List (Fin n)) => (-c * s.fst, e, s.snd))
      (List.map (fun (s : Int × List (Fin n)) => (-s.fst, g :: s.snd)) L)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.sB_faces

/--
info: def ObeliskV6.Bridges.QuaternionResolution.atEmpty : {n : Nat} → Rat → List (Fin n) → Rat :=
fun {n : Nat} (v : Rat) (x : List (Fin n)) =>
  match x with
  | [] => v
  | head :: tail => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.atEmpty

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.dB_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.dB_append

/--
info: ObeliskV6.Bridges.QuaternionResolution.dB_append {n : Nat} (mul : Fin n → Fin n → Fin n)
  (x y : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.dB mul (x ++ y) =
    ObeliskV6.Cited.Comparison.dB mul x ++ ObeliskV6.Cited.Comparison.dB mul y
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.dB_append

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.sB_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.sB_append

/--
info: ObeliskV6.Bridges.QuaternionResolution.sB_append {n : Nat} (e : Fin n) (x y : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Bridges.QuaternionResolution.sB e (x ++ y) =
    ObeliskV6.Bridges.QuaternionResolution.sB e x ++ ObeliskV6.Bridges.QuaternionResolution.sB e y
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.sB_append

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.dB_sB_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.dB_sB_one

/--
info: ObeliskV6.Bridges.QuaternionResolution.dB_sB_one {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (he : ∀ (a : Fin n), mul e a = a) (F : Fin n → List (Fin n) → Rat) (c : Int) (g : Fin n) (u : List (Fin n)) :
  ObeliskV6.Cited.Comparison.evalB F
        (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Bridges.QuaternionResolution.sB e [(c, g, u)])) +
      ObeliskV6.Cited.Comparison.evalB F
        (ObeliskV6.Bridges.QuaternionResolution.sB e (ObeliskV6.Cited.Comparison.dB mul [(c, g, u)])) =
    (↑c : Rat) * F g u - (↑c : Rat) * ObeliskV6.Bridges.QuaternionResolution.atEmpty (F e []) u
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.dB_sB_one

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.dB_sB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.dB_sB

/--
info: ObeliskV6.Bridges.QuaternionResolution.dB_sB {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (he : ∀ (a : Fin n), mul e a = a) (F : Fin n → List (Fin n) → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F
        (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Bridges.QuaternionResolution.sB e x)) +
      ObeliskV6.Cited.Comparison.evalB F
        (ObeliskV6.Bridges.QuaternionResolution.sB e (ObeliskV6.Cited.Comparison.dB mul x)) =
    ObeliskV6.Cited.Comparison.evalB F x -
      ObeliskV6.Cited.Comparison.evalB
        (fun (x : Fin n) (u : List (Fin n)) => ObeliskV6.Bridges.QuaternionResolution.atEmpty (F e []) u) x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.dB_sB

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_dB_actB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_dB_actB

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_dB_actB {n : Nat} (mul : Fin n → Fin n → Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (F : Fin n → List (Fin n) → Rat) (c : Int) (g : Fin n)
  (y : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Cited.Comparison.actB mul c g y)) =
    (↑c : Rat) *
      ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (u : List (Fin n)) => F (mul g g') u)
        (ObeliskV6.Cited.Comparison.dB mul y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_dB_actB

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalB_dB_phiP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalB_dB_phiP

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalB_dB_phiP {n : Nat} (mul : Fin n → Fin n → Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (Φk : Nat → ObeliskV6.Cited.Comparison.BChain n)
  (F : Fin n → List (Fin n) → Rat) (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Cited.Comparison.phiP mul Φk x)) =
    ObeliskV6.Cited.Comparison.evalP
      (fun (g : Fin n) (i : Nat) =>
        ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (u : List (Fin n)) => F (mul g g') u)
          (ObeliskV6.Cited.Comparison.dB mul (Φk i)))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalB_dB_phiP

/--
info: def ObeliskV6.Bridges.QuaternionResolution.phiOf : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    Fin n → (Nat → Nat → ObeliskV6.Cited.Comparison.PChain n) → Nat → Nat → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n)
    (x x_1 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → ObeliskV6.Cited.Comparison.BChain n) x
    (ObeliskV6.Bridges.QuaternionResolution.phiOf._f mul e D) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.phiOf

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.phiOf_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.phiOf_length

/--
info: ObeliskV6.Bridges.QuaternionResolution.phiOf_length {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n) (k j : Nat) (t : Int × Fin n × List (Fin n)) :
  t ∈ ObeliskV6.Bridges.QuaternionResolution.phiOf mul e D k j → t.snd.snd.length = k
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.phiOf_length

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.phi_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.phi_chain

/--
info: ObeliskV6.Bridges.QuaternionResolution.phi_chain {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (he : ∀ (a : Fin n), mul e a = a) (r : Nat → Nat)
  (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n)
  (hidx : ∀ (k j : Nat), j < r (k + 1) → ∀ (t : Int × Fin n × Nat), t ∈ D k j → t.snd.snd < r k)
  (haug : ∀ (j : Nat), j < r 1 → ObeliskV6.Cited.Comparison.evalP (fun (x : Fin n) (x_1 : Nat) => 1) (D 0 j) = 0)
  (hdd :
    ∀ (k j : Nat),
      j < r (k + 2) → ObeliskV6.Cited.Comparison.EqP (ObeliskV6.Cited.Comparison.dP mul D k (D (k + 1) j)) [])
  (k j : Nat) :
  j < r (k + 1) →
    ObeliskV6.Cited.Comparison.EqB
      (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Bridges.QuaternionResolution.phiOf mul e D (k + 1) j))
      (ObeliskV6.Cited.Comparison.phiP mul (ObeliskV6.Bridges.QuaternionResolution.phiOf mul e D k) (D k j))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.phi_chain

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.ev4_dB_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.ev4_dB_int

/--
info: ObeliskV6.Bridges.QuaternionResolution.ev4_dB_int {n : Nat} (mul : Fin n → Fin n → Fin n)
  (f : Fin n → Fin n → Fin n → Fin n → Rat) (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ mul f)
  (x : ObeliskV6.Cited.Comparison.BChain n) (hx : ∀ (t : Int × Fin n × List (Fin n)), t ∈ x → t.snd.snd.length = 5) :
  ∃ (m : Int), ObeliskV6.Cited.Comparison.ev4 f (ObeliskV6.Cited.Comparison.dB mul x) = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.ev4_dB_int

/--
info: def ObeliskV6.Bridges.QuaternionResolution.keyP : {n : Nat} → Int × Fin n × Nat → Nat :=
fun {n : Nat} (t : Int × Fin n × Nat) => t.snd.snd * n + (↑t.snd.fst : Nat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.keyP

/--
info: def ObeliskV6.Bridges.QuaternionResolution.insP : {n : Nat} →
  Int × Fin n × Nat → ObeliskV6.Cited.Comparison.PChain n → ObeliskV6.Cited.Comparison.PChain n :=
fun {n : Nat} (t : Int × Fin n × Nat) (x : ObeliskV6.Cited.Comparison.PChain n) =>
  List.brecOn x (ObeliskV6.Bridges.QuaternionResolution.insP._f t)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.insP

/--
info: def ObeliskV6.Bridges.QuaternionResolution.normP : {n : Nat} →
  ObeliskV6.Cited.Comparison.PChain n → ObeliskV6.Cited.Comparison.PChain n :=
fun {n : Nat} (x : ObeliskV6.Cited.Comparison.PChain n) =>
  List.foldr
    (fun (t : Int × Fin n × Nat) (acc : ObeliskV6.Cited.Comparison.PChain n) =>
      if t.fst = 0 then acc else ObeliskV6.Bridges.QuaternionResolution.insP t acc)
    [] x
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.normP

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_insP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_insP

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_insP {n : Nat} (F : Fin n → Nat → Rat) (t : Int × Fin n × Nat)
  (l : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Bridges.QuaternionResolution.insP t l) =
    ObeliskV6.Cited.Comparison.evalP F (t :: l)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_insP

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.evalP_normP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.evalP_normP

/--
info: ObeliskV6.Bridges.QuaternionResolution.evalP_normP {n : Nat} (F : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Bridges.QuaternionResolution.normP x) =
    ObeliskV6.Cited.Comparison.evalP F x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.evalP_normP

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.eqP_of_normP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.eqP_of_normP

/--
info: ObeliskV6.Bridges.QuaternionResolution.eqP_of_normP {n : Nat} {x y : ObeliskV6.Cited.Comparison.PChain n}
  (h : ObeliskV6.Bridges.QuaternionResolution.normP x = ObeliskV6.Bridges.QuaternionResolution.normP y) :
  ObeliskV6.Cited.Comparison.EqP x y
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.eqP_of_normP

/--
info: def ObeliskV6.Bridges.QuaternionResolution.r : Nat → Nat :=
fun (k : Nat) => [1, 3, 5, 6, 7, 9].getD k 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.r

/--
info: def ObeliskV6.Bridges.QuaternionResolution.Dtab : List
  (List (List (Int × ObeliskV6.Bridges.QuaternionFourClass.G × Nat))) :=
[[[(-1, 0, 0), (1, 8, 0)], [(-1, 0, 0), (1, 1, 0)], [(-1, 0, 0), (1, 2, 0)]],
  [[(1, 0, 0), (1, 8, 0)], [(-1, 0, 0), (1, 1, 0), (1, 0, 1), (-1, 8, 1)],
    [(-1, 0, 0), (1, 2, 0), (1, 0, 2), (-1, 8, 2)], [(1, 0, 1), (1, 3, 1), (-1, 0, 2), (1, 1, 2)],
    [(-1, 0, 1), (1, 2, 1), (1, 0, 2), (1, 7, 2)]],
  [[(-1, 0, 0), (1, 8, 0)], [(-1, 0, 0), (1, 1, 0), (-1, 0, 1), (-1, 8, 1)],
    [(-1, 0, 0), (1, 2, 0), (-1, 0, 2), (-1, 8, 2)],
    [(1, 0, 1), (1, 3, 1), (-1, 0, 2), (1, 1, 2), (-1, 0, 3), (1, 8, 3)],
    [(-1, 0, 1), (1, 2, 1), (1, 0, 2), (1, 7, 2), (-1, 0, 4), (1, 8, 4)],
    [(-1, 0, 3), (1, 2, 3), (-1, 0, 4), (1, 1, 4)]],
  [[(1, 0, 0), (1, 8, 0)], [(-1, 0, 0), (1, 1, 0), (1, 0, 1), (-1, 8, 1)],
    [(-1, 0, 0), (1, 2, 0), (1, 0, 2), (-1, 8, 2)], [(1, 0, 1), (1, 3, 1), (-1, 0, 2), (1, 1, 2), (1, 0, 3), (1, 8, 3)],
    [(-1, 0, 1), (1, 2, 1), (1, 0, 2), (1, 7, 2), (1, 0, 4), (1, 8, 4)],
    [(-1, 0, 3), (1, 2, 3), (-1, 0, 4), (1, 1, 4), (1, 0, 5), (-1, 8, 5)],
    [(1, 0, 5), (1, 1, 5), (1, 2, 5), (1, 3, 5), (1, 4, 5), (1, 5, 5), (1, 6, 5), (1, 7, 5)]],
  [[(-1, 0, 0), (1, 8, 0)], [(-1, 0, 0), (1, 1, 0), (-1, 0, 1), (-1, 8, 1)],
    [(-1, 0, 0), (1, 2, 0), (-1, 0, 2), (-1, 8, 2)],
    [(1, 0, 1), (1, 3, 1), (-1, 0, 2), (1, 1, 2), (-1, 0, 3), (1, 8, 3)],
    [(-1, 0, 1), (1, 2, 1), (1, 0, 2), (1, 7, 2), (-1, 0, 4), (1, 8, 4)],
    [(-1, 0, 3), (1, 2, 3), (-1, 0, 4), (1, 1, 4), (-1, 0, 5), (-1, 8, 5)],
    [(1, 0, 5), (1, 1, 5), (1, 2, 5), (1, 3, 5), (1, 4, 5), (1, 5, 5), (1, 6, 5), (1, 7, 5), (-1, 0, 6), (1, 8, 6)],
    [(-1, 0, 6), (1, 1, 6)], [(-1, 0, 6), (1, 2, 6)]]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.Dtab

/--
info: def ObeliskV6.Bridges.QuaternionResolution.S0tab : List
  (List (List (Int × ObeliskV6.Bridges.QuaternionFourClass.G × Nat))) :=
[[[], [(1, 0, 1)], [(1, 0, 2)], [(-1, 3, 1), (1, 0, 2)], [(1, 0, 1), (1, 1, 1)], [(1, 0, 1), (1, 1, 1), (1, 4, 1)],
    [(-1, 3, 1), (-1, 6, 1), (1, 0, 2)], [(1, 2, 1), (1, 0, 2)], [(1, 0, 0)], [(1, 1, 0), (1, 0, 1)],
    [(1, 2, 0), (1, 0, 2)], [(1, 3, 0), (-1, 3, 1), (1, 0, 2)], [(1, 4, 0), (1, 0, 1), (1, 1, 1)],
    [(1, 5, 0), (1, 0, 1), (1, 1, 1), (1, 4, 1)], [(1, 6, 0), (-1, 3, 1), (-1, 6, 1), (1, 0, 2)],
    [(1, 7, 0), (1, 2, 1), (1, 0, 2)]]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.S0tab

/--
info: def ObeliskV6.Bridges.QuaternionResolution.S1tab : List
  (List (List (Int × ObeliskV6.Bridges.QuaternionFourClass.G × Nat))) :=
[[[], [], [], [], [], [], [], [], [(1, 0, 0)], [(1, 1, 0)], [(1, 2, 0)], [(1, 3, 0)], [(1, 4, 0)], [(1, 5, 0)],
    [(1, 6, 0)], [(1, 7, 0)]],
  [[], [], [], [], [], [(1, 2, 3), (1, 5, 3), (-1, 0, 4), (1, 2, 4)], [],
    [(1, 0, 3), (1, 1, 3), (-1, 2, 3), (1, 4, 3), (1, 0, 4), (-1, 2, 4)], [(-1, 0, 1)], [(-1, 1, 1)], [(-1, 2, 1)],
    [(-1, 3, 1)], [(-1, 4, 1)], [(-1, 5, 1), (1, 2, 3), (1, 5, 3), (-1, 0, 4), (1, 2, 4)], [(-1, 6, 1)],
    [(-1, 7, 1), (1, 0, 3), (1, 1, 3), (-1, 2, 3), (1, 4, 3), (1, 0, 4), (-1, 2, 4)]],
  [[], [(1, 0, 3)], [(-1, 2, 3), (1, 0, 4)], [(-1, 2, 3), (-1, 3, 3), (1, 0, 4)], [(1, 0, 3), (1, 1, 3)],
    [(1, 2, 3), (-1, 0, 4), (1, 2, 4)], [(-1, 3, 3), (1, 5, 3), (-1, 6, 3), (1, 2, 4)], [(1, 0, 4)], [(-1, 0, 2)],
    [(-1, 1, 2), (1, 0, 3)], [(-1, 2, 2), (-1, 2, 3), (1, 0, 4)], [(-1, 3, 2), (-1, 2, 3), (-1, 3, 3), (1, 0, 4)],
    [(-1, 4, 2), (1, 0, 3), (1, 1, 3)], [(-1, 5, 2), (1, 2, 3), (-1, 0, 4), (1, 2, 4)],
    [(-1, 6, 2), (-1, 3, 3), (1, 5, 3), (-1, 6, 3), (1, 2, 4)], [(-1, 7, 2), (1, 0, 4)]]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.S1tab

/--
info: def ObeliskV6.Bridges.QuaternionResolution.S2tab : List
  (List (List (Int × ObeliskV6.Bridges.QuaternionFourClass.G × Nat))) :=
[[[], [], [], [], [], [], [], [], [(1, 0, 0)], [(1, 1, 0)], [(1, 2, 0)], [(1, 3, 0)], [(1, 4, 0)], [(1, 5, 0)],
    [(1, 6, 0)], [(1, 7, 0)]],
  [[], [], [], [], [], [], [], [], [(-1, 0, 1)], [(-1, 1, 1)], [(-1, 2, 1)], [(-1, 3, 1)], [(-1, 4, 1)], [(-1, 5, 1)],
    [(-1, 6, 1)], [(-1, 7, 1)]],
  [[], [], [], [], [], [], [], [], [(-1, 0, 2)], [(-1, 1, 2)], [(-1, 2, 2)], [(-1, 3, 2)], [(-1, 4, 2)], [(-1, 5, 2)],
    [(-1, 6, 2)], [(-1, 7, 2)]],
  [[], [], [], [], [], [], [], [(1, 0, 5), (1, 1, 5), (1, 4, 5), (1, 5, 5)], [(1, 0, 3)], [(1, 1, 3)], [(1, 2, 3)],
    [(1, 3, 3)], [(1, 4, 3)], [(1, 5, 3)], [(1, 6, 3)], [(1, 7, 3), (1, 0, 5), (1, 1, 5), (1, 4, 5), (1, 5, 5)]],
  [[], [(1, 0, 5)], [], [(-1, 3, 5)], [(1, 0, 5), (1, 1, 5)], [(1, 0, 5), (1, 1, 5), (1, 4, 5)],
    [(-1, 3, 5), (-1, 6, 5)], [(1, 2, 5)], [(1, 0, 4)], [(1, 1, 4), (1, 0, 5)], [(1, 2, 4)], [(1, 3, 4), (-1, 3, 5)],
    [(1, 4, 4), (1, 0, 5), (1, 1, 5)], [(1, 5, 4), (1, 0, 5), (1, 1, 5), (1, 4, 5)],
    [(1, 6, 4), (-1, 3, 5), (-1, 6, 5)], [(1, 7, 4), (1, 2, 5)]]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.S2tab

/--
info: def ObeliskV6.Bridges.QuaternionResolution.S3tab : List
  (List (List (Int × ObeliskV6.Bridges.QuaternionFourClass.G × Nat))) :=
[[[], [], [], [], [], [], [], [], [(1, 0, 0)], [(1, 1, 0)], [(1, 2, 0)], [(1, 3, 0)], [(1, 4, 0)], [(1, 5, 0)],
    [(1, 6, 0)], [(1, 7, 0)]],
  [[], [], [], [], [], [], [], [], [(-1, 0, 1)], [(-1, 1, 1)], [(-1, 2, 1)], [(-1, 3, 1)], [(-1, 4, 1)], [(-1, 5, 1)],
    [(-1, 6, 1)], [(-1, 7, 1)]],
  [[], [], [], [], [], [], [], [], [(-1, 0, 2)], [(-1, 1, 2)], [(-1, 2, 2)], [(-1, 3, 2)], [(-1, 4, 2)], [(-1, 5, 2)],
    [(-1, 6, 2)], [(-1, 7, 2)]],
  [[], [], [], [], [], [], [], [], [(1, 0, 3)], [(1, 1, 3)], [(1, 2, 3)], [(1, 3, 3)], [(1, 4, 3)], [(1, 5, 3)],
    [(1, 6, 3)], [(1, 7, 3)]],
  [[], [], [], [], [], [], [], [], [(1, 0, 4)], [(1, 1, 4)], [(1, 2, 4)], [(1, 3, 4)], [(1, 4, 4)], [(1, 5, 4)],
    [(1, 6, 4)], [(1, 7, 4)]],
  [[], [], [], [], [], [], [], [(1, 0, 6)], [(-1, 0, 5)], [(-1, 1, 5)], [(-1, 2, 5)], [(-1, 3, 5)], [(-1, 4, 5)],
    [(-1, 5, 5)], [(-1, 6, 5)], [(-1, 7, 5), (1, 0, 6)]]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.S3tab

/--
info: def ObeliskV6.Bridges.QuaternionResolution.D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain 16 :=
fun (k j : Nat) => (ObeliskV6.Bridges.QuaternionResolution.Dtab.getD k []).getD j []
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.D

/--
info: def ObeliskV6.Bridges.QuaternionResolution.S : Nat →
  ObeliskV6.Bridges.QuaternionFourClass.G → Nat → ObeliskV6.Cited.Comparison.PChain 16 :=
fun (k : Nat) (g : ObeliskV6.Bridges.QuaternionFourClass.G) (j : Nat) =>
  (([ObeliskV6.Bridges.QuaternionResolution.S0tab, ObeliskV6.Bridges.QuaternionResolution.S1tab,
                ObeliskV6.Bridges.QuaternionResolution.S2tab, ObeliskV6.Bridges.QuaternionResolution.S3tab].getD
            k []).getD
        j []).getD
    (↑g : Nat) []
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.S

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.r_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.r_zero

/--
info: ObeliskV6.Bridges.QuaternionResolution.r_zero : ObeliskV6.Bridges.QuaternionResolution.r 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.r_zero

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.r_big' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.r_big

/--
info: ObeliskV6.Bridges.QuaternionResolution.r_big (k : Nat) : ObeliskV6.Bridges.QuaternionResolution.r (k + 6) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.r_big

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.D_index' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.D_index

/--
info: ObeliskV6.Bridges.QuaternionResolution.D_index (k j : Nat) :
  j < ObeliskV6.Bridges.QuaternionResolution.r (k + 1) →
    ∀ (t : Int × Fin 16 × Nat),
      t ∈ ObeliskV6.Bridges.QuaternionResolution.D k j → t.snd.snd < ObeliskV6.Bridges.QuaternionResolution.r k
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.D_index

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.S_index' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.S_index

/--
info: ObeliskV6.Bridges.QuaternionResolution.S_index (k : Nat) (g : ObeliskV6.Bridges.QuaternionFourClass.G) (j : Nat) :
  j < ObeliskV6.Bridges.QuaternionResolution.r k →
    ∀ (t : Int × Fin 16 × Nat),
      t ∈ ObeliskV6.Bridges.QuaternionResolution.S k g j → t.snd.snd < ObeliskV6.Bridges.QuaternionResolution.r (k + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.S_index

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.aug_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.aug_zero

/--
info: ObeliskV6.Bridges.QuaternionResolution.aug_zero (j : Nat) :
  j < ObeliskV6.Bridges.QuaternionResolution.r 1 →
    ObeliskV6.Cited.Comparison.evalP (fun (x : Fin 16) (x_1 : Nat) => 1)
        (ObeliskV6.Bridges.QuaternionResolution.D 0 j) =
      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.aug_zero

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.dd_normal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.dd_normal

/--
info: ObeliskV6.Bridges.QuaternionResolution.dd_normal (k : Nat) :
  k < 4 →
    ∀ (j : Nat),
      j < ObeliskV6.Bridges.QuaternionResolution.r (k + 2) →
        ObeliskV6.Bridges.QuaternionResolution.normP
            (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
              ObeliskV6.Bridges.QuaternionResolution.D k (ObeliskV6.Bridges.QuaternionResolution.D (k + 1) j)) =
          []
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.dd_normal

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.dd_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.dd_zero

/--
info: ObeliskV6.Bridges.QuaternionResolution.dd_zero (k j : Nat) :
  j < ObeliskV6.Bridges.QuaternionResolution.r (k + 2) →
    ObeliskV6.Cited.Comparison.EqP
      (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul ObeliskV6.Bridges.QuaternionResolution.D
        k (ObeliskV6.Bridges.QuaternionResolution.D (k + 1) j))
      []
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.dd_zero

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.contract_zero_normal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.contract_zero_normal

/--
info: ObeliskV6.Bridges.QuaternionResolution.contract_zero_normal (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionResolution.normP
      (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul ObeliskV6.Bridges.QuaternionResolution.D
          0 (ObeliskV6.Bridges.QuaternionResolution.S 0 g 0) ++
        [(1, 0, 0)]) =
    ObeliskV6.Bridges.QuaternionResolution.normP [(1, g, 0)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.contract_zero_normal

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.contract_one_normal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.contract_one_normal

/--
info: ObeliskV6.Bridges.QuaternionResolution.contract_one_normal (g : ObeliskV6.Bridges.QuaternionFourClass.G) (j : Nat) :
  j < ObeliskV6.Bridges.QuaternionResolution.r 1 →
    ObeliskV6.Bridges.QuaternionResolution.normP
        (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
            ObeliskV6.Bridges.QuaternionResolution.D 1 (ObeliskV6.Bridges.QuaternionResolution.S 1 g j) ++
          ObeliskV6.Cited.Comparison.sigP ObeliskV6.Bridges.QuaternionResolution.S 0
            (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
              ObeliskV6.Bridges.QuaternionResolution.D 0 [(1, g, j)])) =
      ObeliskV6.Bridges.QuaternionResolution.normP [(1, g, j)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.contract_one_normal

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.contract_two_normal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.contract_two_normal

/--
info: ObeliskV6.Bridges.QuaternionResolution.contract_two_normal (g : ObeliskV6.Bridges.QuaternionFourClass.G) (j : Nat) :
  j < ObeliskV6.Bridges.QuaternionResolution.r 2 →
    ObeliskV6.Bridges.QuaternionResolution.normP
        (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
            ObeliskV6.Bridges.QuaternionResolution.D 2 (ObeliskV6.Bridges.QuaternionResolution.S 2 g j) ++
          ObeliskV6.Cited.Comparison.sigP ObeliskV6.Bridges.QuaternionResolution.S 1
            (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
              ObeliskV6.Bridges.QuaternionResolution.D 1 [(1, g, j)])) =
      ObeliskV6.Bridges.QuaternionResolution.normP [(1, g, j)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.contract_two_normal

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.contract_three_normal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.contract_three_normal

/--
info: ObeliskV6.Bridges.QuaternionResolution.contract_three_normal (g : ObeliskV6.Bridges.QuaternionFourClass.G) (j : Nat) :
  j < ObeliskV6.Bridges.QuaternionResolution.r 3 →
    ObeliskV6.Bridges.QuaternionResolution.normP
        (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
            ObeliskV6.Bridges.QuaternionResolution.D 3 (ObeliskV6.Bridges.QuaternionResolution.S 3 g j) ++
          ObeliskV6.Cited.Comparison.sigP ObeliskV6.Bridges.QuaternionResolution.S 2
            (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
              ObeliskV6.Bridges.QuaternionResolution.D 2 [(1, g, j)])) =
      ObeliskV6.Bridges.QuaternionResolution.normP [(1, g, j)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.contract_three_normal

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.contract_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.contract_succ

/--
info: ObeliskV6.Bridges.QuaternionResolution.contract_succ (k : Nat) (g : ObeliskV6.Bridges.QuaternionFourClass.G) (j : Nat) :
  k < 3 →
    j < ObeliskV6.Bridges.QuaternionResolution.r (k + 1) →
      ObeliskV6.Cited.Comparison.EqP
        (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
            ObeliskV6.Bridges.QuaternionResolution.D (k + 1) (ObeliskV6.Bridges.QuaternionResolution.S (k + 1) g j) ++
          ObeliskV6.Cited.Comparison.sigP ObeliskV6.Bridges.QuaternionResolution.S k
            (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul
              ObeliskV6.Bridges.QuaternionResolution.D k [(1, g, j)]))
        [(1, g, j)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.contract_succ

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.contract_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.contract_zero

/--
info: ObeliskV6.Bridges.QuaternionResolution.contract_zero (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Cited.Comparison.EqP
    (ObeliskV6.Cited.Comparison.dP ObeliskV6.Bridges.QuaternionFourClass.gmul ObeliskV6.Bridges.QuaternionResolution.D 0
        (ObeliskV6.Bridges.QuaternionResolution.S 0 g 0) ++
      [(1, 0, 0)])
    [(1, g, 0)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.contract_zero

/--
info: def ObeliskV6.Bridges.QuaternionResolution.Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain 16 :=
ObeliskV6.Bridges.QuaternionResolution.phiOf ObeliskV6.Bridges.QuaternionFourClass.gmul 0
  ObeliskV6.Bridges.QuaternionResolution.D
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionResolution.Φ

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.gmul_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.gmul_one

/--
info: ObeliskV6.Bridges.QuaternionResolution.gmul_one (a : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.gmul 0 a = a ∧ ObeliskV6.Bridges.QuaternionFourClass.gmul a 0 = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.gmul_one

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.gmul_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.gmul_inv

/--
info: ObeliskV6.Bridges.QuaternionResolution.gmul_inv (a : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ∃ (b : ObeliskV6.Bridges.QuaternionFourClass.G),
    ObeliskV6.Bridges.QuaternionFourClass.gmul a b = 0 ∧ ObeliskV6.Bridges.QuaternionFourClass.gmul b a = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.gmul_inv

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.Φ_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.Φ_chain

/--
info: ObeliskV6.Bridges.QuaternionResolution.Φ_chain (k j : Nat) :
  j < ObeliskV6.Bridges.QuaternionResolution.r (k + 1) →
    ObeliskV6.Cited.Comparison.EqB
      (ObeliskV6.Cited.Comparison.dB ObeliskV6.Bridges.QuaternionFourClass.gmul
        (ObeliskV6.Bridges.QuaternionResolution.Φ (k + 1) j))
      (ObeliskV6.Cited.Comparison.phiP ObeliskV6.Bridges.QuaternionFourClass.gmul
        (ObeliskV6.Bridges.QuaternionResolution.Φ k) (ObeliskV6.Bridges.QuaternionResolution.D k j))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.Φ_chain

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.pullbacks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.pullbacks

/--
info: ObeliskV6.Bridges.QuaternionResolution.pullbacks (j : Nat) :
  j < 7 →
    ObeliskV6.Cited.Comparison.ev4
          (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
          (ObeliskV6.Bridges.QuaternionResolution.Φ 4 j) =
        [0, 0, 0, 0, 0, 1 / 2, 0].getD j 0 ∧
      ObeliskV6.Cited.Comparison.ev4
            (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
            (ObeliskV6.Bridges.QuaternionResolution.Φ 4 j) =
          [0, 1 / 2, 0, 0, 0, 0, 0].getD j 0 ∧
        ObeliskV6.Cited.Comparison.ev4
            (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3)
            (ObeliskV6.Bridges.QuaternionResolution.Φ 4 j) =
          [0, 0, 1 / 2, 0, 0, 0, 0].getD j 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.pullbacks

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.x_le' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.x_le

/--
info: ObeliskV6.Bridges.QuaternionResolution.x_le (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.x q ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.x_le

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.y_le' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.y_le

/--
info: ObeliskV6.Bridges.QuaternionResolution.y_le (q : ObeliskV6.Bridges.QuaternionClass.Q) :
  ObeliskV6.Bridges.QuaternionClass.y q ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.y_le

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.le_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.le_one

/--
info: ObeliskV6.Bridges.QuaternionResolution.le_one (m : Nat) (h : m ≤ 1) : m = 0 ∨ m = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.le_one

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.xa3_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.xa3_cocycle

/--
info: ObeliskV6.Bridges.QuaternionResolution.xa3_cocycle (g h k l m : ObeliskV6.Bridges.QuaternionFourClass.G) :
  (ObeliskV6.Bridges.QuaternionFourClass.xa3 h k l m +
                ObeliskV6.Bridges.QuaternionFourClass.xa3 (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) k l m +
              ObeliskV6.Bridges.QuaternionFourClass.xa3 g (ObeliskV6.Bridges.QuaternionFourClass.gmul h k) l m +
            ObeliskV6.Bridges.QuaternionFourClass.xa3 g h (ObeliskV6.Bridges.QuaternionFourClass.gmul k l) m +
          ObeliskV6.Bridges.QuaternionFourClass.xa3 g h k (ObeliskV6.Bridges.QuaternionFourClass.gmul l m) +
        ObeliskV6.Bridges.QuaternionFourClass.xa3 g h k l) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.xa3_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.ya3_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.ya3_cocycle

/--
info: ObeliskV6.Bridges.QuaternionResolution.ya3_cocycle (g h k l m : ObeliskV6.Bridges.QuaternionFourClass.G) :
  (ObeliskV6.Bridges.QuaternionFourClass.ya3 h k l m +
                ObeliskV6.Bridges.QuaternionFourClass.ya3 (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) k l m +
              ObeliskV6.Bridges.QuaternionFourClass.ya3 g (ObeliskV6.Bridges.QuaternionFourClass.gmul h k) l m +
            ObeliskV6.Bridges.QuaternionFourClass.ya3 g h (ObeliskV6.Bridges.QuaternionFourClass.gmul k l) m +
          ObeliskV6.Bridges.QuaternionFourClass.ya3 g h k (ObeliskV6.Bridges.QuaternionFourClass.gmul l m) +
        ObeliskV6.Bridges.QuaternionFourClass.ya3 g h k l) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.ya3_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.cocycleQZ_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.cocycleQZ_half

/--
info: ObeliskV6.Bridges.QuaternionResolution.cocycleQZ_half
  (c :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat)
  (hc :
    ∀ (g h k l m : ObeliskV6.Bridges.QuaternionFourClass.G),
      (c h k l m + c (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) k l m +
                  c g (ObeliskV6.Bridges.QuaternionFourClass.gmul h k) l m +
                c g h (ObeliskV6.Bridges.QuaternionFourClass.gmul k l) m +
              c g h k (ObeliskV6.Bridges.QuaternionFourClass.gmul l m) +
            c g h k l) %
          2 =
        0) :
  ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul
    (ObeliskV6.Bridges.QuaternionFourClass.half4 c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.cocycleQZ_half

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.cocycleQZ_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.cocycleQZ_comb

/--
info: ObeliskV6.Bridges.QuaternionResolution.cocycleQZ_comb
  (mul :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G)
  (f u v w :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (a b c : Nat) (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ mul f)
  (hu : ObeliskV6.Cited.PointedMorita.CocycleQZ mul u) (hv : ObeliskV6.Cited.PointedMorita.CocycleQZ mul v)
  (hw : ObeliskV6.Cited.PointedMorita.CocycleQZ mul w) :
  ObeliskV6.Cited.PointedMorita.CocycleQZ mul fun (g h k l : Fin 16) =>
    f g h k l - (↑a : Rat) * u g h k l - (↑b : Rat) * v g h k l - (↑c : Rat) * w g h k l
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.cocycleQZ_comb

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.f4_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.f4_comb

/--
info: ObeliskV6.Bridges.QuaternionResolution.f4_comb
  (f u v w :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (a b c : Rat) (t : List ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Cited.Comparison.f4 (fun (g h k l : Fin 16) => f g h k l - a * u g h k l - b * v g h k l - c * w g h k l)
      t =
    ObeliskV6.Cited.Comparison.f4 f t - a * ObeliskV6.Cited.Comparison.f4 u t - b * ObeliskV6.Cited.Comparison.f4 v t -
      c * ObeliskV6.Cited.Comparison.f4 w t
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.f4_comb

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.ev4_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.ev4_comb

/--
info: ObeliskV6.Bridges.QuaternionResolution.ev4_comb
  (f u v w :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (a b c : Rat) (x : ObeliskV6.Cited.Comparison.BChain 16) :
  ObeliskV6.Cited.Comparison.ev4 (fun (g h k l : Fin 16) => f g h k l - a * u g h k l - b * v g h k l - c * w g h k l)
      x =
    ObeliskV6.Cited.Comparison.ev4 f x - a * ObeliskV6.Cited.Comparison.ev4 u x -
        b * ObeliskV6.Cited.Comparison.ev4 v x -
      c * ObeliskV6.Cited.Comparison.ev4 w x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.ev4_comb

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.pull_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.pull_int

/--
info: ObeliskV6.Bridges.QuaternionResolution.pull_int
  (f :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f) (j : Nat)
  (hj : j < ObeliskV6.Bridges.QuaternionResolution.r 5) :
  ∃ (m : Int),
    ObeliskV6.Cited.Comparison.evalP
        (fun (x : Fin 16) (i : Nat) => ObeliskV6.Cited.Comparison.ev4 f (ObeliskV6.Bridges.QuaternionResolution.Φ 4 i))
        (ObeliskV6.Bridges.QuaternionResolution.D 4 j) =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.pull_int

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.parity

/--
info: ObeliskV6.Bridges.QuaternionResolution.parity (n : Int) (A : Rat) (hA : 2 * A = -(↑n : Rat)) :
  ∃ (m : Int), A - (↑(n % 2).toNat : Rat) * (1 / 2) = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.parity

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.spanned_by_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.spanned_by_three

/--
info: ObeliskV6.Bridges.QuaternionResolution.spanned_by_three
  (hC : ObeliskV6.Cited.Comparison.ComparisonH4 ObeliskV6.Bridges.QuaternionFourClass.gmul 0) :
  ObeliskV6.Cited.PointedMorita.SpannedBy3 ObeliskV6.Bridges.QuaternionFourClass.gmul
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.spanned_by_three

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.only_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.only_blind

/--
info: ObeliskV6.Bridges.QuaternionResolution.only_blind
  (hC : ObeliskV6.Cited.Comparison.ComparisonH4 ObeliskV6.Bridges.QuaternionFourClass.gmul 0)
  (f :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f)
  (hi :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mi f)
  (hj :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mj f) :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.univ f ∨
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k l : Fin 16) =>
      f g h k l - ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om g h k l
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.only_blind

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.forced_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.forced_twist

/--
info: ObeliskV6.Bridges.QuaternionResolution.forced_twist
  (hC : ObeliskV6.Cited.Comparison.ComparisonH4 ObeliskV6.Bridges.QuaternionFourClass.gmul 0)
  (f :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f)
  (hi :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mi f)
  (hj :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mj f)
  (hs : ∀ (M : Int), ObeliskV6.Bridges.QuaternionDomainWall.sp f ≠ (↑M : Rat)) :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k l : Fin 16) =>
    f g h k l - ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om g h k l
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.forced_twist

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.forced_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.forced_zero

/--
info: ObeliskV6.Bridges.QuaternionResolution.forced_zero
  (hC : ObeliskV6.Cited.Comparison.ComparisonH4 ObeliskV6.Bridges.QuaternionFourClass.gmul 0)
  (f :
    ObeliskV6.Bridges.QuaternionFourClass.G →
      ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat)
  (hf : ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f)
  (hi :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mi f)
  (hj :
    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.QuaternionFourClass.Mj f)
  (hs : ∃ (M : Int), ObeliskV6.Bridges.QuaternionDomainWall.sp f = (↑M : Rat)) :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.univ f
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.forced_zero

/--
info: 'ObeliskV6.Bridges.QuaternionResolution.boundary_two_category' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionResolution.boundary_two_category

/--
info: ObeliskV6.Bridges.QuaternionResolution.boundary_two_category (isZero : List (Nat × Nat × Nat × Nat) → Prop)
  (hasQ8 : Prop) (hF : ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols isZero)
  (hW : ObeliskV6.Cited.QuaternionEmbedding.WittQ8 isZero hasQ8)
  (hC : ObeliskV6.Cited.Comparison.ComparisonH4 ObeliskV6.Bridges.QuaternionFourClass.gmul 0)
  (morita :
    (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) →
      (ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G →
            ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
        Prop)
  (hD :
    ∀ (A : Fin 16 → Bool),
      ObeliskV6.Cited.PointedMorita.PointedMoritaCriterion ObeliskV6.Bridges.QuaternionFourClass.gmul A (morita A))
  (centreEquiv :
    (ObeliskV6.Bridges.QuaternionFourClass.G →
        ObeliskV6.Bridges.QuaternionFourClass.G →
          ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat) →
      Prop)
  (hCe :
    ObeliskV6.Cited.PointedMorita.CentreDetectsMorita centreEquiv (morita ObeliskV6.Bridges.QuaternionFourClass.univ)) :
  hasQ8 ∧
    (¬morita ObeliskV6.Bridges.QuaternionFourClass.univ ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc ∧
        ∀ (A : ObeliskV6.Bridges.QuaternionFourClass.G → Bool),
          (∀ (a b : ObeliskV6.Bridges.QuaternionFourClass.G),
              A a = true →
                A b = true →
                  ObeliskV6.Bridges.QuaternionFourClass.gmul a b = ObeliskV6.Bridges.QuaternionFourClass.gmul b a) →
            morita A ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc) ∧
      ¬centreEquiv ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc ∧
        (∀
            (f :
              ObeliskV6.Bridges.QuaternionFourClass.G →
                ObeliskV6.Bridges.QuaternionFourClass.G →
                  ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat),
            ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f →
              ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                  ObeliskV6.Bridges.QuaternionFourClass.Mi f →
                ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                    ObeliskV6.Bridges.QuaternionFourClass.Mj f →
                  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                      ObeliskV6.Bridges.QuaternionFourClass.univ f ∨
                    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                      ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k l : Fin 16) =>
                      f g h k l - ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc g h k l) ∧
          ∀
            (f :
              ObeliskV6.Bridges.QuaternionFourClass.G →
                ObeliskV6.Bridges.QuaternionFourClass.G →
                  ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Rat),
            ObeliskV6.Cited.PointedMorita.CocycleQZ ObeliskV6.Bridges.QuaternionFourClass.gmul f →
              ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                  ObeliskV6.Bridges.QuaternionFourClass.Mi f →
                ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                    ObeliskV6.Bridges.QuaternionFourClass.Mj f →
                  (∀ (M : Int), ObeliskV6.Bridges.QuaternionDomainWall.sp f ≠ (↑M : Rat)) →
                    ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
                      ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k l : Fin 16) =>
                      f g h k l - ObeliskV6.Bridges.BoundaryTwoCategory.C.assoc g h k l
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionResolution.boundary_two_category
