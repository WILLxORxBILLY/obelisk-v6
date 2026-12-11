import ObeliskV6.Bridges.ComparisonTheorem

/-! # Guard entries for `ObeliskV6.Bridges.ComparisonTheorem`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ComparisonTheorem — `core/ObeliskV6/Bridges/ComparisonTheorem.lean` -/

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_congr

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_congr {n : Nat} (F F' : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n)
  (h : ∀ (t : Int × Fin n × List (Fin n)), t ∈ x → F t.snd.fst t.snd.snd = F' t.snd.fst t.snd.snd) :
  ObeliskV6.Cited.Comparison.evalB F x = ObeliskV6.Cited.Comparison.evalB F' x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_congr

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_single

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_single {n : Nat} (F : Fin n → List (Fin n) → Rat) (c : Int) (g : Fin n)
  (u : List (Fin n)) : ObeliskV6.Cited.Comparison.evalB F [(c, g, u)] = (↑c : Rat) * F g u
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_single

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.tailSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.tailSum_zero

/--
info: ObeliskV6.Bridges.ComparisonTheorem.tailSum_zero {n : Nat} (L : List (Int × List (Fin n))) :
  ObeliskV6.Bridges.QuaternionResolution.tailSum (fun (x : List (Fin n)) => 0) L = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.tailSum_zero

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_single

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_single {n : Nat} (mul : Fin n → Fin n → Fin n)
  (F : Fin n → List (Fin n) → Rat) (c : Int) (g : Fin n) (u : List (Fin n)) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul [(c, g, u)]) =
    (↑c : Rat) * ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul [(1, g, u)])
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_single

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_lin

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_lin {n : Nat} (mul : Fin n → Fin n → Fin n)
  (F : Fin n → List (Fin n) → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul x) =
    ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (u : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul [(1, g, u)]))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_lin

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_e

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_e {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hr : ∀ (a : Fin n), mul a e = a)
  (F : Fin n → List (Fin n) → Rat) (g : Fin n) (u : List (Fin n)) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul [(1, g, u)]) =
    ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (v : List (Fin n)) => F (mul g g') v)
      (ObeliskV6.Cited.Comparison.dB mul [(1, e, u)])
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_e

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_G' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_G

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_G {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hr : ∀ (a : Fin n), mul a e = a)
  (F : Fin n → List (Fin n) → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul x) =
    ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (u : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (v : List (Fin n)) => F (mul g g') v)
          (ObeliskV6.Cited.Comparison.dB mul [(1, e, u)]))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_G

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_ddB_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_ddB_e

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_ddB_e {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hr : ∀ (a : Fin n), mul a e = a)
  (F : Fin n → List (Fin n) → Rat) (g : Fin n) (u : List (Fin n)) :
  ObeliskV6.Cited.Comparison.evalB F
      (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Cited.Comparison.dB mul [(1, g, u)])) =
    ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (v : List (Fin n)) => F (mul g g') v)
      (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Cited.Comparison.dB mul [(1, e, u)]))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_ddB_e

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.atEmpty_dB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.atEmpty_dB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.atEmpty_dB {n : Nat} (mul : Fin n → Fin n → Fin n) (k : Rat) (a : Fin n)
  (v : List (Fin n)) :
  ObeliskV6.Cited.Comparison.evalB
      (fun (x : Fin n) (u : List (Fin n)) => ObeliskV6.Bridges.QuaternionResolution.atEmpty k u)
      (ObeliskV6.Cited.Comparison.dB mul [(1, a, v)]) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.atEmpty_dB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.bar_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.bar_dd

/--
info: ObeliskV6.Bridges.ComparisonTheorem.bar_dd {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hl : ∀ (a : Fin n), mul e a = a)
  (hr : ∀ (a : Fin n), mul a e = a) (u : List (Fin n)) (g : Fin n) (F : Fin n → List (Fin n) → Rat) :
  ObeliskV6.Cited.Comparison.evalB F
      (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Cited.Comparison.dB mul [(1, g, u)])) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.bar_dd

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.bar_dd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.bar_dd_eq

/--
info: ObeliskV6.Bridges.ComparisonTheorem.bar_dd_eq {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hl : ∀ (a : Fin n), mul e a = a)
  (hr : ∀ (a : Fin n), mul a e = a) (F : Fin n → List (Fin n) → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Cited.Comparison.dB mul x)) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.bar_dd_eq

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.bdTail_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.bdTail_length

/--
info: ObeliskV6.Bridges.ComparisonTheorem.bdTail_length {n : Nat} (mul : Fin n → Fin n → Fin n) (u : List (Fin n))
  (s : Int × List (Fin n)) : s ∈ ObeliskV6.Cited.Comparison.bdTail mul u → s.snd.length + 1 = u.length
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.bdTail_length

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.dB_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.dB_length

/--
info: ObeliskV6.Bridges.ComparisonTheorem.dB_length {n : Nat} (mul : Fin n → Fin n → Fin n) (c : Int) (g : Fin n)
  (u : List (Fin n)) (t : Int × Fin n × List (Fin n)) :
  t ∈ ObeliskV6.Cited.Comparison.dB mul [(c, g, u)] → t.snd.snd.length + 1 = u.length
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.dB_length

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_single

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_single {n : Nat} (F : Fin n → Nat → Rat) (c : Int) (g : Fin n) (j : Nat) :
  ObeliskV6.Cited.Comparison.evalP F [(c, g, j)] = (↑c : Rat) * F g j
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_single

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_sub

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_sub {n : Nat} (F G : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP (fun (g : Fin n) (j : Nat) => F g j - G g j) x =
    ObeliskV6.Cited.Comparison.evalP F x - ObeliskV6.Cited.Comparison.evalP G x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_sub

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_add

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_add {n : Nat} (F G : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP (fun (g : Fin n) (j : Nat) => F g j + G g j) x =
    ObeliskV6.Cited.Comparison.evalP F x + ObeliskV6.Cited.Comparison.evalP G x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_add

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_zero

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_zero {n : Nat} (x : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP (fun (x : Fin n) (x_1 : Nat) => 0) x = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_zero

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_int

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_int {n : Nat} (F : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.PChain n)
  (h : ∀ (t : Int × Fin n × Nat), t ∈ x → ∃ (m : Int), F t.snd.fst t.snd.snd = (↑m : Rat)) :
  ∃ (m : Int), ObeliskV6.Cited.Comparison.evalP F x = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_int

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_dP_sigP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_dP_sigP

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_dP_sigP {n : Nat} (mul : Fin n → Fin n → Fin n)
  (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n) (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n)
  (k : Nat) (F : Fin n → Nat → Rat) (y : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Cited.Comparison.dP mul D k (ObeliskV6.Cited.Comparison.sigP S k y)) =
    ObeliskV6.Cited.Comparison.evalP
      (fun (g : Fin n) (j : Nat) =>
        ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Cited.Comparison.dP mul D k (S k g j)))
      y
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_dP_sigP

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_sigP_dP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_sigP_dP

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_sigP_dP {n : Nat} (mul : Fin n → Fin n → Fin n)
  (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n) (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n)
  (k : Nat) (F : Fin n → Nat → Rat) (y : ObeliskV6.Cited.Comparison.PChain n) :
  ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Cited.Comparison.sigP S k (ObeliskV6.Cited.Comparison.dP mul D k y)) =
    ObeliskV6.Cited.Comparison.evalP
      (fun (g : Fin n) (j : Nat) =>
        ObeliskV6.Cited.Comparison.evalP F
          (ObeliskV6.Cited.Comparison.sigP S k (ObeliskV6.Cited.Comparison.dP mul D k [(1, g, j)])))
      y
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_sigP_dP

/--
info: def ObeliskV6.Bridges.ComparisonTheorem.psiB : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    (List (Fin n) → ObeliskV6.Cited.Comparison.PChain n) →
      ObeliskV6.Cited.Comparison.BChain n → ObeliskV6.Cited.Comparison.PChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n)
    (x : ObeliskV6.Cited.Comparison.BChain n) =>
  List.flatMap
    (fun (t : Int × Fin n × List (Fin n)) => ObeliskV6.Cited.Comparison.actP mul t.fst t.snd.fst (Ψk t.snd.snd)) x
-/
#guard_msgs in
#print ObeliskV6.Bridges.ComparisonTheorem.psiB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_psiB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_psiB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_psiB {n : Nat} (mul : Fin n → Fin n → Fin n)
  (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n) (F : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalP F (ObeliskV6.Bridges.ComparisonTheorem.psiB mul Ψk x) =
    ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (u : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalP (fun (g' : Fin n) (i : Nat) => F (mul g g') i) (Ψk u))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_psiB

/--
info: def ObeliskV6.Bridges.ComparisonTheorem.Psi : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    Fin n →
      (Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) →
        Nat → List (Fin n) → ObeliskV6.Cited.Comparison.PChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n)
    (x : Nat) (x_1 : List (Fin n)) =>
  Nat.brecOn (motive := fun (x : Nat) => List (Fin n) → ObeliskV6.Cited.Comparison.PChain n) x
    (ObeliskV6.Bridges.ComparisonTheorem.Psi._f mul e S) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ComparisonTheorem.Psi

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.Psi_index' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.Psi_index

/--
info: ObeliskV6.Bridges.ComparisonTheorem.Psi_index {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) (r : Nat → Nat)
  (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (hr0 : r 0 = 1)
  (hS : ∀ (k : Nat) (g : Fin n) (j : Nat), j < r k → ∀ (t : Int × Fin n × Nat), t ∈ S k g j → t.snd.snd < r (k + 1))
  (k : Nat) (u : List (Fin n)) (t : Int × Fin n × Nat) :
  t ∈ ObeliskV6.Bridges.ComparisonTheorem.Psi mul e S k u → t.snd.snd < r k
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.Psi_index

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_dP_psiB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_dP_psiB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_dP_psiB {n : Nat} (mul : Fin n → Fin n → Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n)
  (k : Nat) (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n) (G : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalP G
      (ObeliskV6.Cited.Comparison.dP mul D k (ObeliskV6.Bridges.ComparisonTheorem.psiB mul Ψk x)) =
    ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (u : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalP (fun (h : Fin n) (i : Nat) => G (mul g h) i)
          (ObeliskV6.Cited.Comparison.dP mul D k (Ψk u)))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_dP_psiB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalP_psiB_dB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalP_psiB_dB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalP_psiB_dB {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hr : ∀ (a : Fin n), mul a e = a)
  (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n) (G : Fin n → Nat → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalP G
      (ObeliskV6.Bridges.ComparisonTheorem.psiB mul Ψk (ObeliskV6.Cited.Comparison.dB mul x)) =
    ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (v : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalP (fun (h : Fin n) (i : Nat) => G (mul g h) i)
          (ObeliskV6.Bridges.ComparisonTheorem.psiB mul Ψk (ObeliskV6.Cited.Comparison.dB mul [(1, e, v)])))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalP_psiB_dB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.Psi_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.Psi_chain

/--
info: ObeliskV6.Bridges.ComparisonTheorem.Psi_chain {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hl : ∀ (a : Fin n), mul e a = a)
  (hr : ∀ (a : Fin n), mul a e = a) (r : Nat → Nat) (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n)
  (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (hr0 : r 0 = 1)
  (hS : ∀ (k : Nat) (g : Fin n) (j : Nat), j < r k → ∀ (t : Int × Fin n × Nat), t ∈ S k g j → t.snd.snd < r (k + 1))
  (hc0 :
    ∀ (g : Fin n),
      ObeliskV6.Cited.Comparison.EqP (ObeliskV6.Cited.Comparison.dP mul D 0 (S 0 g 0) ++ [(1, e, 0)]) [(1, g, 0)])
  (hcs :
    ∀ (k : Nat) (g : Fin n) (j : Nat),
      k < 3 →
        j < r (k + 1) →
          ObeliskV6.Cited.Comparison.EqP
            (ObeliskV6.Cited.Comparison.dP mul D (k + 1) (S (k + 1) g j) ++
              ObeliskV6.Cited.Comparison.sigP S k (ObeliskV6.Cited.Comparison.dP mul D k [(1, g, j)]))
            [(1, g, j)])
  (k : Nat) :
  k < 4 →
    ∀ (u : List (Fin n)),
      u.length = k + 1 →
        ∀ (F : Fin n → Nat → Rat),
          ObeliskV6.Cited.Comparison.evalP F
              (ObeliskV6.Cited.Comparison.dP mul D k (ObeliskV6.Bridges.ComparisonTheorem.Psi mul e S (k + 1) u)) =
            ObeliskV6.Cited.Comparison.evalP F
              (ObeliskV6.Bridges.ComparisonTheorem.psiB mul (ObeliskV6.Bridges.ComparisonTheorem.Psi mul e S k)
                (ObeliskV6.Cited.Comparison.dB mul [(1, e, u)]))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.Psi_chain

/--
info: def ObeliskV6.Bridges.ComparisonTheorem.negB : {n : Nat} →
  ObeliskV6.Cited.Comparison.BChain n → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (x : ObeliskV6.Cited.Comparison.BChain n) =>
  List.map (fun (t : Int × Fin n × List (Fin n)) => (-t.fst, t.snd)) x
-/
#guard_msgs in
#print ObeliskV6.Bridges.ComparisonTheorem.negB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_negB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_negB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_negB {n : Nat} (F : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Bridges.ComparisonTheorem.negB x) =
    -ObeliskV6.Cited.Comparison.evalB F x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_negB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_sub

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_sub {n : Nat} (F G : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB (fun (g : Fin n) (u : List (Fin n)) => F g u - G g u) x =
    ObeliskV6.Cited.Comparison.evalB F x - ObeliskV6.Cited.Comparison.evalB G x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_sub

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_add

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_add {n : Nat} (F G : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB (fun (g : Fin n) (u : List (Fin n)) => F g u + G g u) x =
    ObeliskV6.Cited.Comparison.evalB F x + ObeliskV6.Cited.Comparison.evalB G x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_add

/--
info: def ObeliskV6.Bridges.ComparisonTheorem.hB : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    (List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) →
      ObeliskV6.Cited.Comparison.BChain n → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (Hk : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n)
    (x : ObeliskV6.Cited.Comparison.BChain n) =>
  List.flatMap
    (fun (t : Int × Fin n × List (Fin n)) => ObeliskV6.Cited.Comparison.actB mul t.fst t.snd.fst (Hk t.snd.snd)) x
-/
#guard_msgs in
#print ObeliskV6.Bridges.ComparisonTheorem.hB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_hB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_hB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_hB {n : Nat} (mul : Fin n → Fin n → Fin n)
  (Hk : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) (F : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Bridges.ComparisonTheorem.hB mul Hk x) =
    ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (u : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (v : List (Fin n)) => F (mul g g') v) (Hk u))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_hB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_hB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_hB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_hB {n : Nat} (mul : Fin n → Fin n → Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c))
  (Hk : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) (F : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F
      (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Bridges.ComparisonTheorem.hB mul Hk x)) =
    ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (u : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (v : List (Fin n)) => F (mul g g') v)
          (ObeliskV6.Cited.Comparison.dB mul (Hk u)))
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_hB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_negB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_negB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_negB {n : Nat} (mul : Fin n → Fin n → Fin n)
  (F : Fin n → List (Fin n) → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Bridges.ComparisonTheorem.negB x)) =
    -ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_negB

/--
info: def ObeliskV6.Bridges.ComparisonTheorem.Zof : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    Fin n →
      (Nat → ObeliskV6.Cited.Comparison.BChain n) →
        (List (Fin n) → ObeliskV6.Cited.Comparison.PChain n) →
          (List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) → List (Fin n) → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φk : Nat → ObeliskV6.Cited.Comparison.BChain n)
    (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n) (Hp : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n)
    (u : List (Fin n)) =>
  [(1, e, u)] ++ ObeliskV6.Bridges.ComparisonTheorem.negB (ObeliskV6.Cited.Comparison.phiP mul Φk (Ψk u)) ++
    ObeliskV6.Bridges.ComparisonTheorem.negB
      (ObeliskV6.Bridges.ComparisonTheorem.hB mul Hp (ObeliskV6.Cited.Comparison.dB mul [(1, e, u)]))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ComparisonTheorem.Zof

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_Zof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_Zof

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_Zof {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (Φk : Nat → ObeliskV6.Cited.Comparison.BChain n) (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n)
  (Hp : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) (u : List (Fin n)) (F : Fin n → List (Fin n) → Rat) :
  ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Bridges.ComparisonTheorem.Zof mul e Φk Ψk Hp u) =
    F e u - ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.phiP mul Φk (Ψk u)) -
      ObeliskV6.Cited.Comparison.evalB F
        (ObeliskV6.Bridges.ComparisonTheorem.hB mul Hp (ObeliskV6.Cited.Comparison.dB mul [(1, e, u)]))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_Zof

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_Zof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_Zof

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_Zof {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (Φk : Nat → ObeliskV6.Cited.Comparison.BChain n) (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n)
  (Hp : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) (u : List (Fin n)) (F : Fin n → List (Fin n) → Rat) :
  ObeliskV6.Cited.Comparison.evalB F
      (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Bridges.ComparisonTheorem.Zof mul e Φk Ψk Hp u)) =
    ObeliskV6.Cited.Comparison.evalB F (ObeliskV6.Cited.Comparison.dB mul [(1, e, u)]) -
        ObeliskV6.Cited.Comparison.evalB F
          (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Cited.Comparison.phiP mul Φk (Ψk u))) -
      ObeliskV6.Cited.Comparison.evalB F
        (ObeliskV6.Cited.Comparison.dB mul
          (ObeliskV6.Bridges.ComparisonTheorem.hB mul Hp (ObeliskV6.Cited.Comparison.dB mul [(1, e, u)])))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_dB_Zof

/--
info: def ObeliskV6.Bridges.ComparisonTheorem.Hom : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    Fin n →
      (Nat → Nat → ObeliskV6.Cited.Comparison.BChain n) →
        (Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) →
          Nat → List (Fin n) → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain n)
    (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (x : Nat) (x_1 : List (Fin n)) =>
  Nat.brecOn (motive := fun (x : Nat) => List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) x
    (ObeliskV6.Bridges.ComparisonTheorem.Hom._f mul e Φ S) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ComparisonTheorem.Hom

/--
info: def ObeliskV6.Bridges.ComparisonTheorem.Hprev : {n : Nat} →
  (Fin n → Fin n → Fin n) →
    Fin n →
      (Nat → Nat → ObeliskV6.Cited.Comparison.BChain n) →
        (Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) →
          Nat → List (Fin n) → ObeliskV6.Cited.Comparison.BChain n :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain n)
    (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (x : Nat) =>
  match (motive := Nat → List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) x with
  | 0 => fun (x : List (Fin n)) => []
  | k.succ => ObeliskV6.Bridges.ComparisonTheorem.Hom mul e Φ S k
-/
#guard_msgs in
#print ObeliskV6.Bridges.ComparisonTheorem.Hprev

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.Hom_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.Hom_eq

/--
info: ObeliskV6.Bridges.ComparisonTheorem.Hom_eq {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain n) (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n)
  (k : Nat) (u : List (Fin n)) :
  ObeliskV6.Bridges.ComparisonTheorem.Hom mul e Φ S k u =
    ObeliskV6.Bridges.QuaternionResolution.sB e
      (ObeliskV6.Bridges.ComparisonTheorem.Zof mul e (Φ k) (ObeliskV6.Bridges.ComparisonTheorem.Psi mul e S k)
        (ObeliskV6.Bridges.ComparisonTheorem.Hprev mul e Φ S k) u)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.Hom_eq

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.mem_Zof' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.mem_Zof

/--
info: ObeliskV6.Bridges.ComparisonTheorem.mem_Zof {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (Φk : Nat → ObeliskV6.Cited.Comparison.BChain n) (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n)
  (Hp : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) (u : List (Fin n)) (t : Int × Fin n × List (Fin n))
  (h : t ∈ ObeliskV6.Bridges.ComparisonTheorem.Zof mul e Φk Ψk Hp u) :
  t.snd.snd = u ∨
    (∃ (s : Int × Fin n × Nat),
        s ∈ Ψk u ∧ ∃ (w : Int × Fin n × List (Fin n)), w ∈ Φk s.snd.snd ∧ t.snd.snd = w.snd.snd) ∨
      ∃ (v : Int × Fin n × List (Fin n)),
        v ∈ ObeliskV6.Cited.Comparison.dB mul [(1, e, u)] ∧
          ∃ (w : Int × Fin n × List (Fin n)), w ∈ Hp v.snd.snd ∧ t.snd.snd = w.snd.snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.mem_Zof

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.Zof_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.Zof_length

/--
info: ObeliskV6.Bridges.ComparisonTheorem.Zof_length {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) (r : Nat → Nat)
  (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain n)
  (hr0 : r 0 = 1)
  (hS : ∀ (k : Nat) (g : Fin n) (j : Nat), j < r k → ∀ (t : Int × Fin n × Nat), t ∈ S k g j → t.snd.snd < r (k + 1))
  (hΦlen : ∀ (k j : Nat), j < r k → ∀ (t : Int × Fin n × List (Fin n)), t ∈ Φ k j → t.snd.snd.length = k) (k : Nat)
  (Hp : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n)
  (hp : ∀ (v : List (Fin n)), v.length + 1 = k → ∀ (w : Int × Fin n × List (Fin n)), w ∈ Hp v → w.snd.snd.length = k)
  (u : List (Fin n)) (hu : u.length = k) (t : Int × Fin n × List (Fin n)) :
  t ∈ ObeliskV6.Bridges.ComparisonTheorem.Zof mul e (Φ k) (ObeliskV6.Bridges.ComparisonTheorem.Psi mul e S k) Hp u →
    t.snd.snd.length = k
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.Zof_length

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.Hom_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.Hom_length

/--
info: ObeliskV6.Bridges.ComparisonTheorem.Hom_length {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) (r : Nat → Nat)
  (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain n)
  (hr0 : r 0 = 1)
  (hS : ∀ (k : Nat) (g : Fin n) (j : Nat), j < r k → ∀ (t : Int × Fin n × Nat), t ∈ S k g j → t.snd.snd < r (k + 1))
  (hΦlen : ∀ (k j : Nat), j < r k → ∀ (t : Int × Fin n × List (Fin n)), t ∈ Φ k j → t.snd.snd.length = k) (k : Nat)
  (u : List (Fin n)) :
  u.length = k →
    ∀ (t : Int × Fin n × List (Fin n)),
      t ∈ ObeliskV6.Bridges.ComparisonTheorem.Hom mul e Φ S k u → t.snd.snd.length = k + 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.Hom_length

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.lin_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.lin_single

/--
info: ObeliskV6.Bridges.ComparisonTheorem.lin_single {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hr : ∀ (a : Fin n), mul a e = a) (G : Fin n → List (Fin n) → Rat) (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (v : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (w : List (Fin n)) => G (mul g g') w) [(1, e, v)])
      x =
    ObeliskV6.Cited.Comparison.evalB G x
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.lin_single

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.lin_phipsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.lin_phipsi

/--
info: ObeliskV6.Bridges.ComparisonTheorem.lin_phipsi {n : Nat} (mul : Fin n → Fin n → Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (Φk : Nat → ObeliskV6.Cited.Comparison.BChain n)
  (Ψk : List (Fin n) → ObeliskV6.Cited.Comparison.PChain n) (G : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (v : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (w : List (Fin n)) => G (mul g g') w)
          (ObeliskV6.Cited.Comparison.phiP mul Φk (Ψk v)))
      x =
    ObeliskV6.Cited.Comparison.evalB G
      (ObeliskV6.Cited.Comparison.phiP mul Φk (ObeliskV6.Bridges.ComparisonTheorem.psiB mul Ψk x))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.lin_phipsi

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.lin_hdB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.lin_hdB

/--
info: ObeliskV6.Bridges.ComparisonTheorem.lin_hdB {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hr : ∀ (a : Fin n), mul a e = a)
  (Hp : List (Fin n) → ObeliskV6.Cited.Comparison.BChain n) (G : Fin n → List (Fin n) → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain n) :
  ObeliskV6.Cited.Comparison.evalB
      (fun (g : Fin n) (v : List (Fin n)) =>
        ObeliskV6.Cited.Comparison.evalB (fun (g' : Fin n) (w : List (Fin n)) => G (mul g g') w)
          (ObeliskV6.Bridges.ComparisonTheorem.hB mul Hp (ObeliskV6.Cited.Comparison.dB mul [(1, e, v)])))
      x =
    ObeliskV6.Cited.Comparison.evalB G
      (ObeliskV6.Bridges.ComparisonTheorem.hB mul Hp (ObeliskV6.Cited.Comparison.dB mul x))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.lin_hdB

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.evalB_atEmpty_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.evalB_atEmpty_zero

/--
info: ObeliskV6.Bridges.ComparisonTheorem.evalB_atEmpty_zero {n : Nat} (c : Rat) (z : ObeliskV6.Cited.Comparison.BChain n)
  (h : ∀ (t : Int × Fin n × List (Fin n)), t ∈ z → t.snd.snd ≠ []) :
  ObeliskV6.Cited.Comparison.evalB
      (fun (x : Fin n) (u : List (Fin n)) => ObeliskV6.Bridges.QuaternionResolution.atEmpty c u) z =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.evalB_atEmpty_zero

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.dB_phiP_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.dB_phiP_chain

/--
info: ObeliskV6.Bridges.ComparisonTheorem.dB_phiP_chain {n : Nat} (mul : Fin n → Fin n → Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (r : Nat → Nat)
  (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n) (Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain n)
  (hΦ :
    ∀ (k j : Nat),
      k < 4 →
        j < r (k + 1) →
          ObeliskV6.Cited.Comparison.EqB (ObeliskV6.Cited.Comparison.dB mul (Φ (k + 1) j))
            (ObeliskV6.Cited.Comparison.phiP mul (Φ k) (D k j)))
  (k : Nat) (hk : k < 4) (y : ObeliskV6.Cited.Comparison.PChain n)
  (hy : ∀ (t : Int × Fin n × Nat), t ∈ y → t.snd.snd < r (k + 1)) (G : Fin n → List (Fin n) → Rat) :
  ObeliskV6.Cited.Comparison.evalB G
      (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Cited.Comparison.phiP mul (Φ (k + 1)) y)) =
    ObeliskV6.Cited.Comparison.evalB G
      (ObeliskV6.Cited.Comparison.phiP mul (Φ k) (ObeliskV6.Cited.Comparison.dP mul D k y))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.dB_phiP_chain

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.Hom_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.Hom_chain

/--
info: ObeliskV6.Bridges.ComparisonTheorem.Hom_chain {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)) (hl : ∀ (a : Fin n), mul e a = a)
  (hr : ∀ (a : Fin n), mul a e = a) (r : Nat → Nat) (D : Nat → Nat → ObeliskV6.Cited.Comparison.PChain n)
  (S : Nat → Fin n → Nat → ObeliskV6.Cited.Comparison.PChain n) (Φ : Nat → Nat → ObeliskV6.Cited.Comparison.BChain n)
  (hr0 : r 0 = 1)
  (hS : ∀ (k : Nat) (g : Fin n) (j : Nat), j < r k → ∀ (t : Int × Fin n × Nat), t ∈ S k g j → t.snd.snd < r (k + 1))
  (hc0 :
    ∀ (g : Fin n),
      ObeliskV6.Cited.Comparison.EqP (ObeliskV6.Cited.Comparison.dP mul D 0 (S 0 g 0) ++ [(1, e, 0)]) [(1, g, 0)])
  (hcs :
    ∀ (k : Nat) (g : Fin n) (j : Nat),
      k < 3 →
        j < r (k + 1) →
          ObeliskV6.Cited.Comparison.EqP
            (ObeliskV6.Cited.Comparison.dP mul D (k + 1) (S (k + 1) g j) ++
              ObeliskV6.Cited.Comparison.sigP S k (ObeliskV6.Cited.Comparison.dP mul D k [(1, g, j)]))
            [(1, g, j)])
  (hΦ0 : ObeliskV6.Cited.Comparison.EqB (Φ 0 0) [(1, e, [])])
  (hΦlen : ∀ (k j : Nat), j < r k → ∀ (t : Int × Fin n × List (Fin n)), t ∈ Φ k j → t.snd.snd.length = k)
  (hΦ :
    ∀ (k j : Nat),
      k < 4 →
        j < r (k + 1) →
          ObeliskV6.Cited.Comparison.EqB (ObeliskV6.Cited.Comparison.dB mul (Φ (k + 1) j))
            (ObeliskV6.Cited.Comparison.phiP mul (Φ k) (D k j)))
  (k : Nat) :
  k ≤ 4 →
    ∀ (u : List (Fin n)),
      u.length = k →
        ∀ (F : Fin n → List (Fin n) → Rat),
          ObeliskV6.Cited.Comparison.evalB F
              (ObeliskV6.Cited.Comparison.dB mul (ObeliskV6.Bridges.ComparisonTheorem.Hom mul e Φ S k u)) =
            ObeliskV6.Cited.Comparison.evalB F
              (ObeliskV6.Bridges.ComparisonTheorem.Zof mul e (Φ k) (ObeliskV6.Bridges.ComparisonTheorem.Psi mul e S k)
                (ObeliskV6.Bridges.ComparisonTheorem.Hprev mul e Φ S k) u)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.Hom_chain

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.comparisonH4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.comparisonH4

/--
info: ObeliskV6.Bridges.ComparisonTheorem.comparisonH4 {n : Nat} (mul : Fin n → Fin n → Fin n) (e : Fin n) :
  ObeliskV6.Cited.Comparison.ComparisonH4 mul e
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.comparisonH4

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.spanned_by_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.spanned_by_three

/--
info: ObeliskV6.Bridges.ComparisonTheorem.spanned_by_three :
  ObeliskV6.Cited.PointedMorita.SpannedBy3 ObeliskV6.Bridges.QuaternionFourClass.gmul
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.xa3)
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.ya3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ComparisonTheorem.spanned_by_three

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.only_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.only_blind

/--
info: ObeliskV6.Bridges.ComparisonTheorem.only_blind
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
#check ObeliskV6.Bridges.ComparisonTheorem.only_blind

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.forced_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.forced_twist

/--
info: ObeliskV6.Bridges.ComparisonTheorem.forced_twist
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
#check ObeliskV6.Bridges.ComparisonTheorem.forced_twist

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.forced_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.forced_zero

/--
info: ObeliskV6.Bridges.ComparisonTheorem.forced_zero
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
#check ObeliskV6.Bridges.ComparisonTheorem.forced_zero

/--
info: 'ObeliskV6.Bridges.ComparisonTheorem.boundary_two_category' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ComparisonTheorem.boundary_two_category

/--
info: ObeliskV6.Bridges.ComparisonTheorem.boundary_two_category (isZero : List (Nat × Nat × Nat × Nat) → Prop) (hasQ8 : Prop)
  (hF : ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols isZero)
  (hW : ObeliskV6.Cited.QuaternionEmbedding.WittQ8 isZero hasQ8)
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
#check ObeliskV6.Bridges.ComparisonTheorem.boundary_two_category
