import ObeliskV6.Bridges.SwapTwist

/-! # Guard entries for `ObeliskV6.Bridges.SwapTwist`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SwapTwist — `core/ObeliskV6/Bridges/SwapTwist.lean` -/

/--
info: def ObeliskV6.Bridges.SwapTwist.psi : ObeliskV6.Bridges.SwapExtension.Gt →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (u v w : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.OmegaExtension.eta ⟨(↑u : Nat) % 8, ⋯⟩ ⟨(↑v : Nat) % 8, ⋯⟩ * ObeliskV6.Bridges.OmegaExtension.ta w
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.psi

/--
info: def ObeliskV6.Bridges.SwapTwist.Om : Nat →
  ObeliskV6.Bridges.SwapExtension.Gt →
    ObeliskV6.Bridges.SwapExtension.Gt →
      ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (k : Nat) (u v w z : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.OmegaExtension.Omega u v w z +
    k * ((↑u : Nat) / 16) * ObeliskV6.Bridges.OmegaExtension.ta v * ObeliskV6.Bridges.OmegaExtension.ta w *
      ObeliskV6.Bridges.OmegaExtension.ta z
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.Om

/--
info: def ObeliskV6.Bridges.SwapTwist.cand : Nat →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (k : Nat) (a b c : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.SwapTwist.Om k ObeliskV6.Bridges.SwapExtension.s a b c +
            ObeliskV6.Bridges.SwapTwist.Om k a ObeliskV6.Bridges.SwapExtension.s b c +
          ObeliskV6.Bridges.SwapTwist.Om k a b ObeliskV6.Bridges.SwapExtension.s c +
        ObeliskV6.Bridges.SwapTwist.Om k a b c ObeliskV6.Bridges.SwapExtension.s +
      ObeliskV6.Bridges.SwapTwist.psi a b c +
    ObeliskV6.Bridges.SwapTwist.psi
      (ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapExtension.tmul ObeliskV6.Bridges.SwapExtension.s a)
        ObeliskV6.Bridges.SwapExtension.s)
      (ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapExtension.tmul ObeliskV6.Bridges.SwapExtension.s b)
        ObeliskV6.Bridges.SwapExtension.s)
      (ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapExtension.tmul ObeliskV6.Bridges.SwapExtension.s c)
        ObeliskV6.Bridges.SwapExtension.s)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.cand

/--
info: @[reducible] def ObeliskV6.Bridges.SwapTwist.NG : Type :=
Fin 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.NG

/--
info: def ObeliskV6.Bridges.SwapTwist.nmul : ObeliskV6.Bridges.SwapTwist.NG →
  ObeliskV6.Bridges.SwapTwist.NG → ObeliskV6.Bridges.SwapTwist.NG :=
fun (a b : ObeliskV6.Bridges.SwapTwist.NG) => ⟨((↑a : Nat) ^^^ (↑b : Nat)) % 4, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.nmul

/--
info: def ObeliskV6.Bridges.SwapTwist.ιt : ObeliskV6.Bridges.SwapTwist.NG → ObeliskV6.Bridges.SwapExtension.Gt :=
fun (a : ObeliskV6.Bridges.SwapTwist.NG) => ⟨[0, 4, 8, 12].getD (↑a : Nat) 0 % 32, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.ιt

/--
info: 'ObeliskV6.Bridges.SwapTwist.ιt_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.ιt_hom

/--
info: ObeliskV6.Bridges.SwapTwist.ιt_hom :
  (∀ (a b : ObeliskV6.Bridges.SwapTwist.NG),
      ObeliskV6.Bridges.SwapTwist.ιt (ObeliskV6.Bridges.SwapTwist.nmul a b) =
        ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapTwist.ιt a) (ObeliskV6.Bridges.SwapTwist.ιt b)) ∧
    ∀ (a : ObeliskV6.Bridges.SwapTwist.NG),
      ObeliskV6.Bridges.SwapExtension.tmul ObeliskV6.Bridges.SwapExtension.s (ObeliskV6.Bridges.SwapTwist.ιt a) =
        ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapTwist.ιt a) ObeliskV6.Bridges.SwapExtension.s
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.ιt_hom

/--
info: def ObeliskV6.Bridges.SwapTwist.xi : Nat →
  ObeliskV6.Bridges.SwapTwist.NG → ObeliskV6.Bridges.SwapTwist.NG → ObeliskV6.Bridges.SwapTwist.NG → Nat :=
fun (k : Nat) (a b c : ObeliskV6.Bridges.SwapTwist.NG) =>
  ObeliskV6.Bridges.SwapTwist.cand k (ObeliskV6.Bridges.SwapTwist.ιt a) (ObeliskV6.Bridges.SwapTwist.ιt b)
      (ObeliskV6.Bridges.SwapTwist.ιt c) %
    2
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.xi

/--
info: 'ObeliskV6.Bridges.SwapTwist.xi_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.xi_cocycle

/--
info: ObeliskV6.Bridges.SwapTwist.xi_cocycle (k : Fin 2) (a b c d : ObeliskV6.Bridges.SwapTwist.NG) :
  (ObeliskV6.Bridges.SwapTwist.xi (↑k : Nat) b c d +
              ObeliskV6.Bridges.SwapTwist.xi (↑k : Nat) (ObeliskV6.Bridges.SwapTwist.nmul a b) c d +
            ObeliskV6.Bridges.SwapTwist.xi (↑k : Nat) a (ObeliskV6.Bridges.SwapTwist.nmul b c) d +
          ObeliskV6.Bridges.SwapTwist.xi (↑k : Nat) a b (ObeliskV6.Bridges.SwapTwist.nmul c d) +
        ObeliskV6.Bridges.SwapTwist.xi (↑k : Nat) a b c) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.xi_cocycle

/--
info: def ObeliskV6.Bridges.SwapTwist.one4 : ObeliskV6.Bridges.SwapTwist.NG → Int :=
fun (x : ObeliskV6.Bridges.SwapTwist.NG) => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.one4

/--
info: def ObeliskV6.Bridges.SwapTwist.cycN : List
  (Int × ObeliskV6.Bridges.SwapTwist.NG × ObeliskV6.Bridges.SwapTwist.NG × ObeliskV6.Bridges.SwapTwist.NG) :=
[(1, 0, 0, 3), (1, 1, 2, 0), (1, 2, 0, 0), (1, 3, 3, 3)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.cycN

/--
info: 'ObeliskV6.Bridges.SwapTwist.cycN_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.cycN_closed

/--
info: ObeliskV6.Bridges.SwapTwist.cycN_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.SwapTwist.nmul ObeliskV6.Bridges.SwapTwist.one4
        ObeliskV6.Bridges.SwapTwist.cycN).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.SwapTwist.nmul ObeliskV6.Bridges.SwapTwist.one4
          ObeliskV6.Bridges.SwapTwist.cycN) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.SwapTwist.nmul ObeliskV6.Bridges.SwapTwist.one4
            ObeliskV6.Bridges.SwapTwist.cycN)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.cycN_closed

/--
info: 'ObeliskV6.Bridges.SwapTwist.cycN_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.cycN_pairing

/--
info: ObeliskV6.Bridges.SwapTwist.cycN_pairing :
  ObeliskV6.Bridges.QuaternionClass.pair3 (ObeliskV6.Bridges.QuaternionClass.half (ObeliskV6.Bridges.SwapTwist.xi 0))
      ObeliskV6.Bridges.SwapTwist.cycN =
    1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.cycN_pairing

/--
info: 'ObeliskV6.Bridges.SwapTwist.half_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.half_ne

/--
info: ObeliskV6.Bridges.SwapTwist.half_ne (M : Int) : 1 / 2 ≠ (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.half_ne

/--
info: 'ObeliskV6.Bridges.SwapTwist.xi_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.xi_nonzero

/--
info: ObeliskV6.Bridges.SwapTwist.xi_nonzero :
  ¬∃ (η : ObeliskV6.Bridges.SwapTwist.NG → ObeliskV6.Bridges.SwapTwist.NG → Rat),
      ∀ (a b c : ObeliskV6.Bridges.SwapTwist.NG),
        ∃ (m : Int),
          ObeliskV6.Bridges.QuaternionClass.half (ObeliskV6.Bridges.SwapTwist.xi 0) a b c -
              ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.SwapTwist.nmul ObeliskV6.Bridges.SwapTwist.one4 η a
                b c =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.xi_nonzero

/--
info: def ObeliskV6.Bridges.SwapTwist.sub2 : ObeliskV6.Bridges.SwapTwist.NG → ObeliskV6.Bridges.SwapTwist.NG → Bool :=
fun (e a : ObeliskV6.Bridges.SwapTwist.NG) => decide (a = 0) || decide (a = e)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.sub2

/--
info: 'ObeliskV6.Bridges.SwapTwist.xi_vanishes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.xi_vanishes

/--
info: ObeliskV6.Bridges.SwapTwist.xi_vanishes (a b c : ObeliskV6.Bridges.SwapTwist.NG) :
  (ObeliskV6.Bridges.SwapTwist.sub2 1 a && ObeliskV6.Bridges.SwapTwist.sub2 1 b &&
          ObeliskV6.Bridges.SwapTwist.sub2 1 c) =
        true ∨
      (ObeliskV6.Bridges.SwapTwist.sub2 2 a && ObeliskV6.Bridges.SwapTwist.sub2 2 b &&
          ObeliskV6.Bridges.SwapTwist.sub2 2 c) =
        true →
    ObeliskV6.Bridges.SwapTwist.xi 0 a b c = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.xi_vanishes

/--
info: def ObeliskV6.Bridges.SwapTwist.ιL : ObeliskV6.Bridges.SwapTwist.NG → Fin 2 → ObeliskV6.Bridges.SwapTwist.NG :=
fun (e : ObeliskV6.Bridges.SwapTwist.NG) (b : Fin 2) => if (↑b : Nat) = 0 then 0 else e
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.ιL

/--
info: def ObeliskV6.Bridges.SwapTwist.mul2 : Fin 2 → Fin 2 → Fin 2 :=
fun (a b : Fin 2) => ⟨((↑a : Nat) + (↑b : Nat)) % 2, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.mul2

/--
info: def ObeliskV6.Bridges.SwapTwist.one2 : Fin 2 → Int :=
fun (x : Fin 2) => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.one2

/--
info: def ObeliskV6.Bridges.SwapTwist.cyc2 : List (Int × Fin 2 × Fin 2 × Fin 2) :=
[(1, 0, 0, 1), (1, 1, 0, 0), (1, 1, 1, 1)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapTwist.cyc2

/--
info: 'ObeliskV6.Bridges.SwapTwist.cyc2_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.cyc2_closed

/--
info: ObeliskV6.Bridges.SwapTwist.cyc2_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.SwapTwist.mul2 ObeliskV6.Bridges.SwapTwist.one2
        ObeliskV6.Bridges.SwapTwist.cyc2).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.SwapTwist.mul2 ObeliskV6.Bridges.SwapTwist.one2
          ObeliskV6.Bridges.SwapTwist.cyc2) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.SwapTwist.mul2 ObeliskV6.Bridges.SwapTwist.one2
            ObeliskV6.Bridges.SwapTwist.cyc2)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.cyc2_closed

/--
info: 'ObeliskV6.Bridges.SwapTwist.cyc2_pairing_mn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.cyc2_pairing_mn

/--
info: ObeliskV6.Bridges.SwapTwist.cyc2_pairing_mn :
  ObeliskV6.Bridges.QuaternionClass.pair3
      (ObeliskV6.Bridges.QuaternionClass.half fun (a b c : Fin 2) =>
        ObeliskV6.Bridges.SwapTwist.xi 0 (ObeliskV6.Bridges.SwapTwist.ιL 3 a) (ObeliskV6.Bridges.SwapTwist.ιL 3 b)
          (ObeliskV6.Bridges.SwapTwist.ιL 3 c))
      ObeliskV6.Bridges.SwapTwist.cyc2 =
    1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.cyc2_pairing_mn

/--
info: 'ObeliskV6.Bridges.SwapTwist.xi_nonzero_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.xi_nonzero_on

/--
info: ObeliskV6.Bridges.SwapTwist.xi_nonzero_on :
  ¬∃ (η : Fin 2 → Fin 2 → Rat),
      ∀ (a b c : Fin 2),
        ∃ (m : Int),
          ObeliskV6.Bridges.QuaternionClass.half
                (fun (a b c : Fin 2) =>
                  ObeliskV6.Bridges.SwapTwist.xi 0 (ObeliskV6.Bridges.SwapTwist.ιL 3 a)
                    (ObeliskV6.Bridges.SwapTwist.ιL 3 b) (ObeliskV6.Bridges.SwapTwist.ιL 3 c))
                a b c -
              ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.SwapTwist.mul2 ObeliskV6.Bridges.SwapTwist.one2 η a
                b c =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.xi_nonzero_on

/--
info: 'ObeliskV6.Bridges.SwapTwist.ιL_hom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.ιL_hom

/--
info: ObeliskV6.Bridges.SwapTwist.ιL_hom (e : ObeliskV6.Bridges.SwapTwist.NG) (he : e ≠ 0) (a b : Fin 2) :
  ObeliskV6.Bridges.SwapTwist.ιL e (ObeliskV6.Bridges.SwapTwist.mul2 a b) =
    ObeliskV6.Bridges.SwapTwist.nmul (ObeliskV6.Bridges.SwapTwist.ιL e a) (ObeliskV6.Bridges.SwapTwist.ιL e b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.ιL_hom

/--
info: 'ObeliskV6.Bridges.SwapTwist.restrict_triv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.restrict_triv

/--
info: ObeliskV6.Bridges.SwapTwist.restrict_triv (e : ObeliskV6.Bridges.SwapTwist.NG) (he : e ≠ 0) (k : Nat)
  (h :
    ObeliskV6.Cited.DijkgraafWitten.TrivialOn ObeliskV6.Bridges.SwapTwist.nmul
      (fun (a b c : Fin 4) => (↑(ObeliskV6.Bridges.SwapTwist.xi k a b c) : Rat) / 2)
      (ObeliskV6.Bridges.SwapTwist.sub2 e)) :
  ∃ (η : Fin 2 → Fin 2 → Rat),
    ∀ (a b c : Fin 2),
      ∃ (m : Int),
        ObeliskV6.Bridges.QuaternionClass.half
              (fun (a b c : Fin 2) =>
                ObeliskV6.Bridges.SwapTwist.xi k (ObeliskV6.Bridges.SwapTwist.ιL e a)
                  (ObeliskV6.Bridges.SwapTwist.ιL e b) (ObeliskV6.Bridges.SwapTwist.ιL e c))
              a b c -
            ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.SwapTwist.mul2 ObeliskV6.Bridges.SwapTwist.one2 η a b
              c =
          (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.restrict_triv

/--
info: 'ObeliskV6.Bridges.SwapTwist.odd_sector_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.odd_sector_three

/--
info: ObeliskV6.Bridges.SwapTwist.odd_sector_three (hasModule : (ObeliskV6.Bridges.SwapTwist.NG → Bool) → Prop)
  (hO :
    ObeliskV6.Cited.DijkgraafWitten.ModuleCategories ⋯ ObeliskV6.Bridges.SwapTwist.nmul
      (fun (a b c : Fin 4) => (↑(ObeliskV6.Bridges.SwapTwist.xi 0 a b c) : Rat) / 2) hasModule)
  (hsub :
    ∀ (e : ObeliskV6.Bridges.SwapTwist.NG),
      ObeliskV6.Cited.DijkgraafWitten.IsSubgroup ⋯ ObeliskV6.Bridges.SwapTwist.nmul
        (ObeliskV6.Bridges.SwapTwist.sub2 e)) :
  hasModule (ObeliskV6.Bridges.SwapTwist.sub2 0) ∧
    hasModule (ObeliskV6.Bridges.SwapTwist.sub2 1) ∧
      hasModule (ObeliskV6.Bridges.SwapTwist.sub2 2) ∧ ¬hasModule (ObeliskV6.Bridges.SwapTwist.sub2 3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.odd_sector_three

/--
info: 'ObeliskV6.Bridges.SwapTwist.cyc2_pairing_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.cyc2_pairing_n

/--
info: ObeliskV6.Bridges.SwapTwist.cyc2_pairing_n :
  ObeliskV6.Bridges.QuaternionClass.pair3
      (ObeliskV6.Bridges.QuaternionClass.half fun (a b c : Fin 2) =>
        ObeliskV6.Bridges.SwapTwist.xi 1 (ObeliskV6.Bridges.SwapTwist.ιL 2 a) (ObeliskV6.Bridges.SwapTwist.ιL 2 b)
          (ObeliskV6.Bridges.SwapTwist.ιL 2 c))
      ObeliskV6.Bridges.SwapTwist.cyc2 =
    1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.cyc2_pairing_n

/--
info: 'ObeliskV6.Bridges.SwapTwist.other_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapTwist.other_extension

/--
info: ObeliskV6.Bridges.SwapTwist.other_extension :
  (∀ (a b c : ObeliskV6.Bridges.SwapTwist.NG),
      (ObeliskV6.Bridges.SwapTwist.sub2 1 a && ObeliskV6.Bridges.SwapTwist.sub2 1 b &&
              ObeliskV6.Bridges.SwapTwist.sub2 1 c) =
            true ∨
          (ObeliskV6.Bridges.SwapTwist.sub2 3 a && ObeliskV6.Bridges.SwapTwist.sub2 3 b &&
              ObeliskV6.Bridges.SwapTwist.sub2 3 c) =
            true →
        ObeliskV6.Bridges.SwapTwist.xi 1 a b c = 0) ∧
    ¬∃ (η : Fin 2 → Fin 2 → Rat),
        ∀ (a b c : Fin 2),
          ∃ (m : Int),
            ObeliskV6.Bridges.QuaternionClass.half
                  (fun (a b c : Fin 2) =>
                    ObeliskV6.Bridges.SwapTwist.xi 1 (ObeliskV6.Bridges.SwapTwist.ιL 2 a)
                      (ObeliskV6.Bridges.SwapTwist.ιL 2 b) (ObeliskV6.Bridges.SwapTwist.ιL 2 c))
                  a b c -
                ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.SwapTwist.mul2 ObeliskV6.Bridges.SwapTwist.one2 η
                  a b c =
              (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapTwist.other_extension
