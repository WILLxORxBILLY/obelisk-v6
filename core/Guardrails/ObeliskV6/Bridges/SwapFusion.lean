import ObeliskV6.Bridges.SwapFusion

/-! # Guard entries for `ObeliskV6.Bridges.SwapFusion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SwapFusion — `core/ObeliskV6/Bridges/SwapFusion.lean` -/

/--
info: def ObeliskV6.Bridges.SwapFusion.evens : List ObeliskV6.Bridges.SwapExtension.Gt :=
List.filter (fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => decide ((↑u : Nat) < 16)) (List.finRange 32)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapFusion.evens

/--
info: def ObeliskV6.Bridges.SwapFusion.coset : ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => if ObeliskV6.Bridges.SwapExtension.inH u = true then 0 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapFusion.coset

/--
info: 'ObeliskV6.Bridges.SwapFusion.even_cosets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapFusion.even_cosets

/--
info: ObeliskV6.Bridges.SwapFusion.even_cosets :
  (List.filter (fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => ObeliskV6.Bridges.SwapFusion.coset u == 0)
          ObeliskV6.Bridges.SwapFusion.evens).length =
      8 ∧
    (List.filter (fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => ObeliskV6.Bridges.SwapFusion.coset u == 1)
            ObeliskV6.Bridges.SwapFusion.evens).length =
        8 ∧
      ∀ (u : ObeliskV6.Bridges.SwapExtension.Gt),
        u ∈ ObeliskV6.Bridges.SwapFusion.evens →
          ∀ (v : ObeliskV6.Bridges.SwapExtension.Gt),
            v ∈ ObeliskV6.Bridges.SwapFusion.evens →
              ObeliskV6.Bridges.SwapFusion.coset (ObeliskV6.Bridges.SwapExtension.tmul u v) =
                (ObeliskV6.Bridges.SwapFusion.coset u + ObeliskV6.Bridges.SwapFusion.coset v) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapFusion.even_cosets

/--
info: 'ObeliskV6.Bridges.SwapFusion.odd_odd_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapFusion.odd_odd_even

/--
info: ObeliskV6.Bridges.SwapFusion.odd_odd_even (c : Fin 2) :
  ∃ (u : ObeliskV6.Bridges.SwapExtension.Gt),
    u ∈ ObeliskV6.Bridges.SwapExtension.odds ∧
      ∃ (v : ObeliskV6.Bridges.SwapExtension.Gt),
        v ∈ ObeliskV6.Bridges.SwapExtension.odds ∧
          (↑(ObeliskV6.Bridges.SwapExtension.tmul u v) : Nat) < 16 ∧
            ObeliskV6.Bridges.SwapFusion.coset (ObeliskV6.Bridges.SwapExtension.tmul u v) = (↑c : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapFusion.odd_odd_even

/--
info: 'ObeliskV6.Bridges.SwapFusion.support_is_conj' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapFusion.support_is_conj

/--
info: ObeliskV6.Bridges.SwapFusion.support_is_conj :
  (List.map ObeliskV6.Bridges.SwapFusion.coset
        (List.map (ObeliskV6.Bridges.SwapExtension.tconj ObeliskV6.Bridges.SwapExtension.s)
          ObeliskV6.Bridges.SwapExtension.Hl)).eraseDups =
    [0, 1]
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapFusion.support_is_conj

/--
info: 'ObeliskV6.Bridges.SwapFusion.support_to_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapFusion.support_to_mirror

/--
info: ObeliskV6.Bridges.SwapFusion.support_to_mirror (u : ObeliskV6.Bridges.SwapExtension.Gt) :
  u ∈ ObeliskV6.Bridges.SwapFusion.evens →
    (ObeliskV6.Bridges.SwapFusion.coset u = 0 ↔
        ObeliskV6.Bridges.MirrorTwoCategory.Hset.contains (ObeliskV6.Bridges.SwapExtension.toD u) = true) ∧
      (ObeliskV6.Bridges.SwapFusion.coset u = 1 ↔
        ObeliskV6.Bridges.MirrorTwoCategory.Hset.contains
            (ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.iota (false, true))
              (ObeliskV6.Bridges.SwapExtension.toD u)) =
          true)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapFusion.support_to_mirror

/--
info: @[reducible] def ObeliskV6.Bridges.SwapFusion.NG : Type :=
Fin 4
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapFusion.NG

/--
info: def ObeliskV6.Bridges.SwapFusion.nmul : ObeliskV6.Bridges.SwapFusion.NG →
  ObeliskV6.Bridges.SwapFusion.NG → ObeliskV6.Bridges.SwapFusion.NG :=
fun (a b : ObeliskV6.Bridges.SwapFusion.NG) => ⟨((↑a : Nat) ^^^ (↑b : Nat)) % 4, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapFusion.nmul

/--
info: def ObeliskV6.Bridges.SwapFusion.ιN : ObeliskV6.Bridges.SwapFusion.NG → ObeliskV6.Bridges.QuaternionFourClass.G :=
fun (a : ObeliskV6.Bridges.SwapFusion.NG) => ⟨[0, 4, 8, 12].getD (↑a : Nat) 0 % 16, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapFusion.ιN

/--
info: 'ObeliskV6.Bridges.SwapFusion.ιN_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapFusion.ιN_hom

/--
info: ObeliskV6.Bridges.SwapFusion.ιN_hom :
  (∀ (a b : ObeliskV6.Bridges.SwapFusion.NG),
      ObeliskV6.Bridges.SwapFusion.ιN (ObeliskV6.Bridges.SwapFusion.nmul a b) =
        ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.SwapFusion.ιN a)
          (ObeliskV6.Bridges.SwapFusion.ιN b)) ∧
    ∀ (g : ObeliskV6.Bridges.QuaternionFourClass.G),
      (decide ((↑g : Nat) % 8 = 0) || decide ((↑g : Nat) % 8 = 4)) = true →
        ∃ (a : ObeliskV6.Bridges.SwapFusion.NG), ObeliskV6.Bridges.SwapFusion.ιN a = g
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapFusion.ιN_hom

/--
info: def ObeliskV6.Bridges.SwapFusion.memN : Fin 16 → ObeliskV6.Bridges.SwapFusion.NG → Bool :=
fun (m : Fin 16) (a : ObeliskV6.Bridges.SwapFusion.NG) => (↑m : Nat).testBit (↑a : Nat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapFusion.memN

/--
info: def ObeliskV6.Bridges.SwapFusion.subN : Fin 16 → Bool :=
fun (m : Fin 16) =>
  ObeliskV6.Bridges.SwapFusion.memN m 0 &&
    (List.finRange 4).all fun (a : Fin 4) =>
      (List.finRange 4).all fun (b : Fin 4) =>
        !(ObeliskV6.Bridges.SwapFusion.memN m a && ObeliskV6.Bridges.SwapFusion.memN m b) ||
          ObeliskV6.Bridges.SwapFusion.memN m (ObeliskV6.Bridges.SwapFusion.nmul a b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapFusion.subN

/--
info: 'ObeliskV6.Bridges.SwapFusion.N_subgroups' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapFusion.N_subgroups

/--
info: ObeliskV6.Bridges.SwapFusion.N_subgroups : (List.filter ObeliskV6.Bridges.SwapFusion.subN (List.finRange 16)).length = 5
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapFusion.N_subgroups

/--
info: 'ObeliskV6.Bridges.SwapFusion.odd_sector_simples' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapFusion.odd_sector_simples

/--
info: ObeliskV6.Bridges.SwapFusion.odd_sector_simples (hasModule : (ObeliskV6.Bridges.SwapFusion.NG → Bool) → Prop)
  (hO :
    ObeliskV6.Cited.DijkgraafWitten.ModuleCategories ⋯ ObeliskV6.Bridges.SwapFusion.nmul (fun (x x_1 x_2 : Fin 4) => 0)
      hasModule)
  (m : Fin 16) :
  ObeliskV6.Cited.DijkgraafWitten.IsSubgroup ⋯ ObeliskV6.Bridges.SwapFusion.nmul (ObeliskV6.Bridges.SwapFusion.memN m) →
    hasModule (ObeliskV6.Bridges.SwapFusion.memN m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapFusion.odd_sector_simples
