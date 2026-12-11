import ObeliskV6.Bridges.SwapExtension

/-! # Guard entries for `ObeliskV6.Bridges.SwapExtension`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SwapExtension — `core/ObeliskV6/Bridges/SwapExtension.lean` -/

/--
info: def ObeliskV6.Bridges.SwapExtension.m1 : ObeliskV6.Bridges.QuaternionFourClass.G :=
4
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.m1

/--
info: 'ObeliskV6.Bridges.SwapExtension.squares' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.squares

/--
info: ObeliskV6.Bridges.SwapExtension.squares (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.gmul g g = 0 ∨
    ObeliskV6.Bridges.QuaternionFourClass.gmul g g = ObeliskV6.Bridges.SwapExtension.m1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.squares

/--
info: def ObeliskV6.Bridges.SwapExtension.IsSub : (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) → Prop :=
fun (H : ObeliskV6.Bridges.QuaternionFourClass.G → Bool) =>
  H 0 = true ∧
    ∀ (a b : ObeliskV6.Bridges.QuaternionFourClass.G),
      H a = true → H b = true → H (ObeliskV6.Bridges.QuaternionFourClass.gmul a b) = true
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.IsSub

/--
info: def ObeliskV6.Bridges.SwapExtension.count : (ObeliskV6.Bridges.QuaternionFourClass.G → Bool) → Nat :=
fun (H : ObeliskV6.Bridges.QuaternionFourClass.G → Bool) =>
  List.countP (fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) => H g) (List.finRange 16)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.count

/--
info: 'ObeliskV6.Bridges.SwapExtension.count_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.count_le

/--
info: ObeliskV6.Bridges.SwapExtension.count_le (H K : ObeliskV6.Bridges.QuaternionFourClass.G → Bool)
  (h : ∀ (g : ObeliskV6.Bridges.QuaternionFourClass.G), H g = true → K g = true) :
  ObeliskV6.Bridges.SwapExtension.count H ≤ ObeliskV6.Bridges.SwapExtension.count K
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.count_le

/--
info: def ObeliskV6.Bridges.SwapExtension.K3 : ObeliskV6.Bridges.QuaternionFourClass.G → Bool :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  decide ((↑g : Nat) = 0) || decide ((↑g : Nat) = 8) || decide ((↑g : Nat) = 12)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.K3

/--
info: 'ObeliskV6.Bridges.SwapExtension.K3_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.K3_count

/--
info: ObeliskV6.Bridges.SwapExtension.K3_count : ObeliskV6.Bridges.SwapExtension.count ObeliskV6.Bridges.SwapExtension.K3 = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.K3_count

/--
info: 'ObeliskV6.Bridges.SwapExtension.sq_one_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.sq_one_iff

/--
info: ObeliskV6.Bridges.SwapExtension.sq_one_iff (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.gmul g g = 0 →
    g ≠ ObeliskV6.Bridges.SwapExtension.m1 → ObeliskV6.Bridges.SwapExtension.K3 g = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.sq_one_iff

/--
info: 'ObeliskV6.Bridges.SwapExtension.order4_contains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.order4_contains

/--
info: ObeliskV6.Bridges.SwapExtension.order4_contains (H : ObeliskV6.Bridges.QuaternionFourClass.G → Bool)
  (hH : ObeliskV6.Bridges.SwapExtension.IsSub H) (h4 : ObeliskV6.Bridges.SwapExtension.count H = 4) :
  H ObeliskV6.Bridges.SwapExtension.m1 = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.order4_contains

/--
info: 'ObeliskV6.Bridges.SwapExtension.ty_route_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.ty_route_closed

/--
info: ObeliskV6.Bridges.SwapExtension.ty_route_closed (H H' : ObeliskV6.Bridges.QuaternionFourClass.G → Bool)
  (hH : ObeliskV6.Bridges.SwapExtension.IsSub H) (hH' : ObeliskV6.Bridges.SwapExtension.IsSub H')
  (h4 : ObeliskV6.Bridges.SwapExtension.count H = 4) (h4' : ObeliskV6.Bridges.SwapExtension.count H' = 4) :
  ¬∀ (g : ObeliskV6.Bridges.QuaternionFourClass.G), H g = true → H' g = true → g = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.ty_route_closed

/--
info: def ObeliskV6.Bridges.SwapExtension.sQ : List Nat :=
[0, 2, 1, 7, 4, 6, 5, 3]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.sQ

/--
info: def ObeliskV6.Bridges.SwapExtension.sigma : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ⟨8 * ((↑g : Nat) / 8) + ObeliskV6.Bridges.SwapExtension.sQ.getD ((↑g : Nat) % 8) 0 % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.sigma

/--
info: 'ObeliskV6.Bridges.SwapExtension.sigma_aut' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.sigma_aut

/--
info: ObeliskV6.Bridges.SwapExtension.sigma_aut :
  (∀ (g h : ObeliskV6.Bridges.QuaternionFourClass.G),
      ObeliskV6.Bridges.SwapExtension.sigma (ObeliskV6.Bridges.QuaternionFourClass.gmul g h) =
        ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.SwapExtension.sigma g)
          (ObeliskV6.Bridges.SwapExtension.sigma h)) ∧
    ∀ (g : ObeliskV6.Bridges.QuaternionFourClass.G),
      ObeliskV6.Bridges.SwapExtension.sigma (ObeliskV6.Bridges.SwapExtension.sigma g) = g
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.sigma_aut

/--
info: def ObeliskV6.Bridges.SwapExtension.ginv : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  (List.find?
        (fun (h : ObeliskV6.Bridges.QuaternionFourClass.G) =>
          decide (ObeliskV6.Bridges.QuaternionFourClass.gmul g h = 0))
        (List.finRange 16)).getD
    0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.ginv

/--
info: 'ObeliskV6.Bridges.SwapExtension.sigma_outer' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.sigma_outer

/--
info: ObeliskV6.Bridges.SwapExtension.sigma_outer (c : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ∃ (g : ObeliskV6.Bridges.QuaternionFourClass.G),
    ObeliskV6.Bridges.SwapExtension.sigma g ≠
      ObeliskV6.Bridges.QuaternionFourClass.gmul (ObeliskV6.Bridges.QuaternionFourClass.gmul c g)
        (ObeliskV6.Bridges.SwapExtension.ginv c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.sigma_outer

/--
info: 'ObeliskV6.Bridges.SwapExtension.sigma_covers_swap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.sigma_covers_swap

/--
info: ObeliskV6.Bridges.SwapExtension.sigma_covers_swap (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionClass.x
        (ObeliskV6.Bridges.QuaternionFourClass.pq (ObeliskV6.Bridges.SwapExtension.sigma g)) =
      ObeliskV6.Bridges.QuaternionClass.y (ObeliskV6.Bridges.QuaternionFourClass.pq g) ∧
    ObeliskV6.Bridges.QuaternionClass.y
          (ObeliskV6.Bridges.QuaternionFourClass.pq (ObeliskV6.Bridges.SwapExtension.sigma g)) =
        ObeliskV6.Bridges.QuaternionClass.x (ObeliskV6.Bridges.QuaternionFourClass.pq g) ∧
      ObeliskV6.Bridges.QuaternionFourClass.aa (ObeliskV6.Bridges.SwapExtension.sigma g) =
        ObeliskV6.Bridges.QuaternionFourClass.aa g
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.sigma_covers_swap

/--
info: def ObeliskV6.Bridges.SwapExtension.θset : List (Nat × Nat) :=
[(1, 5), (1, 7), (2, 4), (2, 7), (3, 1), (3, 4), (4, 2), (4, 3), (4, 4), (4, 5), (5, 1), (5, 2), (5, 4), (5, 5), (6, 1),
  (6, 3), (6, 6), (6, 7), (7, 1), (7, 5), (7, 6), (7, 7)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.θset

/--
info: def ObeliskV6.Bridges.SwapExtension.θ : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g h : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  if
      ObeliskV6.Bridges.SwapExtension.θset.contains
          ((↑(ObeliskV6.Bridges.QuaternionFourClass.pq g) : Nat),
            (↑(ObeliskV6.Bridges.QuaternionFourClass.pq h) : Nat)) =
        true then
    1
  else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.θ

/--
info: def ObeliskV6.Bridges.SwapExtension.omMove : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g h k l : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.QuaternionFourClass.om (ObeliskV6.Bridges.SwapExtension.sigma g)
      (ObeliskV6.Bridges.SwapExtension.sigma h) (ObeliskV6.Bridges.SwapExtension.sigma k)
      (ObeliskV6.Bridges.SwapExtension.sigma l) +
    ObeliskV6.Bridges.QuaternionFourClass.om g h k l
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.omMove

/--
info: 'ObeliskV6.Bridges.SwapExtension.sigma_preserves_omega_mod2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.sigma_preserves_omega_mod2

/--
info: ObeliskV6.Bridges.SwapExtension.sigma_preserves_omega_mod2 :
  (ObeliskV6.Bridges.QuaternionFourClass.halfTriv ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.SwapExtension.omMove ObeliskV6.Bridges.QuaternionFourClass.univ fun (g h k : Fin 16) =>
      ObeliskV6.Bridges.SwapExtension.θ g h * ObeliskV6.Bridges.QuaternionFourClass.aa k) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.sigma_preserves_omega_mod2

/--
info: 'ObeliskV6.Bridges.SwapExtension.sigma_preserves_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.sigma_preserves_omega

/--
info: ObeliskV6.Bridges.SwapExtension.sigma_preserves_omega :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.univ
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.SwapExtension.omMove)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.sigma_preserves_omega

/--
info: @[reducible] def ObeliskV6.Bridges.SwapExtension.Gt : Type :=
Fin 32
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.Gt

/--
info: def ObeliskV6.Bridges.SwapExtension.tmul : ObeliskV6.Bridges.SwapExtension.Gt →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt :=
fun (u v : ObeliskV6.Bridges.SwapExtension.Gt) =>
  let g := ⟨(↑u : Nat) % 16, ⋯⟩;
  let h := ⟨(↑v : Nat) % 16, ⋯⟩;
  let h' := if (↑u : Nat) / 16 = 1 then ObeliskV6.Bridges.SwapExtension.sigma h else h;
  ⟨16 * (((↑u : Nat) / 16 + (↑v : Nat) / 16) % 2) + (↑(ObeliskV6.Bridges.QuaternionFourClass.gmul g h') : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.tmul

/--
info: def ObeliskV6.Bridges.SwapExtension.tone : ObeliskV6.Bridges.SwapExtension.Gt :=
0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.tone

/--
info: def ObeliskV6.Bridges.SwapExtension.s : ObeliskV6.Bridges.SwapExtension.Gt :=
16
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.s

/--
info: def ObeliskV6.Bridges.SwapExtension.tinv : ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt :=
fun (u : ObeliskV6.Bridges.SwapExtension.Gt) =>
  (List.find?
        (fun (v : ObeliskV6.Bridges.SwapExtension.Gt) =>
          decide (ObeliskV6.Bridges.SwapExtension.tmul u v = ObeliskV6.Bridges.SwapExtension.tone))
        (List.finRange 32)).getD
    0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.tinv

/--
info: 'ObeliskV6.Bridges.SwapExtension.Gt_group' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.Gt_group

/--
info: ObeliskV6.Bridges.SwapExtension.Gt_group :
  (∀ (a b c : ObeliskV6.Bridges.SwapExtension.Gt),
      ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapExtension.tmul a b) c =
        ObeliskV6.Bridges.SwapExtension.tmul a (ObeliskV6.Bridges.SwapExtension.tmul b c)) ∧
    ∀ (a : ObeliskV6.Bridges.SwapExtension.Gt),
      ObeliskV6.Bridges.SwapExtension.tmul ObeliskV6.Bridges.SwapExtension.tone a = a ∧
        ObeliskV6.Bridges.SwapExtension.tmul a ObeliskV6.Bridges.SwapExtension.tone = a ∧
          ObeliskV6.Bridges.SwapExtension.tmul a (ObeliskV6.Bridges.SwapExtension.tinv a) =
            ObeliskV6.Bridges.SwapExtension.tone
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.Gt_group

/--
info: def ObeliskV6.Bridges.SwapExtension.inH : ObeliskV6.Bridges.SwapExtension.Gt → Bool :=
fun (u : ObeliskV6.Bridges.SwapExtension.Gt) =>
  decide ((↑u : Nat) < 16) && ObeliskV6.Bridges.QuaternionFourClass.Mi ⟨(↑u : Nat) % 16, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.inH

/--
info: def ObeliskV6.Bridges.SwapExtension.tconj : ObeliskV6.Bridges.SwapExtension.Gt →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt :=
fun (g u : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapExtension.tmul g u)
    (ObeliskV6.Bridges.SwapExtension.tinv g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.tconj

/--
info: def ObeliskV6.Bridges.SwapExtension.Hl : List ObeliskV6.Bridges.SwapExtension.Gt :=
List.filter ObeliskV6.Bridges.SwapExtension.inH (List.finRange 32)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.Hl

/--
info: def ObeliskV6.Bridges.SwapExtension.odds : List ObeliskV6.Bridges.SwapExtension.Gt :=
List.filter (fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => decide ((↑u : Nat) ≥ 16)) (List.finRange 32)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.odds

/--
info: 'ObeliskV6.Bridges.SwapExtension.one_double_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.one_double_coset

/--
info: ObeliskV6.Bridges.SwapExtension.one_double_coset :
  (ObeliskV6.Bridges.SwapExtension.odds.all fun (g : ObeliskV6.Bridges.SwapExtension.Gt) =>
      ObeliskV6.Bridges.SwapExtension.odds.all fun (g' : ObeliskV6.Bridges.SwapExtension.Gt) =>
        ObeliskV6.Bridges.SwapExtension.Hl.any fun (h1 : ObeliskV6.Bridges.SwapExtension.Gt) =>
          ObeliskV6.Bridges.SwapExtension.Hl.any fun (h2 : ObeliskV6.Bridges.SwapExtension.Gt) =>
            ObeliskV6.Bridges.SwapExtension.tmul (ObeliskV6.Bridges.SwapExtension.tmul h1 g) h2 == g') =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.one_double_coset

/--
info: 'ObeliskV6.Bridges.SwapExtension.conj_H' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.conj_H

/--
info: ObeliskV6.Bridges.SwapExtension.conj_H (u : ObeliskV6.Bridges.SwapExtension.Gt) :
  ObeliskV6.Bridges.SwapExtension.inH u = true →
    (↑(ObeliskV6.Bridges.SwapExtension.tconj ObeliskV6.Bridges.SwapExtension.s u) : Nat) < 16 ∧
      ObeliskV6.Bridges.QuaternionFourClass.Mj
          ⟨(↑(ObeliskV6.Bridges.SwapExtension.tconj ObeliskV6.Bridges.SwapExtension.s u) : Nat) % 16, ⋯⟩ =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.conj_H

/--
info: def ObeliskV6.Bridges.SwapExtension.inN : ObeliskV6.Bridges.SwapExtension.Gt → Bool :=
fun (u : ObeliskV6.Bridges.SwapExtension.Gt) =>
  decide ((↑u : Nat) < 16) && (decide ((↑u : Nat) % 8 = 0) || decide ((↑u : Nat) % 8 = 4))
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.inN

/--
info: 'ObeliskV6.Bridges.SwapExtension.H_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.H_meet

/--
info: ObeliskV6.Bridges.SwapExtension.H_meet (u : ObeliskV6.Bridges.SwapExtension.Gt) :
  (ObeliskV6.Bridges.SwapExtension.inH u &&
      ObeliskV6.Bridges.SwapExtension.Hl.any fun (h : ObeliskV6.Bridges.SwapExtension.Gt) =>
        ObeliskV6.Bridges.SwapExtension.tconj ObeliskV6.Bridges.SwapExtension.s h == u) =
    ObeliskV6.Bridges.SwapExtension.inN u
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.H_meet

/--
info: 'ObeliskV6.Bridges.SwapExtension.omega_trivial_on_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.omega_trivial_on_H

/--
info: ObeliskV6.Bridges.SwapExtension.omega_trivial_on_H :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.Mi
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.omega_trivial_on_H

/--
info: def ObeliskV6.Bridges.SwapExtension.toD : ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.MirrorExtension.D :=
fun (u : ObeliskV6.Bridges.SwapExtension.Gt) =>
  have q := ObeliskV6.Bridges.QuaternionFourClass.pq ⟨(↑u : Nat) % 16, ⋯⟩;
  ((ObeliskV6.Bridges.QuaternionClass.x q == 1, ObeliskV6.Bridges.QuaternionClass.y q == 1), (↑u : Nat) / 16 == 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapExtension.toD

/--
info: 'ObeliskV6.Bridges.SwapExtension.to_mirror' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapExtension.to_mirror

/--
info: ObeliskV6.Bridges.SwapExtension.to_mirror :
  (∀ (u v : ObeliskV6.Bridges.SwapExtension.Gt),
      ObeliskV6.Bridges.SwapExtension.toD (ObeliskV6.Bridges.SwapExtension.tmul u v) =
        ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.SwapExtension.toD u)
          (ObeliskV6.Bridges.SwapExtension.toD v)) ∧
    (∀ (u : ObeliskV6.Bridges.SwapExtension.Gt),
        ObeliskV6.Bridges.SwapExtension.toD u = ObeliskV6.Bridges.MirrorExtension.one ↔
          ObeliskV6.Bridges.SwapExtension.inN u = true) ∧
      ObeliskV6.Bridges.SwapExtension.toD ObeliskV6.Bridges.SwapExtension.s = ObeliskV6.Bridges.MirrorExtension.mirror ∧
        (List.map ObeliskV6.Bridges.SwapExtension.toD ObeliskV6.Bridges.SwapExtension.Hl).eraseDups =
            ObeliskV6.Bridges.MirrorTwoCategory.Hset ∧
          (List.map ObeliskV6.Bridges.SwapExtension.toD
                (List.map (ObeliskV6.Bridges.SwapExtension.tconj ObeliskV6.Bridges.SwapExtension.s)
                  ObeliskV6.Bridges.SwapExtension.Hl)).eraseDups =
            ObeliskV6.Bridges.MirrorTwoCategory.d8X.conjH ObeliskV6.Bridges.MirrorExtension.mirror
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapExtension.to_mirror
