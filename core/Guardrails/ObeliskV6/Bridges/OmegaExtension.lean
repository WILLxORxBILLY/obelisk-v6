import ObeliskV6.Bridges.OmegaExtension

/-! # Guard entries for `ObeliskV6.Bridges.OmegaExtension`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.OmegaExtension — `core/ObeliskV6/Bridges/OmegaExtension.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.OmegaExtension.Γ : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.Γ

/--
info: def ObeliskV6.Bridges.OmegaExtension.sigQ : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q :=
fun (q : ObeliskV6.Bridges.QuaternionClass.Q) => ⟨ObeliskV6.Bridges.SwapExtension.sQ.getD (↑q : Nat) 0 % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.sigQ

/--
info: def ObeliskV6.Bridges.OmegaExtension.gmG : ObeliskV6.Bridges.OmegaExtension.Γ →
  ObeliskV6.Bridges.OmegaExtension.Γ → ObeliskV6.Bridges.OmegaExtension.Γ :=
fun (u v : ObeliskV6.Bridges.OmegaExtension.Γ) =>
  let q := ⟨(↑u : Nat) % 8, ⋯⟩;
  let r := ⟨(↑v : Nat) % 8, ⋯⟩;
  let r' := if (↑u : Nat) / 8 = 1 then ObeliskV6.Bridges.OmegaExtension.sigQ r else r;
  ⟨8 * (((↑u : Nat) / 8 + (↑v : Nat) / 8) % 2) + (↑(ObeliskV6.Bridges.QuaternionClass.mul q r') : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.gmG

/--
info: def ObeliskV6.Bridges.OmegaExtension.cbarTable : Nat :=
507853317114058316101631891832861706086731414245297406637530837288671324650975115955001563035888834657501034424285199758406219248686082987275216561131526118388441306882272676931882881537619778135631221945654007499823078056165655540285718211419872803453964550909768912258171980037404397171936175010041105059271674737331723224838786848997428090878437520702130307746794829499074351368926689089354814229568850067497463849341752645132040731440798359326367491723545369164474425485529453889203217687511782851387591435799319790242528922775955499770865190379763365814256787932411648081601743989613271451806398975571359415254159483855674946315846196910017217278699365972636532942659345402651062906182712896233647771277562200589417559456124179021401781561799375330308946750974651154496654273526378848007067417170408821671343100576112321044827650661097776101610174769281398352208186908747223619505318552247061924140082735724211926553500641675627978549446216808247493511102195016167570772336323172140143821323267002621217811737585708223159356723921886457477283419709317693827883913609756846842033228181637891211214851398397030870915014643308838528769130084220038571260947868466601228881071103928710128328067422616088117861945226877522948441243648
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.cbarTable

/--
info: def ObeliskV6.Bridges.OmegaExtension.cbar : ObeliskV6.Bridges.OmegaExtension.Γ →
  ObeliskV6.Bridges.OmegaExtension.Γ → ObeliskV6.Bridges.OmegaExtension.Γ → Nat :=
fun (g h k : ObeliskV6.Bridges.OmegaExtension.Γ) =>
  if ObeliskV6.Bridges.OmegaExtension.cbarTable.testBit (256 * (↑g : Nat) + 16 * (↑h : Nat) + (↑k : Nat)) = true then 1
  else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.cbar

/--
info: def ObeliskV6.Bridges.OmegaExtension.etaTable : Nat :=
16341933829504671744
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.etaTable

/--
info: def ObeliskV6.Bridges.OmegaExtension.eta : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (p q : ObeliskV6.Bridges.QuaternionClass.Q) =>
  if ObeliskV6.Bridges.OmegaExtension.etaTable.testBit (8 * (↑p : Nat) + (↑q : Nat)) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.eta

/--
info: 'ObeliskV6.Bridges.OmegaExtension.cbar_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OmegaExtension.cbar_cocycle

/--
info: ObeliskV6.Bridges.OmegaExtension.cbar_cocycle (g h k l : ObeliskV6.Bridges.OmegaExtension.Γ) :
  (ObeliskV6.Bridges.OmegaExtension.cbar h k l +
              ObeliskV6.Bridges.OmegaExtension.cbar (ObeliskV6.Bridges.OmegaExtension.gmG g h) k l +
            ObeliskV6.Bridges.OmegaExtension.cbar g (ObeliskV6.Bridges.OmegaExtension.gmG h k) l +
          ObeliskV6.Bridges.OmegaExtension.cbar g h (ObeliskV6.Bridges.OmegaExtension.gmG k l) +
        ObeliskV6.Bridges.OmegaExtension.cbar g h k) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.OmegaExtension.cbar_cocycle

/--
info: def ObeliskV6.Bridges.OmegaExtension.ιQ : ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.OmegaExtension.Γ :=
fun (q : ObeliskV6.Bridges.QuaternionClass.Q) => ⟨(↑q : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.ιQ

/--
info: 'ObeliskV6.Bridges.OmegaExtension.cbar_restricts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OmegaExtension.cbar_restricts

/--
info: ObeliskV6.Bridges.OmegaExtension.cbar_restricts (p q r : ObeliskV6.Bridges.QuaternionClass.Q) :
  (ObeliskV6.Bridges.OmegaExtension.cbar (ObeliskV6.Bridges.OmegaExtension.ιQ p) (ObeliskV6.Bridges.OmegaExtension.ιQ q)
                  (ObeliskV6.Bridges.OmegaExtension.ιQ r) +
                ObeliskV6.Bridges.QuaternionClass.c3 p q r +
              ObeliskV6.Bridges.OmegaExtension.eta q r +
            ObeliskV6.Bridges.OmegaExtension.eta (ObeliskV6.Bridges.QuaternionClass.mul p q) r +
          ObeliskV6.Bridges.OmegaExtension.eta p (ObeliskV6.Bridges.QuaternionClass.mul q r) +
        ObeliskV6.Bridges.OmegaExtension.eta p q) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.OmegaExtension.cbar_restricts

/--
info: def ObeliskV6.Bridges.OmegaExtension.toΓ : ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.OmegaExtension.Γ :=
fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => ⟨8 * ((↑u : Nat) / 16) + (↑u : Nat) % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.toΓ

/--
info: def ObeliskV6.Bridges.OmegaExtension.ta : ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (u : ObeliskV6.Bridges.SwapExtension.Gt) => (↑u : Nat) / 8 % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.ta

/--
info: 'ObeliskV6.Bridges.OmegaExtension.Gt_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OmegaExtension.Gt_split

/--
info: ObeliskV6.Bridges.OmegaExtension.Gt_split :
  (∀ (u v : ObeliskV6.Bridges.SwapExtension.Gt),
      ObeliskV6.Bridges.OmegaExtension.toΓ (ObeliskV6.Bridges.SwapExtension.tmul u v) =
          ObeliskV6.Bridges.OmegaExtension.gmG (ObeliskV6.Bridges.OmegaExtension.toΓ u)
            (ObeliskV6.Bridges.OmegaExtension.toΓ v) ∧
        ObeliskV6.Bridges.OmegaExtension.ta (ObeliskV6.Bridges.SwapExtension.tmul u v) =
          (ObeliskV6.Bridges.OmegaExtension.ta u + ObeliskV6.Bridges.OmegaExtension.ta v) % 2) ∧
    ∀ (g : ObeliskV6.Bridges.OmegaExtension.Γ) (e : Fin 2),
      ∃ (u : ObeliskV6.Bridges.SwapExtension.Gt),
        ObeliskV6.Bridges.OmegaExtension.toΓ u = g ∧ ObeliskV6.Bridges.OmegaExtension.ta u = (↑e : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.OmegaExtension.Gt_split

/--
info: def ObeliskV6.Bridges.OmegaExtension.Omega : ObeliskV6.Bridges.SwapExtension.Gt →
  ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → ObeliskV6.Bridges.SwapExtension.Gt → Nat :=
fun (u v w z : ObeliskV6.Bridges.SwapExtension.Gt) =>
  ObeliskV6.Bridges.OmegaExtension.cbar (ObeliskV6.Bridges.OmegaExtension.toΓ u)
      (ObeliskV6.Bridges.OmegaExtension.toΓ v) (ObeliskV6.Bridges.OmegaExtension.toΓ w) *
    ObeliskV6.Bridges.OmegaExtension.ta z
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.Omega

/--
info: 'ObeliskV6.Bridges.OmegaExtension.cbar_le' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OmegaExtension.cbar_le

/--
info: ObeliskV6.Bridges.OmegaExtension.cbar_le (g h k : ObeliskV6.Bridges.OmegaExtension.Γ) :
  ObeliskV6.Bridges.OmegaExtension.cbar g h k ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.OmegaExtension.cbar_le

/--
info: 'ObeliskV6.Bridges.OmegaExtension.Omega_cocycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OmegaExtension.Omega_cocycle

/--
info: ObeliskV6.Bridges.OmegaExtension.Omega_cocycle (u v w z y : ObeliskV6.Bridges.SwapExtension.Gt) :
  (ObeliskV6.Bridges.OmegaExtension.Omega v w z y +
                ObeliskV6.Bridges.OmegaExtension.Omega (ObeliskV6.Bridges.SwapExtension.tmul u v) w z y +
              ObeliskV6.Bridges.OmegaExtension.Omega u (ObeliskV6.Bridges.SwapExtension.tmul v w) z y +
            ObeliskV6.Bridges.OmegaExtension.Omega u v (ObeliskV6.Bridges.SwapExtension.tmul w z) y +
          ObeliskV6.Bridges.OmegaExtension.Omega u v w (ObeliskV6.Bridges.SwapExtension.tmul z y) +
        ObeliskV6.Bridges.OmegaExtension.Omega u v w z) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.OmegaExtension.Omega_cocycle

/--
info: def ObeliskV6.Bridges.OmegaExtension.ι : ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.SwapExtension.Gt :=
fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) => ⟨(↑g : Nat), ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.ι

/--
info: def ObeliskV6.Bridges.OmegaExtension.etaA : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g h k : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.OmegaExtension.eta (ObeliskV6.Bridges.QuaternionFourClass.pq g)
      (ObeliskV6.Bridges.QuaternionFourClass.pq h) *
    ObeliskV6.Bridges.QuaternionFourClass.aa k
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.etaA

/--
info: def ObeliskV6.Bridges.OmegaExtension.OmegaMinus : ObeliskV6.Bridges.QuaternionFourClass.G →
  ObeliskV6.Bridges.QuaternionFourClass.G →
    ObeliskV6.Bridges.QuaternionFourClass.G → ObeliskV6.Bridges.QuaternionFourClass.G → Nat :=
fun (g h k l : ObeliskV6.Bridges.QuaternionFourClass.G) =>
  ObeliskV6.Bridges.OmegaExtension.Omega (ObeliskV6.Bridges.OmegaExtension.ι g) (ObeliskV6.Bridges.OmegaExtension.ι h)
      (ObeliskV6.Bridges.OmegaExtension.ι k) (ObeliskV6.Bridges.OmegaExtension.ι l) +
    ObeliskV6.Bridges.QuaternionFourClass.om g h k l
-/
#guard_msgs in
#print ObeliskV6.Bridges.OmegaExtension.OmegaMinus

/--
info: 'ObeliskV6.Bridges.OmegaExtension.Omega_restricts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OmegaExtension.Omega_restricts

/--
info: ObeliskV6.Bridges.OmegaExtension.Omega_restricts :
  ObeliskV6.Bridges.QuaternionFourClass.halfTriv ObeliskV6.Bridges.QuaternionFourClass.gmul
      ObeliskV6.Bridges.OmegaExtension.OmegaMinus ObeliskV6.Bridges.QuaternionFourClass.univ
      ObeliskV6.Bridges.OmegaExtension.etaA =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.OmegaExtension.Omega_restricts

/--
info: 'ObeliskV6.Bridges.OmegaExtension.Omega_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.OmegaExtension.Omega_extends

/--
info: ObeliskV6.Bridges.OmegaExtension.Omega_extends :
  ObeliskV6.Cited.PointedMorita.TrivialOn ObeliskV6.Bridges.QuaternionFourClass.gmul
    ObeliskV6.Bridges.QuaternionFourClass.univ
    (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.OmegaExtension.OmegaMinus)
-/
#guard_msgs in
#check ObeliskV6.Bridges.OmegaExtension.Omega_extends
