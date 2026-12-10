import Obelisk.Readings.FiniteTransport

/-! # Guard entries for `Obelisk.Readings.FiniteTransport`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/FiniteTransport.lean` -/

/--
info: def Obelisk.TransportEdge.flux : {H : Type} → Obelisk.TransportEdge H → (H → { v : Rat // 0 < v }) → (H → Rat) → Rat :=
fun {H : Type} (e : Obelisk.TransportEdge H) (vol : H → { v : Rat // 0 < v }) (amount : H → Rat) =>
  e.conductance * (amount e.source / (vol e.source).val - amount e.target / (vol e.target).val)
-/
#guard_msgs in
#print Obelisk.TransportEdge.flux

/--
info: def Obelisk.transportRate : {H : Type} →
  List (Obelisk.TransportEdge H) → (H → { v : Rat // 0 < v }) → (H → Rat) → Obelisk.State H Rat :=
fun {H : Type} (edges : List (Obelisk.TransportEdge H)) (vol : H → { v : Rat // 0 < v }) (amount : H → Rat) =>
  List.foldr
    (fun (e : Obelisk.TransportEdge H) (acc : Obelisk.State H Rat) =>
      Obelisk.transfer e.source e.target (e.flux vol amount) acc)
    [] edges
-/
#guard_msgs in
#print Obelisk.transportRate

/--
info: 'Obelisk.reading_transportRate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.reading_transportRate

/--
info: Obelisk.reading_transportRate {H : Type} (test : H → Rat) (edges : List (Obelisk.TransportEdge H))
  (vol : H → { v : Rat // 0 < v }) (amount : H → Rat) :
  Obelisk.siteReading test (Obelisk.transportRate edges vol amount) =
    (List.map (fun (e : Obelisk.TransportEdge H) => e.flux vol amount * (test e.target - test e.source)) edges).sum
-/
#guard_msgs in
#check Obelisk.reading_transportRate

/--
info: def Obelisk.pairedReading : {H : Type} → [Obelisk.PairSpace H Rat] → (Rat → Rat → Rat) → Obelisk.State H Rat → Rat :=
fun {H : Type} [Obelisk.PairSpace H Rat] (test : Rat → Rat → Rat) (s : Obelisk.State H Rat) =>
  Obelisk.siteReading (fun (p : H) => test (Obelisk.PairSpace.depthX p) (Obelisk.PairSpace.depthY p)) s
-/
#guard_msgs in
#print Obelisk.pairedReading

/--
info: def Obelisk.pooledMean : {H : Type} → [Obelisk.PairSpace H Rat] → (Rat → Rat) → Obelisk.State H Rat → Rat :=
fun {H : Type} [Obelisk.PairSpace H Rat] (w : Rat → Rat) (s : Obelisk.State H Rat) =>
  Obelisk.pairedReading (fun (x y : Rat) => (w x + w y) / 2) s
-/
#guard_msgs in
#print Obelisk.pooledMean

/--
info: 'Obelisk.twice_pooledMean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.twice_pooledMean

/--
info: Obelisk.twice_pooledMean {H : Type} [Obelisk.Meridional2D H Rat] (w : Rat → Rat) (s : Obelisk.State H Rat) :
  2 * Obelisk.pooledMean w s = Obelisk.pooled w s
-/
#guard_msgs in
#check Obelisk.twice_pooledMean

/--
info: def Obelisk.mirrorEdge : {H : Type} →
  [Obelisk.Meridional2D H Rat] → (H → { v : Rat // 0 < v }) → { r : Rat // 0 ≤ r } → H → Obelisk.TransportEdge H :=
fun {H : Type} [Obelisk.Meridional2D H Rat] (vol : H → { v : Rat // 0 < v }) (g : { r : Rat // 0 ≤ r }) (p : H) =>
  { source := p, target := Obelisk.Meridional2D.partner p,
    conductance := g.val * ((vol p).val + (vol (Obelisk.Meridional2D.partner p)).val) / 2, nonneg := ⋯ }
-/
#guard_msgs in
#print Obelisk.mirrorEdge

/--
info: 'Obelisk.symmetric_reading_mirror_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.symmetric_reading_mirror_exchange

/--
info: Obelisk.symmetric_reading_mirror_exchange {H : Type} [Obelisk.Meridional2D H Rat] (test : Rat → Rat → Rat)
  (hs : ∀ (x y : Rat), test x y = test y x) (reps : List H) (edges : List (Obelisk.TransportEdge H))
  (vol : H → { v : Rat // 0 < v }) (g : { r : Rat // 0 ≤ r }) (amount : H → Rat) :
  Obelisk.pairedReading test (Obelisk.transportRate (List.map (Obelisk.mirrorEdge vol g) reps ++ edges) vol amount) =
    Obelisk.pairedReading test (Obelisk.transportRate edges vol amount)
-/
#guard_msgs in
#check Obelisk.symmetric_reading_mirror_exchange

/--
info: 'Obelisk.pooledMean_mirror_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pooledMean_mirror_exchange

/--
info: Obelisk.pooledMean_mirror_exchange {H : Type} [Obelisk.Meridional2D H Rat] (w : Rat → Rat) (reps : List H)
  (edges : List (Obelisk.TransportEdge H)) (vol : H → { v : Rat // 0 < v }) (g : { r : Rat // 0 ≤ r })
  (amount : H → Rat) :
  Obelisk.pooledMean w (Obelisk.transportRate (List.map (Obelisk.mirrorEdge vol g) reps ++ edges) vol amount) =
    Obelisk.pooledMean w (Obelisk.transportRate edges vol amount)
-/
#guard_msgs in
#check Obelisk.pooledMean_mirror_exchange

/-! ## Obelisk.Readings.FiniteTransport — `Obelisk/Readings/FiniteTransport.lean` -/

/--
info: structure Obelisk.TransportEdge (H : Type) : Type
number of parameters: 1
fields:
  Obelisk.TransportEdge.source : H
  Obelisk.TransportEdge.target : H
  Obelisk.TransportEdge.conductance : Rat
  Obelisk.TransportEdge.nonneg : 0 ≤ self.conductance
constructor:
  Obelisk.TransportEdge.mk {H : Type} (source target : H) (conductance : Rat) (nonneg : 0 ≤ conductance) :
    Obelisk.TransportEdge H
-/
#guard_msgs in
#print Obelisk.TransportEdge
