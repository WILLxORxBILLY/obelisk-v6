import Obelisk.Readings.MirrorQuotient

/-! **Carried into v6** from obelisk-v5 `Obelisk/Laws/FiniteTransport.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a transport law on edges with conductances (a law of motion). -/

/-!
# A candidate finite transport law and its readings

`arena/evaluate.py` computes the rate of change of site **amounts** from differences of
**densities**. Each undirected link occurs once. Both endpoint increments use the same
input amounts, including when several links meet. The volume is an explicit positive
input: a diagonal half-cell, for instance, has only half of its radial bin weight.
-/
namespace Obelisk

open Lean.Grind

/-- An oriented listing of one undirected conductive link. -/
structure TransportEdge (H : Type) where
  source : H
  target : H
  conductance : Rat
  nonneg : 0 ≤ conductance

/-- Signed flux toward the target, computed from the two densities. -/
def TransportEdge.flux {H : Type} (e : TransportEdge H) (vol : H → {v : Rat // 0 < v})
    (amount : H → Rat) : Rat :=
  e.conductance * (amount e.source / (vol e.source).val - amount e.target / (vol e.target).val)

/-- The simultaneous generator action as a finite list of signed site rates. Repeated sites
contribute additively to each linear reading. -/
def transportRate {H : Type} (edges : List (TransportEdge H)) (vol : H → {v : Rat // 0 < v})
    (amount : H → Rat) : State H Rat :=
  edges.foldr (fun e acc => transfer e.source e.target (e.flux vol amount) acc) []

/-- Finite balance identity: each flux contributes the difference of the two site tests. -/
theorem reading_transportRate {H : Type} (test : H → Rat) (edges : List (TransportEdge H))
    (vol : H → {v : Rat // 0 < v}) (amount : H → Rat) :
    siteReading test (transportRate edges vol amount) =
      (edges.map (fun e => e.flux vol amount * (test e.target - test e.source))).sum := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    change siteReading test (transfer _ _ _ (transportRate es vol amount)) = _
    rw [siteReading_transfer, ih]; rfl

/-- The two endpoint depths enter a single joint test before summing amounts over sites. -/
def pairedReading {H : Type} [PairSpace H Rat] (test : Rat → Rat → Rat) (s : State H Rat) : Rat :=
  siteReading (fun p => test (PairSpace.depthX p) (PairSpace.depthY p)) s

/-- The arena's pooled test gives each endpoint half the weight, including on the diagonal. -/
def pooledMean {H : Type} [PairSpace H Rat] (w : Rat → Rat) (s : State H Rat) : Rat :=
  pairedReading (fun x y => (w x + w y) / 2) s

section Mirror
variable {H : Type} [Meridional2D H Rat]

/-- The earlier `pooled` counts both endpoints in full. -/
theorem twice_pooledMean (w : Rat → Rat) (s : State H Rat) : 2 * pooledMean w s = pooled w s := by
  induction s with
  | nil => change (2 : Rat) * 0 = 0; grind
  | cons e es ih =>
    simp only [pooledMean, pairedReading, siteReading, pooled, List.foldr] at ih ⊢
    grind

/-- The arena's optional mirror link has conductance `g` times the partners' mean volume. -/
def mirrorEdge (vol : H → {v : Rat // 0 < v}) (g : {r : Rat // 0 ≤ r}) (p : H) : TransportEdge H :=
  { source := p, target := Meridional2D.partner p,
    conductance := g.val * ((vol p).val + (vol (Meridional2D.partner p)).val) / 2,
    nonneg := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg g.property (Rat.add_nonneg
        (Rat.le_of_lt (vol p).property) (Rat.le_of_lt (vol _).property)))
        (Rat.le_of_lt (Rat.inv_pos.mpr (by decide))) }

/-- Adding mirror exchange to any fixed list of transport links leaves the instantaneous
reading of every symmetric joint test unchanged at the given input state. To reproduce the
arena use one representative per mirror edge. The identity also holds with repetitions. -/
theorem symmetric_reading_mirror_exchange (test : Rat → Rat → Rat) (hs : ∀ x y, test x y = test y x)
    (reps : List H) (edges : List (TransportEdge H)) (vol : H → {v : Rat // 0 < v})
    (g : {r : Rat // 0 ≤ r}) (amount : H → Rat) :
    pairedReading test (transportRate (reps.map (mirrorEdge vol g) ++ edges) vol amount) =
      pairedReading test (transportRate edges vol amount) := by
  have blind := (mirror_transfer_iff_factors (fun p : H => test (PairSpace.depthX p) (PairSpace.depthY p))).2
    ⟨orbitPairTest test hs, fun _ => rfl⟩
  induction reps with
  | nil => rfl
  | cons p ps ih =>
    change siteReading _ (transfer p (Meridional2D.partner p) _ _) = _
    rw [blind]; exact ih

/-- In particular, mirror exchange contributes zero directly to every pooled bin derivative.
Subsequent transport is evaluated on a changed amount state and can reveal exchange later. -/
theorem pooledMean_mirror_exchange (w : Rat → Rat) (reps : List H) (edges : List (TransportEdge H))
    (vol : H → {v : Rat // 0 < v}) (g : {r : Rat // 0 ≤ r}) (amount : H → Rat) :
    pooledMean w (transportRate (reps.map (mirrorEdge vol g) ++ edges) vol amount) =
      pooledMean w (transportRate edges vol amount) :=
  symmetric_reading_mirror_exchange _ (fun _ _ => by grind) reps edges vol g amount

end Mirror
end Obelisk
