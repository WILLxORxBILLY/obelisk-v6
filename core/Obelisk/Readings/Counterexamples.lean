import Obelisk.Readings.FiniteTransport

/-! **Carried into v6** from obelisk-v5 `Obelisk/Counterexamples.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds concrete finite volume and conductance assignments to the transport law of `Readings.FiniteTransport`: witnesses where pooled means do not separate. -/

/-!
# Exact finite witnesses for the limits of pooled readings

The flat host supplies two depths and a mirror. Volumes and conductances below are explicit
inputs. The four-bin preparations use the midpoint depths and exterior blocks in the arena at
`n = 4`, with half the amount in each occupied block.
-/
namespace Obelisk

open Lean.Grind

/-- On one off-diagonal link with unit volumes, unit strength and a unit source amount,
the reading of the first depth changes at rate `1/2` while every pooled bin has zero rate.
This drops joint-test symmetry in `symmetric_reading_mirror_exchange`. -/
theorem asymmetric_reading_detects_mirror_exchange :
    let p : FlatMeridianPt Rat := ⟨1 / 8, 5 / 8⟩
    let vol := fun _ : FlatMeridianPt Rat => (⟨1, by decide⟩ : {v : Rat // 0 < v})
    let g : {r : Rat // 0 ≤ r} := ⟨1, by decide⟩
    let amount := fun q => if q = p then (1 : Rat) else 0
    let rate := transportRate [mirrorEdge vol g p] vol amount
    (∀ w, pooledMean w rate = 0) ∧ pairedReading (fun x _ => x) rate = 1 / 2 := by
  dsimp only
  constructor
  · intro w
    exact pooledMean_mirror_exchange w [_] [] _ _ _
  · unfold pairedReading
    rw [reading_transportRate]
    simp only [List.map, List.sum_cons, List.sum_nil, mirrorEdge, TransportEdge.flux,
      Meridional2D.partner, PairSpace.depthX, FlatMeridianPt.mk.injEq, ite_true]
    grind

/-- The four occupied blocks of the arena witness, embedded at the bin midpoints on the flat
meridian. The switch interchanges the two vertical endpoints. -/
def fourBinPreparation (switched : Bool) : State (FlatMeridianPt Rat) Rat :=
  if switched then [(⟨1 / 8, 7 / 8⟩, 1 / 2), (⟨3 / 8, 5 / 8⟩, 1 / 2)]
  else [(⟨1 / 8, 5 / 8⟩, 1 / 2), (⟨3 / 8, 7 / 8⟩, 1 / 2)]

/-- The symmetric joint test `x*y` retains pairing information lost by all pooled tests. -/
theorem fourBin_paired_pooled_witness :
    (∀ w, pooledMean w (fourBinPreparation false) = pooledMean w (fourBinPreparation true)) ∧
    pairedReading (· * ·) (fourBinPreparation false) = 13 / 64 ∧
    pairedReading (· * ·) (fourBinPreparation true) = 11 / 64 := by
  simp only [fourBinPreparation, Bool.false_eq_true, ite_false, ite_true, pooledMean,
    pairedReading, siteReading, List.foldr, PairSpace.depthX, PairSpace.depthY]
  grind

/-- Even knowing the entire pooled functional cannot recover this mirror-invariant joint test. -/
theorem pooledMean_cannot_predict_depth_product :
    ¬ ∃ f : ((Rat → Rat) → Rat) → Rat, ∀ s : State (FlatMeridianPt Rat) Rat,
      f (fun w => pooledMean w s) = pairedReading (· * ·) s := by
  obtain ⟨hsame, h₁, h₂⟩ := fourBin_paired_pooled_witness
  apply snapshot_cannot_predict _ _ (fourBinPreparation false) (fourBinPreparation true)
    (funext hsame)
  rw [h₁, h₂]; grind

end Obelisk
