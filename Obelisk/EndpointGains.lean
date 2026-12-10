import Init

/-! **Carried into v6** from obelisk-v5 `Obelisk/EndpointGains.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Metric-free and generic: the endpoint-resolved 2×2 cross-ratio does not depend on unknown gains; no point of the geometry is mentioned. -/

namespace Obelisk

/-- The cross-ratio uses the two directed off-diagonal entries separately. -/
def endpointRatio (a b c d : Rat) : Rat := (a*d)/(b*c)

/-- A row gain times a column gain cancels. A common gain can be absorbed in either row factor. -/
theorem product_weight_cancels (u v x y a b c d : Rat)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    endpointRatio (u*a*x) (u*b*y) (v*c*x) (v*d*y) = endpointRatio a b c d := by
  simp only [endpointRatio, Rat.div_def, Rat.inv_mul_rev]
  grind [Rat.mul_inv_cancel u hu, Rat.mul_inv_cancel v hv,
    Rat.mul_inv_cancel x hx, Rat.mul_inv_cancel y hy]

theorem endpoint_unknown_gains (l u v x y a b c d : Rat)
    (hl : l ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    endpointRatio (l*u*a*x) (l*u*b*y) (l*v*c*x) (l*v*d*y) = endpointRatio a b c d :=
  product_weight_cancels _ _ _ _ _ _ _ _ (by grind) (by grind) hx hy

theorem pooling_changes_cross_ratio :
    let j : Rat := 1/4
    let a := j/2
    let b := j
    let c := j/4
    let d := j/2
    endpointRatio a b c d = 1 ∧ endpointRatio a ((b+c)/2) ((b+c)/2) d = 16/25 := by
  decide +kernel

end Obelisk
