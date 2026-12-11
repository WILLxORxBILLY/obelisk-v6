import ObeliskV6.Bridges.QuaternionPartitionFunction

/-!
# Join: which states on `S³/Q₈` the twist keeps

Lean core only. Builds on `Bridges.QuaternionPartitionFunction` (`Z(S¹ × S³/Q₈)` is `40`
untwisted and `16` with `ω`).

**The decomposition.** The state space of the Dijkgraaf–Witten theory on `N = S³/Q₈` is a sum over
flat connections up to conjugation, `ρ : Q₈ → G` mod `G`. Each class gives one state if the
`ω`-twisted character of the centralizer `C(ρ)` (the phases of `QuaternionPartitionFunction`) is
trivial, and none otherwise. Its contribution is `(1/|C(ρ)|) Σ_{g ∈ C(ρ)} phase(g, ρ)`, which is
`1` or `0`.

* `kept_iff_abelian`: for every `ρ`, the twisted phases over `C(ρ)` sum to `|C(ρ)|` when the image
  of `ρ` is abelian, and to `0` when it is a `Q₈`-type subgroup. Untwisted they always sum to
  `|C(ρ)|` (`untwisted_all_kept`).
* `nonabelian_count`: `96` homomorphisms have non-abelian image, each with centralizer of order `4`,
  so `96 · 4 / 16 = 24` classes. The other `16` homomorphisms contribute `16 · 16 / 16 = 16`.

So the twist keeps exactly the `16` abelian flat connections and removes the `24` with image `Q₈`
(`40 = 16 + 24`). That is the statement "no abelian probe sees `ω`" in the state space: every
abelian sector survives intact, and the twist removes exactly the non-abelian sector.
-/
namespace ObeliskV6.Bridges.QuaternionStateSpace

open ObeliskV6.Bridges.QuaternionClass (cyc)
open ObeliskV6.Bridges.QuaternionFourClass (G gmul om crossL)
open ObeliskV6.Bridges.QuaternionPartitionFunction (homsG extG push phase)

/-- The centralizer of the image of `ρ = (A, B)`. -/
def cent (p : G × G) : List G :=
  (List.finRange 16).filter fun g => gmul g p.1 == gmul p.1 g && gmul g p.2 == gmul p.2 g

/-- The sum of the phases of `w / 2` over the centralizer. -/
def phaseSum (w : G → G → G → G → Nat) (p : G × G) : Int :=
  ((cent p).map fun g => phase w (crossL g (push p cyc))).sum

/-- The image of `ρ` is abelian. -/
def abelianImage (p : G × G) : Bool := gmul p.1 p.2 == gmul p.2 p.1

/-- **A flat connection survives the twist exactly when its image is abelian.** -/
theorem kept_iff_abelian : homsG.all (fun p =>
    phaseSum om p == (if abelianImage p then ((cent p).length : Int) else 0)) = true := by
  decide +kernel

theorem untwisted_all_kept : homsG.all (fun p =>
    phaseSum (fun _ _ _ _ => 0) p == ((cent p).length : Int)) = true := by
  decide +kernel

/-- **`96` homomorphisms with non-abelian image, each with centralizer of order `4` (`24` classes);
`16` with abelian image, each with centralizer of order `16` (`16` classes).** -/
theorem nonabelian_count :
    (homsG.filter fun p => !abelianImage p).length = 96 ∧
    (homsG.filter fun p => !abelianImage p).all (fun p => (cent p).length == 4) = true ∧
    (homsG.filter abelianImage).length = 16 ∧
    (homsG.filter abelianImage).all (fun p => (cent p).length == 16) = true := by
  decide +kernel

end ObeliskV6.Bridges.QuaternionStateSpace
