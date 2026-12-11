import ObeliskV6.Bridges.QuaternionDomainWall

/-!
# Join: a closed 4-manifold on which the twisted and untwisted theories differ

Lean core only. Builds on `Bridges.QuaternionFourClass` (`ω = β ∪ a` on `G = Q₈ × ℤ/2`).

**The invariant.** The Dijkgraaf–Witten partition function of a closed oriented 4-manifold `M` is
`Z_ω(M) = (1/|G|) Σ_{φ : π₁M → G} ⟨φ*ω, [M]⟩` (Dijkgraaf–Witten, *Topological gauge theories and
group cohomology*, Commun. Math. Phys. 129 (1990), eq. (6.1)), with `⟨·,·⟩` read in `ℚ/ℤ` and
exponentiated. Take `M = S¹ × S³/Q₈`, `π₁M = ℤ × Q₈`. A homomorphism is a homomorphism
`ρ : Q₈ → G` and an element `g` commuting with its image. `φ_*[M]` is the shuffle product of the
circle `[g]` with `ρ_*[S³/Q₈]`, and `ρ_*[S³/Q₈]` is represented by the image of
`QuaternionClass.cyc` up to an odd multiple (it pairs to `½` with `β`), which is enough for a twist
of order `2`. `Z(S¹ × N)` is the dimension of the state space on `N`.

**The numbers** (`16 · Z`, `partition_S1_S3Q8`): `640` untwisted (`Z = 40`), `256` with `ω`
(`Z = 16`), `448` with the abelian-detected rival `x ∪ a³` (`Z = 28`). There are `112`
homomorphisms `Q₈ → G` (`homsG_length`). With `ω` the difference comes from the `96` homomorphisms
with image a `Q₈`-type subgroup. Their centralizer is `{±1, ±t}`, and `±t` carry the phase
`β(ρ) = −1`.

**Controls** (`partition_S1_RP3`). On `S¹ × ℝP³`, an abelian manifold, `ω` gives the untwisted value
`64` (`Z = 4`): no abelian probe sees it. The rival `x ∪ a³` gives `32` (`Z = 2`). On `T⁴` all three
give `Z = 736` (`research/abelian-blind-twist/partition.py`).

So the `3+1`D Dijkgraaf–Witten theories of `(G, ω)` and `(G, 0)` are different: they differ on the
closed manifold `S¹ × S³/Q₈`, and the state spaces on `S³/Q₈` have dimensions `16` and `40`. The
reading in this join is that the sum below is `Z_ω(M)`. That is Dijkgraaf–Witten's definition plus
the standard identifications of `π₁` and of the fundamental class, stated above and not
formalized.
-/
namespace ObeliskV6.Bridges.QuaternionPartitionFunction

open ObeliskV6.Bridges.QuaternionClass (Q cyc)
open ObeliskV6.Bridges.QuaternionFourClass (G gmul om xa3 crossL L3)

/-- The map `Q₈ → G` with `i ↦ A`, `j ↦ B`, extended by words. -/
def extG (A B : G) (q : Q) : G :=
  let k := gmul A B
  let m := gmul A A
  match q.val with
  | 0 => 0 | 1 => A | 2 => B | 3 => k
  | 4 => m | 5 => gmul m A | 6 => gmul m B | _ => gmul m k

/-- `extG A B` is a homomorphism. -/
def isHomG (p : G × G) : Bool :=
  (List.finRange 8).all fun g => (List.finRange 8).all fun h =>
    extG p.1 p.2 (QuaternionClass.mul g h) == gmul (extG p.1 p.2 g) (extG p.1 p.2 h)

/-- All homomorphisms `Q₈ → G`. -/
def homsG : List (G × G) :=
  ((List.finRange 16).flatMap fun a => (List.finRange 16).map fun b => (a, b)).filter isHomG

theorem homsG_length : homsG.length = 112 := by decide +kernel

/-- The image of a 3-chain of `Q₈` under `extG`. -/
def push (p : G × G) (c : List (Int × Q × Q × Q)) : List (Int × G × G × G) :=
  c.map fun t => (t.1, extG p.1 p.2 t.2.1, extG p.1 p.2 t.2.2.1, extG p.1 p.2 t.2.2.2)

/-- The integral pairing of a `ℤ/2`-valued 4-cochain with a 4-chain. -/
def pint (w : G → G → G → G → Nat) (c : List (Int × G × G × G × G)) : Int :=
  (c.map fun t => t.1 * (w t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 : Int)).sum

/-- The phase `exp(2πi ⟨w/2, c⟩) = ±1`. -/
def phase (w : G → G → G → G → Nat) (c : List (Int × G × G × G × G)) : Int :=
  if pint w c % 2 = 0 then 1 else -1

/-- `16 · Z_w(S¹ × N)`: the sum over `ρ` and over `g` commuting with the image of `ρ`, of the phase
of `w/2` on the shuffle `[g] × ρ_*(cyc)`. -/
def sixteenZ (w : G → G → G → G → Nat) (cy : List (Int × Q × Q × Q)) (hs : List (G × G)) : Int :=
  (hs.map fun p => (((List.finRange 16).filter fun g =>
      gmul g p.1 == gmul p.1 g && gmul g p.2 == gmul p.2 g).map
    (fun g => phase w (crossL g (push p cy)))).sum).sum

/-- **`16 · Z(S¹ × S³/Q₈)`: `640` untwisted, `256` with `ω`, `448` with `x ∪ a³`.** -/
theorem partition_S1_S3Q8 :
    sixteenZ (fun _ _ _ _ => 0) cyc homsG = 640 ∧ sixteenZ om cyc homsG = 256 ∧
    sixteenZ xa3 cyc homsG = 448 := by
  decide +kernel

/-- **The twisted theory is not the untwisted one:** `Z_ω(S¹ × S³/Q₈) = 16 ≠ 40 = Z_0`. -/
theorem twisted_ne_untwisted : sixteenZ om cyc homsG ≠ sixteenZ (fun _ _ _ _ => 0) cyc homsG := by
  rw [partition_S1_S3Q8.1, partition_S1_S3Q8.2.1]; decide

/-- The homomorphisms `ℤ/2 → G`, as the image of the generator. -/
def invols : List G := (List.finRange 16).filter fun h => gmul h h == 0

/-- `16 · Z_w(S¹ × ℝP³)`, with `L3` the fundamental 3-cycle of `ℝP³` pushed to `⟨h⟩`. -/
def sixteenZRP3 (w : G → G → G → G → Nat) : Int :=
  (invols.map fun h => (((List.finRange 16).filter fun g => gmul g h == gmul h g).map
    (fun g => phase w (crossL g (L3.map fun t =>
      (t.1, (if t.2.1.val = 8 then h else 0), (if t.2.2.1.val = 8 then h else 0),
        (if t.2.2.2.val = 8 then h else 0)))))).sum).sum

/-- **Controls on the abelian manifold `S¹ × ℝP³`: `64` untwisted and with `ω`; `32` with
`x ∪ a³`.** -/
theorem partition_S1_RP3 :
    sixteenZRP3 (fun _ _ _ _ => 0) = 64 ∧ sixteenZRP3 om = 64 ∧ sixteenZRP3 xa3 = 32 := by
  decide +kernel

end ObeliskV6.Bridges.QuaternionPartitionFunction
