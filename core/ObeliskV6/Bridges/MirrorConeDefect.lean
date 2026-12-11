import ObeliskV6.Bridges.ConeFluxProbes
import ObeliskV6.Bridges.LadderSurface
import ObeliskV6.Bridges.SwapExtension

/-!
# Join: the mirror defect's action and self-fusion on the boundary's quaternion lifts

Lean core only. Joins `Bridges.ConeFluxProbes` and `Bridges.ConeBoundaryGroup` (the boundary's signed
quaternion lift `toQ` and its two ordered `π̃` flux probes) to `Bridges.SwapExtension` (the
32-element swap extension `Gt = (Q₈ × ⟨nappe⟩) ⋊ ⟨s⟩` lifting `D₈`), `Bridges.MirrorTwoCategory`
(the gauged `⟨X⟩` mirror 2-category `C(D₈, ⟨X⟩, π̃, 0)` with `D □ D = V_[e] ⊞ V_[Z]`), and
`Bridges.LadderSurface` (the Tambara–Yamagami commutator bicharacter `χ_ω` on `K = ℤ/2 × ℤ/2`).

**Stated choices.** Uses the encoding `ConeBoundaryGroup.toQ` (`(s, (a₁, a₂)) ↦ (−1)^s i^{a₂} j^{a₁}`
with nappe bit `0`) and `MirrorTwoCategory`'s choice of condensed subgroup `H = ⟨X⟩` (`axis false`).
Every statement on cohomologous flux representatives (`KleinFluxProbes.same`) and central-sign
pairs `{±toQ(g)}` is invariant under changing the cochain representative or the central sign.

**Proved.**
1. *Full quaternion commutator = Tambara–Yamagami bicharacter = two ordered probes*
   (`chi_reorders`, `chi_from_ordered_probes`, `diagonal_commutator_from_sum`): for **every**
   `g, h ∈ K`, `LadderSurface.chi g h` is the central sign reordering `toQ (s, g)` past
   `toQ (t, h)` in `Q₈`. On the two coordinate axes it equals the ordered `π̃` flux probe
   `probe f (axis b)`; on the diagonal `XZ = (true, true)` — where the direct `π̃` probe vanishes
   identically (`ConeFluxProbes.diagonal_limit`) — the `Q₈` commutator sign is recovered as the
   mirror-invariant mod-2 sum `(probe f (axis false) + probe f (axis true)) % 2` for any
   cohomologous representative `f` of `F g`.
2. *Odd swap conjugation on the quaternion lifts* (`odd_conj_cone_lift`, `odd_conj_swaps_axes_fixes_XZ`,
   `mirror_swaps_probes`, `chi_mirror_invariant`): embedding `toQ` into `Gt` at nappe bit `0`
   (`coneGt`), conjugation by **every** odd element `u ∈ Gt` (`u ≥ 16`, projecting under
   `SwapExtension.toD` to the odd mirror coset of `D₈`) keeps the nappe bit `0` and carries
   `{±toQ(g)}` to `{±toQ(sw g)}` — exchanging the axis lifts `{±j} ↔ {±i}`, preserving `{±k}`,
   exchanging the two ordered flux probes `probe f (axis false) ↔ probe f (axis true)`, and
   preserving their mod-2 sum (`XZ` commutator) and `χ_ω`.
3. *Why `D □ D = V_[e] ⊞ V_[Z]` has two summands on the boundary* (`cosetX_iff_probe`,
   `ty_fusion_transversal_by_probe`, `mirror_defect_fusion_reads_X_commutator`): condensing
   `H = ⟨X⟩` (`axis false`) identifies `g, h ∈ K` in the same `⟨X⟩` double coset of
   `MirrorTwoCategory.even_components` iff their cone lifts have the same quaternion commutator
   sign against `toQ(X)` (`probe (F g) (axis false) = probe (F h) (axis false)`). The two summands
   `[one, iota Z]` of `MirrorTwoCategory.mirror_ty_fusion` (`D □ D = V_[e] ⊞ V_[Z]`) are the
   image of `[zero, axis true]`, the unique `⟨Z⟩`-supported transversal of `K / ⟨X⟩`, separated by
   that surviving `X`-commutator bit (`0` on `e`, `1` on `Z`).
-/
namespace ObeliskV6.Bridges.MirrorConeDefect

open ObeliskV6.Cocycles.Z2xZ2 (G zero add allG)
open ObeliskV6.Bridges.QuaternionClass (Q mul)
open ObeliskV6.Bridges.QuaternionFourClass (ι)
open ObeliskV6.Bridges.ConeBoundaryGroup (toQ)
open ObeliskV6.Bridges.KleinFluxProbes (Co F probe decode same probe_invariant)
open ObeliskV6.Bridges.ConeFluxProbes (axis)
open ObeliskV6.Bridges.LadderSurface (chi)
open ObeliskV6.Bridges.MirrorExtension (D iota one mirror sw)
open ObeliskV6.Bridges.MirrorTwoCategory (d8X Hset)
open ObeliskV6.Bridges.SwapExtension (Gt tconj toD)
open ObeliskV6.Cited.FusionExtensions (TYDefectFusion)

/-- Embed a signed cone lift `(s, g)` into the 32-element swap group `Gt` at nappe bit `0`. -/
def coneGt (s : Bool) (g : G) : Gt :=
  ⟨(ι (toQ (s, g))).val, by have := (ι (toQ (s, g))).isLt; omega⟩

/-- The mirror-invariant sum of the two ordered `π̃` flux probes, mod `2`. -/
def diagProbe (f : Co) : Int := (probe f (axis false) + probe f (axis true)) % 2

theorem diagProbe_invariant {f h : Co} (e : same f h) : diagProbe f = diagProbe h := by
  unfold diagProbe
  rw [probe_invariant e (axis false), probe_invariant e (axis true)]

/-! ## 1. Quaternion commutator = `χ_ω` = the two ordered probes and their sum -/

/-- For every `g, h ∈ K`, `LadderSurface.chi g h` is the exact central sign reordering the signed
cone lifts `toQ (s, g)` and `toQ (t, h)` in `Q₈`. -/
theorem chi_reorders (g h : G) (s t : Bool) :
    mul (toQ (s, g)) (toQ (t, h)) =
      mul (toQ (chi g h == 1, zero)) (mul (toQ (t, h)) (toQ (s, g))) := by
  obtain ⟨g1, g2⟩ := g
  obtain ⟨h1, h2⟩ := h
  cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> cases s <;> cases t <;> decide

/-- The two ordered `π̃` flux probes and their mod-2 sum recover `χ_ω(g, h)` for every `h ∈ K`,
for any cohomologous representative `f` of `F g`. -/
theorem chi_from_ordered_probes (g : G) (f : Co) (hf : same f (F g)) :
    chi g zero = 0 ∧
    chi g (axis false) = probe f (axis false) ∧
    chi g (axis true) = probe f (axis true) ∧
    chi g (true, true) = diagProbe f := by
  rw [probe_invariant hf (axis false), probe_invariant hf (axis true), diagProbe_invariant hf]
  obtain ⟨g1, g2⟩ := g
  cases g1 <;> cases g2 <;> decide

/-- Although the direct diagonal probe `probe f (true, true)` vanishes on `F g`, the quaternion
commutator of `toQ (s, g)` against the diagonal lift `toQ (t, (true, true))` is recovered by the
mirror-invariant sum `diagProbe f` of the two ordered probes. -/
theorem diagonal_commutator_from_sum (g : G) (f : Co) (hf : same f (F g)) (s t : Bool) :
    probe (F g) (true, true) = 0 ∧
    mul (toQ (s, g)) (toQ (t, (true, true))) =
      mul (toQ (diagProbe f == 1, zero)) (mul (toQ (t, (true, true))) (toQ (s, g))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g1, g2⟩ := g; cases g1 <;> cases g2 <;> decide
  · have hdiag := (chi_from_ordered_probes g f hf).2.2.2
    rw [← hdiag]
    exact chi_reorders g (true, true) s t

/-! ## 2. Odd swap conjugation in `Gt` on the quaternion lifts and probes -/

/-- Every odd swap element `u ∈ Gt` (`u.val ≥ 16`, projecting to the odd mirror coset of `D₈`)
conjugates any cone lift `coneGt s g` to `coneGt s' (sw g)` for a unique central sign `s'`. -/
theorem odd_conj_cone_lift (u : Gt) (hu : u.val ≥ 16) :
    (toD u).2 = true ∧
      ∀ s : Bool, ∀ g : G, ∃ s' : Bool, tconj u (coneGt s g) = coneGt s' (sw g) := by
  refine ⟨?_, fun s g => ?_⟩
  · revert u hu; decide +kernel
  · obtain ⟨g1, g2⟩ := g
    revert u hu s g1 g2
    decide +kernel

/-- On the three nontrivial Klein reflections, every odd swap element `u ∈ Gt` exchanges the two
axis lifts `{±toQ(X)} ↔ {±toQ(Z)}` and preserves the diagonal lift pair `{±toQ(XZ)}`. -/
theorem odd_conj_swaps_axes_fixes_XZ :
    ∀ u : Gt, u.val ≥ 16 → ∀ s : Bool,
      (∃ s' : Bool, tconj u (coneGt s (axis false)) = coneGt s' (axis true)) ∧
      (∃ s' : Bool, tconj u (coneGt s (axis true)) = coneGt s' (axis false)) ∧
      (∃ s' : Bool, tconj u (coneGt s (true, true)) = coneGt s' (true, true)) := by
  decide +kernel

/-- Applying the mirror `sw` to the flux `g` exchanges the two ordered probe readings, commutes
with `decode`, and fixes the diagonal-commutator sum `diagProbe`. -/
theorem mirror_swaps_probes (g : G) (f : Co) (hf : same f (F g)) (b : Bool) :
    probe (F (sw g)) (axis b) = probe f (axis (!b)) ∧
    decode (F (sw g)) = sw (decode f) ∧
    diagProbe (F (sw g)) = diagProbe f := by
  have hp0 := probe_invariant hf (true, false)
  have hp1 := probe_invariant hf (false, true)
  have hpb := probe_invariant hf (axis (!b))
  have hd := diagProbe_invariant hf
  unfold decode
  rw [hp0, hp1, hpb, hd]
  obtain ⟨g1, g2⟩ := g
  cases g1 <;> cases g2 <;> cases b <;> decide

/-- The Tambara–Yamagami / quaternion-commutator bicharacter `χ_ω` is mirror-invariant. -/
theorem chi_mirror_invariant (g h : G) : chi (sw g) (sw h) = chi g h := by
  obtain ⟨g1, g2⟩ := g
  obtain ⟨h1, h2⟩ := h
  cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> decide

/-! ## 3. Self-fusion `D □ D = V_[e] ⊞ V_[Z]` from condensing `H = ⟨X⟩` -/

/-- Two Klein elements `g, h` lie in the same `⟨X⟩` double coset of `C(D₈, ⟨X⟩, π̃, 0)` iff their
cone lifts have the same quaternion commutator sign against `toQ(X)` (`axis false`). -/
theorem cosetX_iff_probe (g h : G) :
    (Hset.any fun h1 => Hset.any fun h2 =>
      ObeliskV6.Bridges.MirrorExtension.mul
        (ObeliskV6.Bridges.MirrorExtension.mul h1 (iota g)) h2 == iota h) =
    (probe (F g) (axis false) == probe (F h) (axis false)) := by
  obtain ⟨g1, g2⟩ := g
  obtain ⟨h1, h2⟩ := h
  cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> decide

/-- `[zero, axis true]` maps onto `[one, iota Z] = d8X.conjH mirror` and is a complete transversal
of the `⟨X⟩`-commutator quotient, with `X`-probe bits `0` (commuting) and `1` (anticommuting). -/
theorem ty_fusion_transversal_by_probe :
    ([zero, axis true].map iota = [one, iota (false, true)]) ∧
    d8X.conjH mirror = [one, iota (false, true)] ∧
    probe (F zero) (axis false) = 0 ∧
    probe (F (axis true)) (axis false) = 1 ∧
    ∀ g : G, ∃ c : Bool,
      probe (F g) (axis false) = probe (F (if c then axis true else zero)) (axis false) ∧
      ∀ c' : Bool,
        probe (F g) (axis false) = probe (F (if c' then axis true else zero)) (axis false) →
        c' = c := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro g
  obtain ⟨g1, g2⟩ := g
  cases g1 <;> cases g2 <;> decide

/-- **Joining `MirrorTwoCategory.mirror_ty_fusion` to `ConeFluxProbes`:** under Décoppet–Yu
Prop. 5.3.7, `D □ D` has support `[zero, axis true].map iota` (`V_[e] ⊞ V_[Z]`), whose two
channels are separated on the cone by whether `toQ` commutes (`0`, `[e]`) or anticommutes
(`1`, `[Z]`) with the condensed boundary lift `toQ(X)`. -/
theorem mirror_defect_fusion_reads_X_commutator (fusionIs : List D → Prop)
    (hDY : TYDefectFusion d8X fusionIs) :
    fusionIs ([zero, axis true].map iota) ∧
    (∀ s t : Bool,
      mul (toQ (s, zero)) (toQ (t, axis false)) =
        mul (toQ (t, axis false)) (toQ (s, zero))) ∧
    (∀ s t : Bool,
      mul (toQ (s, axis true)) (toQ (t, axis false)) =
        mul (toQ (true, zero)) (mul (toQ (t, axis false)) (toQ (s, axis true)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hDY mirror (by decide) rfl
    have e : d8X.conjH mirror = [zero, axis true].map iota := by decide
    rwa [e] at h
  · intro s t; cases s <;> cases t <;> decide
  · intro s t; cases s <;> cases t <;> decide

end ObeliskV6.Bridges.MirrorConeDefect
