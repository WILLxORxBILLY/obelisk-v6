import ObeliskV6.Bridges.SelfDualHolonomy

/-!
# Join: which holonomy a cut should vary, and why loop size does not fix the area per crossing

Lean core only. The hand-off from the transport route (`Bridges.PortTransport`,
`Bridges.SelfDualHolonomy`, `Bridges.SignedCycleHolonomy`) to entanglement equilibrium
(`Analysis.Information.EntanglementEquilibrium`, `CutBits`).

**Which holonomy to vary.** The holonomies of loops of cells crossing a cut. Of these:
* stars carry nothing (`PortTransport.star_flat`);
* triangles carry a fixed quantum: `H² = −1` whatever the ports (`PortTransport.triangle_sq`), and
  on a fair triangle the loop phase is `±π/4` (`SignedCycleHolonomy.fair_triangle`);
* squares carry a continuous invariant, the cross-ratio `x = [a,b][c,d]/([a,d][b,c])` with
  `tr H = −(x + 1/x)` (`PortTransport.square_trace`), flat at the harmonic quadruple.
So the quantity a variation of a cut can change continuously is the cross-ratio of the squares
crossing it; the triangles contribute a fixed count of quarter turns.

**Whether loop size fixes the area per crossing: no, by itself.**
* `cross_scale`: the cross-ratio is unchanged when each of the four port vectors is rescaled
  (`[λa,μb][νc,ρd]·[a,d][b,c] = [a,b][c,d]·[λa,ρd][μb,νc]`): the square's curvature has degree `0`
  in every port.
* `hol_commutes_scale`: every holonomy commutes with the rescaling of a cell's forms,
  `g (k Q) g† = k (g Q g†)`: the holonomy is blind to the scale per cell `Ω` of `ConeField`.
* An area, by contrast, scales: `CutBits.cutArea_rescale` (`u ↦ c² u` multiplies the area by `c²`)
  and `ConeField.potential_unique` (the scale is fixed only up to one constant).
So every holonomy invariant is projective, and none can set the unit of area: the area per crossing
`u` (equivalently `η`, and the `2 log 2` Planck areas per crossing word of
`EntanglementEquilibrium`'s matching) is **not** fixed by the holonomy, whatever the loop size. The
holonomy fixes the curvature in conformal (scale-free) terms; the unit must come from a datum with a
scale: the trace normalisation of target (ii), or the `2π` of T3 through the first law. This closes
the route "loop size fixes the area per crossing", with the witness `cross_scale` and
`hol_commutes_scale` (recorded in `OPEN.md`).
-/
namespace ObeliskV6.Bridges.CutHolonomy

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Bridges.LorentzCone
open Obelisk.ExteriorField

/-- **The cross-ratio is unchanged by rescaling the ports.** -/
theorem cross_scale {α : Type} [Lean.Grind.CommRing α] (a b c d : Port α) (l m n r : α) :
    bracket ⟨l * a.u, l * a.v⟩ ⟨m * b.u, m * b.v⟩ * bracket ⟨n * c.u, n * c.v⟩ ⟨r * d.u, r * d.v⟩ *
        (bracket a d * bracket b c) =
      bracket a b * bracket c d *
        (bracket ⟨l * a.u, l * a.v⟩ ⟨r * d.u, r * d.v⟩ * bracket ⟨m * b.u, m * b.v⟩ ⟨n * c.u, n * c.v⟩) := by
  simp only [bracket]; grind

/-- **Every holonomy commutes with the rescaling of a cell's forms.** -/
theorem hol_commutes_scale (g Q : MC) (k : Rat) :
    lorentz g (smulM (rq k) Q) = smulM (rq k) (lorentz g Q) := by
  obtain ⟨a, b, c, d⟩ := g; obtain ⟨p, q, s, t⟩ := Q
  simp only [lorentz, dagger, smulM, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end ObeliskV6.Bridges.CutHolonomy
