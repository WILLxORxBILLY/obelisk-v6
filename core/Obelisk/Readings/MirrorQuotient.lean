import Obelisk.Readings.Obstructions

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/MirrorQuotient.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds signed site-transfer lists and linear test functionals inherited from `Readings.Obstructions`: factorization through swap-partner orbits. -/

/-!
# Linear readings on mirror orbits

A finite state lists signed amounts at sites. A transfer subtracts an amount at one
site and adds it at another. Forgetting which partner held the amount identifies sites
in the same mirror orbit. The factorization below is through that orbit, which still
retains the whole pair of depths. Pooling individual endpoints forgets more.
-/
namespace Obelisk

open Lean.Grind

/-- Test a finite state with one coefficient per site. -/
def siteReading {H α : Type} [CommRing α] (test : H → α) (s : State H α) : α :=
  s.foldr (fun e acc => e.2 * test e.1 + acc) 0

/-- Add the two signed entries for a transfer from `p` to `q`. -/
def transfer {H α : Type} [CommRing α] (p q : H) (a : α) (s : State H α) : State H α :=
  (p, -a) :: (q, a) :: s

/-- The contribution of an edge is its amount times the change in the test across the edge. -/
theorem siteReading_transfer {H α : Type} [CommRing α] (test : H → α) (p q : H)
    (a : α) (s : State H α) :
    siteReading test (transfer p q a s) = a * (test q - test p) + siteReading test s := by
  simp only [siteReading, transfer, List.foldr]; grind

section Mirror
variable {H α : Type} [CommRing α] [LE α] [Meridional2D H α]

/-- The orbit quotient identifying each site with its mirror partner. -/
def MirrorOrbit (H : Type) {α : Type} [CommRing α] [LE α] [Meridional2D H α] :=
  Quot (fun p q : H => q = Meridional2D.partner p)

/-- Forget the choice of a side while retaining the mirror orbit of the site. -/
def mirrorOrbit (p : H) : MirrorOrbit H := Quot.mk _ p

/-- A linear reading ignores all transfers along the mirror exactly when its coefficient
is a function on mirror orbits. A unit transfer on an empty background tests necessity. -/
theorem mirror_transfer_iff_factors (test : H → α) :
    (∀ (p : H) (a : α) (s : State H α),
      siteReading test (transfer p (Meridional2D.partner p) a s) = siteReading test s) ↔
    ∃ f : MirrorOrbit H → α, ∀ p, test p = f (mirrorOrbit p) := by
  constructor
  · intro h
    have hinv (p : H) : test (Meridional2D.partner p) = test p := by
      have he := h p 1 []
      rw [siteReading_transfer] at he
      grind
    exact ⟨Quot.lift test (fun p q (h : q = Meridional2D.partner p) => h ▸ (hinv p).symm),
      fun _ => rfl⟩
  · rintro ⟨f, hf⟩ p a s
    have hp : mirrorOrbit p = mirrorOrbit (Meridional2D.partner p) := Quot.sound rfl
    rw [siteReading_transfer, hf p, hf (Meridional2D.partner p), hp]
    grind

/-- A symmetric joint test can be evaluated directly on an orbit. -/
def orbitPairTest (test : α → α → α) (hs : ∀ x y, test x y = test y x) : MirrorOrbit H → α :=
  Quot.lift (fun p : H => test (PairSpace.depthX p) (PairSpace.depthY p)) (by
    intro p q h
    change q = Meridional2D.partner p at h
    subst q
    have ⟨hx, hy⟩ := Meridional2D.partner_swaps_depths (α := α) p
    rw [hx, hy, hs])

end Mirror
end Obelisk
