import ObeliskV6.Bridges.MirrorTwoCategory
import ObeliskV6.Bridges.SwapTwist

/-!
# Join: one computation of the odd sector, for the mirror and for the swap

Lean core only. `Cited.FusionExtensions` quotes Décoppet–Yu's group-theoretical fusion 2-categories
`C(G, H, π, ψ)` and the data structure `TYGroupData` (a group `G` with a grading `G → ℤ/2`, a
subgroup `H`, a 4-cochain `π`). Two lanes compute with that structure in different ways:
`Bridges.MirrorTwoCategory` fills it for `D₈` with `H = ⟨X⟩` and checks Prop. 5.3.4's conditions,
while `Bridges.SwapExtension`, `SwapFusion` and `SwapTwist` build `Gt = (Q₈ × ⟨nappe⟩) ⋊ ⟨s⟩` by hand
and compute `H ∩ sHs⁻¹` and the twist `ξ` in their own terms. Here both are one datum type with one
computation.

**The odd-sector data, defined once.** For `T : TYGroupData α` and an odd `g`:
* `meet T g = H ∩ gHg⁻¹` (in the order of `H`). In the derivation quoted in `SwapExtension`, the
  odd sector over the double coset of `g` is `Mod(Vect^{ξ_g}_{meet T g})`.
* `twist T Ω ψ g`: the slant of a 4-cochain `Ω` along `g`,
  `Ω(g, a, b, c) + Ω(a, g, b, c) + Ω(a, b, g, c) + Ω(a, b, c, g)`, plus the correction
  `ψ(a, b, c) + ψ(g a g⁻¹, g b g⁻¹, g c g⁻¹)` from a trivialization `ψ` of `Ω` on `H`.

**The general step** (`conditions_meet`, `meet_obstructs`). Décoppet–Yu's Prop. 5.3.4 conditions
(`TYGroupData.conditions`) force `meet T g = [1]` for every odd `g`: a Tambara–Yamagami defect
has a trivial meet, so its odd sector is `Mod(Vect) = 2Vect`, one simple object. Conversely a
nontrivial meet at one odd element rules the conditions out.

**The instances.**
* The mirror (`mirror_meet`): `d8X` satisfies the conditions, so its meet is trivial at every odd
  element, read off the general step with no new computation.
* The swap (`swapT`): the same structure on `Gt`, with `H = ⟨i⟩ × ⟨nappe⟩`, grading by `s` and
  `π = Ω` of `Bridges.OmegaExtension`.
  * `swap_meet`: `meet swapT s = N = ⟨−1, nappe⟩`, the four elements `1, −1, n, −n`;
    `swap_meet_four`: the meet has four elements at every odd element.
  * `swap_not_ty`: so `swapT.conditions = false`, by the general step. This is the conclusion of
    `SwapExtension.ty_route_closed` reached through the meet.
  * `swap_twist`: `SwapTwist.xi` is `twist swapT Ω ψ s` on `N`, mod 2, for both extensions
    (`k = 0, 1`). The twist of `SwapTwist` is the general twist at `g = s`.
  * `meet_to_mirror`: the quotient `Gt → D₈` (`SwapExtension.toD`) sends the meet to `1`, and
    sends `s` to the mirror, whose meet is `[1]`. So `N` is exactly what the quotient forgets.

So the mirror's TY defect (one simple object, `meet = 1`) and the swap defect (three simple objects
under Ostrik, `meet = (ℤ/2)²` with a nonzero twist, `SwapTwist.odd_sector_three`) are two values of
one computation. The next datum is new data for `TYGroupData`, not a new hand-built group.
-/

namespace ObeliskV6.Bridges.OddSector

open ObeliskV6.Cited.FusionExtensions

/-! ## The odd-sector data, defined once -/

section General

variable {α : Type} [BEq α] (T : TYGroupData α)

/-- `H ∩ gHg⁻¹`, in the order of `H`. -/
def meet (g : α) : List α := T.Hl.filter fun h => (T.conjH g).contains h

/-- The slant of `Ω` along `g` plus `ψ + g*ψ`. -/
def twist (Ω : α → α → α → α → Nat) (ψ : α → α → α → Nat) (g : α) (a b c : α) : Nat :=
  Ω g a b c + Ω a g b c + Ω a b g c + Ω a b c g + ψ a b c + ψ (T.conj g a) (T.conj g b) (T.conj g c)

/-- **The conditions force a trivial meet.** -/
theorem conditions_meet [LawfulBEq α] (h : T.conditions = true) (g : α) (hg : g ∈ T.odds) :
    meet T g = [T.one] := by
  simp only [TYGroupData.conditions, Bool.and_eq_true, List.all_eq_true] at h
  have := (h.1.2 g hg)
  exact beq_iff_eq.1 this.1.1

/-- **A nontrivial meet rules the conditions out.** -/
theorem meet_obstructs [LawfulBEq α] (g : α) (hg : g ∈ T.odds) (hm : meet T g ≠ [T.one]) :
    T.conditions = false := by
  cases hc : T.conditions
  · rfl
  · exact absurd (conditions_meet T hc g hg) hm

end General

/-! ## The mirror -/

open ObeliskV6.Bridges.MirrorExtension (D mirror) in
/-- The mirror's meet is trivial at every odd element. -/
theorem mirror_meet (g : D) (hg : g ∈ MirrorTwoCategory.d8X.odds) :
    meet MirrorTwoCategory.d8X g = [MirrorTwoCategory.d8X.one] :=
  conditions_meet _ MirrorTwoCategory.d8X_conditions g hg

/-! ## The swap -/

open ObeliskV6.Bridges.SwapExtension (Gt tmul tinv tone s inH toD)

/-- The swap datum: `Gt`, graded by `s`, `H = ⟨i⟩ × ⟨nappe⟩`, `π = Ω`. -/
def swapT : TYGroupData Gt :=
  ⟨List.finRange 32, tmul, tinv, tone, (fun u => decide (16 ≤ u.val)), inH,
    fun u v w z => (OmegaExtension.Omega u v w z : Int)⟩

theorem s_odd : s ∈ swapT.odds := by decide

/-- **`H ∩ sHs⁻¹ = ⟨−1, nappe⟩`.** -/
theorem swap_meet : (meet swapT s).map (·.val) = [0, 4, 8, 12] := by decide +kernel

/-- The meet has four elements at every odd element. -/
theorem swap_meet_four : swapT.odds.all (fun g => (meet swapT g).length == 4) = true := by
  decide +kernel

/-- **The swap datum fails Prop. 5.3.4, through its meet.** -/
theorem swap_not_ty : swapT.conditions = false :=
  meet_obstructs swapT s s_odd (by
    intro h
    have := congrArg (List.map (·.val)) h
    rw [swap_meet] at this
    simp at this)

/-- **`SwapTwist.xi` is the general twist at `g = s`**, on `N`, mod 2, for both extensions. -/
theorem swap_twist : ∀ k : Fin 2, ∀ a b c : SwapTwist.NG,
    SwapTwist.xi k.val a b c =
      twist swapT (SwapTwist.Om k.val) SwapTwist.psi s
        (SwapTwist.ιt a) (SwapTwist.ιt b) (SwapTwist.ιt c) % 2 := by
  decide +kernel

/-- **The quotient forgets exactly the meet.** `Gt → D₈` sends the meet to `1` and `s` to the
mirror, whose own meet is `[1]`. -/
theorem meet_to_mirror :
    (meet swapT s).all (fun u => toD u == MirrorExtension.one) = true ∧
    toD s = MirrorExtension.mirror ∧
    meet MirrorTwoCategory.d8X MirrorExtension.mirror = [MirrorExtension.one] := by
  refine ⟨by decide +kernel, by decide, ?_⟩
  exact mirror_meet _ (by decide)

end ObeliskV6.Bridges.OddSector
