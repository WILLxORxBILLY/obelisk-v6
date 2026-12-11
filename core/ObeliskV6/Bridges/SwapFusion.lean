import ObeliskV6.Bridges.SwapExtension
import ObeliskV6.Cited.DijkgraafWitten

/-!
# Join: the support of the swap defect's fusion, and its image in the mirror

Lean core only. `Bridges.SwapExtension` gives `Gt = (Q₈ × ⟨nappe⟩) ⋊ ⟨s⟩` and
`H = ⟨i⟩ × ⟨nappe⟩`. There is one double coset `H \ Gt₋ / H`, and `H ∩ sHs⁻¹ = N = ⟨−1, nappe⟩`.
By the structural statement quoted in `Cited.FusionExtensions` (from the proof of Décoppet–Yu's
Prop. 5.3.4), the odd sector of `C(Gt, H, Ω, ψ)` is `Mod(Vect^ξ_N)`.

**The support of `D □ D`.** The even part decomposes over `H \ G₊ / H`. `H` has index 2 in `G₊`,
so this is `G₊ / H = {H, jH}` (`even_cosets`). Odd times odd covers both cosets (`odd_odd_even`).
The labels `[f]`, for `f ∈ sHs⁻¹`, are exactly `H` and `jH` (`support_is_conj`).

**The image in the mirror** (`support_to_mirror`). Modulo `N` the coset `H` goes to `⟨X⟩` (the class
`[e]`) and `jH` goes to `Z⟨X⟩` (the class `[Z]`). So the support of the swap defect's `D □ D` maps
bijectively onto the support `[e], [Z]` of `MirrorTwoCategory`'s `D □ D = V_[e] ⊞ V_[Z]`.

**The odd sector is larger than `2Vect`** (`odd_sector_simples`, under Ostrik, `Cited.DijkgraafWitten`).
At `ξ = 0`, every subgroup `L` of `N` labels an indecomposable module category of `Vect_N`. `N` has
five subgroups (`N_subgroups`), so the odd sector has at least five simple objects, against one in
the Tambara–Yamagami case. The swap defect is non-invertible with a larger odd sector, and `N` is the
kernel that collapses it to the mirror.

Derivation, not formalized: the Klein subgroup carries two classes `ψ ∈ H²((ℤ/2)²; U(1)) = ℤ/2`. So
at `ξ = 0` the odd sector has exactly six simple objects.

Not stated: the multiplicities in `D □ D`. The 2-categorical fusion of the simples of
`Mod(Vect^ξ_N)` has no verified source here.
-/
namespace ObeliskV6.Bridges.SwapFusion

open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Bridges.SwapExtension

/-- The even elements of `Gt`. -/
def evens : List Gt := (List.finRange 32).filter fun u => u.val < 16

/-- The coset of `H` containing `u`: `0` for `H`, `1` for `jH`. -/
def coset (u : Gt) : Nat := if inH u then 0 else 1

/-- `H` has index 2 in `G₊`: the even elements fall into the two cosets `H` and `jH`. -/
theorem even_cosets : (evens.filter fun u => coset u == 0).length = 8 ∧
    (evens.filter fun u => coset u == 1).length = 8 ∧
    ∀ u ∈ evens, ∀ v ∈ evens, coset (tmul u v) = (coset u + coset v) % 2 := by
  decide +kernel

/-- Odd times odd covers both even cosets. -/
theorem odd_odd_even : ∀ c : Fin 2, ∃ u ∈ odds, ∃ v ∈ odds, (tmul u v).val < 16 ∧
    coset (tmul u v) = c.val := by
  decide +kernel

/-- The labels `[f]`, `f ∈ sHs⁻¹`, are exactly the two cosets. -/
theorem support_is_conj : ((Hl.map (tconj s)).map coset).eraseDups = [0, 1] := by decide +kernel

open ObeliskV6.Bridges in
/-- Modulo `N`: `H ↦ [e]`, `jH ↦ [Z]`, the support of the mirror's `D □ D`. -/
theorem support_to_mirror : ∀ u ∈ evens,
    (coset u = 0 ↔ MirrorTwoCategory.Hset.contains (toD u) = true) ∧
    (coset u = 1 ↔ MirrorTwoCategory.Hset.contains
      (MirrorExtension.mul (MirrorExtension.iota (false, true)) (toD u)) = true) := by
  decide +kernel

/-! ## The odd sector -/

/-- `N = ⟨−1, nappe⟩ ≅ (ℤ/2)²` as `Fin 4`, with product `xor`. -/
abbrev NG := Fin 4

def nmul (a b : NG) : NG := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- `N` inside `G₊`: `0, 1, 2, 3 ↦ 1, −1, nappe, −nappe`. -/
def ιN (a : NG) : G := ⟨[0, 4, 8, 12].getD a.val 0 % 16, Nat.mod_lt _ (by decide)⟩

theorem ιN_hom : (∀ a b : NG, ιN (nmul a b) = gmul (ιN a) (ιN b)) ∧
    ∀ g : G, (g.val % 8 = 0 || g.val % 8 = 4) = true → ∃ a : NG, ιN a = g := by
  decide

/-- Subsets of `N` as bitmasks. -/
def memN (m : Fin 16) (a : NG) : Bool := m.val.testBit a.val

def subN (m : Fin 16) : Bool :=
  memN m 0 && (List.finRange 4).all fun a => (List.finRange 4).all fun b =>
    !(memN m a && memN m b) || memN m (nmul a b)

/-- `N` has exactly five subgroups. -/
theorem N_subgroups : ((List.finRange 16).filter subN).length = 5 := by decide

/-- **At `ξ = 0`, under Ostrik, each of the five subgroups of `N` labels an indecomposable module
category of `Vect_N`: the odd sector `Mod(Vect_N)` has at least five simple objects.** -/
theorem odd_sector_simples (hasModule : (NG → Bool) → Prop)
    (hO : ObeliskV6.Cited.DijkgraafWitten.ModuleCategories (by decide) nmul
      (fun _ _ _ => 0) hasModule) :
    ∀ m : Fin 16, ObeliskV6.Cited.DijkgraafWitten.IsSubgroup (by decide) nmul (memN m) →
      hasModule (memN m) :=
  fun m hs => (hO _ hs).mpr ⟨fun _ _ => 0, fun _ _ _ _ _ _ => ⟨0, by grind⟩⟩

end ObeliskV6.Bridges.SwapFusion
