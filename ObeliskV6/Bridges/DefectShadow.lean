import ObeliskV6.Fusion.KramersWannier
import ObeliskV6.Bridges.KramersWannierSeams
import ObeliskV6.Bridges.MirrorFusion
import Obelisk.Readings.Dynamics.Divisible

/-!
# Join: a non-invertible defect has an indivisible stochastic shadow

Lean core only. Joins the fusion side (`ObeliskV6.Fusion.KramersWannier`, the lattice
Kramers–Wannier defect `D` on periodic Ising chains of `N = 3, 4` sites) to the dynamics reading
(`Obelisk.Readings.Dynamics.Divisible`). The stated choice: the *stochastic shadow* of an operator
`V` is its entrywise squared modulus `|V|²` (Barandes's `Γ = |Θ|²`), normalised so each column sums
to one.

With `V = 2^{−N/2} D`:
* `|V|²` is the **uniform** table (every entry `2^{−N}`, `shadow_uniform_three/four`): one
  application of the defect leaves no single-time information.
* `V² = (1 + η) T` (`square_three/four`), so `½|V²|²` sends each state to the two states `T s` and
  `η T s` with chance `½` each; its columns differ (`shadowTwice_columns_differ_three/four`).
* Hence **no table at all**, stochastic or not, joins the shadow of `V` to the shadow of `V²`
  (`no_join_three`, `no_join_four`), and the two-step shadow process `1, |V|², ½|V²|²` is
  **indivisible** (`defect_shadow_indivisible_three/four`). Every one of its tables is stochastic.
* Contrast, the invertible symmetry `η`: its shadow is itself, `η · η = 1`, and the shadow process
  `1, η, 1` is joined at each step by the stochastic table `η` (`eta_shadow_divides_three/four`).

Built on the seams (`Bridges.KramersWannierSeams`) and the mirror (`Bridges.MirrorFusion`):
* **The shadow is blind to the seams.** The defect carries the seam flip `X_j` to the domain-wall
  reading `Z_j Z_{j+1}` (`intertwine_three/four`); the shadow of `X_j D` and of `D Z_j Z_{j+1}` is
  the same uniform table for every site `j` (`seam_shadow_blind_three/four`). Which seam was
  flipped is held only in the signs.
* **Non-invertible is not enough; the signs are.** The mirror `L` on the half-turn quotient is
  non-invertible too (`MirrorFusion.mirror_not_invertible`), but its entries are non-negative:
  `L/2` is a positive average of two branches, and `(L/2)² = (1 + T_{sx})/2` is that same average
  applied twice (`mirror_shadow_divisible`). So the mirror's process is divisible, joined at every
  step by its own one-step table, while the defect's signed process is not.

So exactly where the defect fails to be invertible (`D†D = 1 + η`, not `1`), its shadow is uniform
and its stochastic process cannot be divided at the defect: the information it keeps is in the lag,
not in the snapshot. This refines the earlier note that the shadow "carries no information": it
carries none at one time, and its indivisibility is where the defect's memory shows.
-/

namespace ObeliskV6.Bridges.DefectShadow

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.Dynamics
open ObeliskV6.Fusion.KramersWannier

/-! ## A finite checker for table equality -/

/-- Entrywise check of two tables on `n × n` readings. -/
def checkTEq (n : Nat) (A B : ChanceTable) : Bool :=
  (List.range n).all fun i => (List.range n).all fun k => A i k == B i k

theorem checkTEq_sound (n : Nat) (A B : ChanceTable) (h : checkTEq n A B = true) : TEq n A B := by
  intro i k hi hk
  unfold checkTEq at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h1
  exact beq_iff_eq.1 (h1 k (List.mem_range.2 hk))

/-! ## The shadows -/

/-- The shadow of `V = 2^{−N/2} D`: `|V|²`, entry `D² / 2^N`. -/
def shadow (N : Nat) : ChanceTable := fun i j => ((D N i j * D N i j : Int) : Rat) / (2 ^ N : Rat)

/-- The integer square `D · D` on `2^N` states. -/
def DD (N : Nat) (i j : Nat) : Int := mul (2 ^ N) (D N) (D N) i j

/-- The shadow of `V² = 2^{−N} D·D`, halved so its columns sum to one: `½ |V²|²`. -/
def shadowTwice (N : Nat) : ChanceTable :=
  fun i j => ((DD N i j : Rat) / (2 ^ N : Rat)) * ((DD N i j : Rat) / (2 ^ N : Rat)) / 2

/-- The two-step shadow process: identity, the shadow of `V`, the shadow of `V²`. -/
def shadowProcess (N : Nat) : Nat → ChanceTable
  | 0 => idT
  | 1 => shadow N
  | _ => shadowTwice N

/-- Every entry of `D` is `±1`. -/
theorem D_sq_three : ∀ i, i < 8 → ∀ j, j < 8 → D 3 i j * D 3 i j = 1 := by decide +kernel
theorem D_sq_four : ∀ i, i < 16 → ∀ j, j < 16 → D 4 i j * D 4 i j = 1 := by decide +kernel

theorem shadow_uniform_three (i j : Nat) (hi : i < 8) (hj : j < 8) : shadow 3 i j = 1 / 8 := by
  simp only [shadow, D_sq_three i hi j hj]; decide +kernel
theorem shadow_uniform_four (i j : Nat) (hi : i < 16) (hj : j < 16) : shadow 4 i j = 1 / 16 := by
  simp only [shadow, D_sq_four i hi j hj]; decide +kernel

private theorem uniform_stochastic (m : Nat) (A : ChanceTable) (c : Rat) (hc : 0 ≤ c)
    (hmc : (m : Rat) * c = 1) (h : ∀ i j, i < m → j < m → A i j = c) : Stochastic m A := by
  refine ⟨fun i j hi hj => by rw [h i j hi hj]; exact hc, fun j hj => ?_⟩
  rw [sumTo_const m _ c (fun i hi => h i j hi hj), hmc]

theorem shadow_stochastic_three : Stochastic 8 (shadow 3) :=
  uniform_stochastic 8 _ (1 / 8) (by decide +kernel) (by decide +kernel)
    (fun i j hi hj => shadow_uniform_three i j hi hj)
theorem shadow_stochastic_four : Stochastic 16 (shadow 4) :=
  uniform_stochastic 16 _ (1 / 16) (by decide +kernel) (by decide +kernel)
    (fun i j hi hj => shadow_uniform_four i j hi hj)

/-- `½|V²|²` is stochastic: entries `0` or `½`, two `½`s in each column. -/
theorem shadowTwice_stochastic_three : Stochastic 8 (shadowTwice 3) := by
  refine ⟨?_, ?_⟩
  · have h : ∀ i, i < 8 → ∀ j, j < 8 → 0 ≤ shadowTwice 3 i j := by decide +kernel
    exact fun i j hi hj => h i hi j hj
  · have h : ∀ j, j < 8 → sumTo 8 (fun i => shadowTwice 3 i j) = 1 := by decide +kernel
    exact h
theorem shadowTwice_stochastic_four : Stochastic 16 (shadowTwice 4) := by
  refine ⟨?_, ?_⟩
  · have h : ∀ i, i < 16 → ∀ j, j < 16 → 0 ≤ shadowTwice 4 i j := by decide +kernel
    exact fun i j hi hj => h i hi j hj
  · have h : ∀ j, j < 16 → sumTo 16 (fun i => shadowTwice 4 i j) = 1 := by decide +kernel
    exact h

/-- The two-step shadow has unequal columns: state `0` stays at `0` with chance `½`, state `1`
never reaches `0`. -/
theorem shadowTwice_columns_differ_three : shadowTwice 3 0 0 ≠ shadowTwice 3 0 1 := by
  decide +kernel
theorem shadowTwice_columns_differ_four : shadowTwice 4 0 0 ≠ shadowTwice 4 0 1 := by
  decide +kernel

/-- **No table at all joins the defect's shadow to the shadow of the defect twice** (`N = 3`). -/
theorem no_join_three : ¬ ∃ K, Joins 8 K (shadow 3) (shadowTwice 3) :=
  no_join_of_columns 8 _ _ 0 1 0 (by decide) (by decide) (by decide)
    (fun j hj => by rw [shadow_uniform_three j 0 hj (by decide),
      shadow_uniform_three j 1 hj (by decide)])
    shadowTwice_columns_differ_three

/-- **No table at all joins the defect's shadow to the shadow of the defect twice** (`N = 4`). -/
theorem no_join_four : ¬ ∃ K, Joins 16 K (shadow 4) (shadowTwice 4) :=
  no_join_of_columns 16 _ _ 0 1 0 (by decide) (by decide) (by decide)
    (fun j hj => by rw [shadow_uniform_four j 0 hj (by decide),
      shadow_uniform_four j 1 hj (by decide)])
    shadowTwice_columns_differ_four

/-- **The Kramers–Wannier defect's shadow process is indivisible** (`N = 3`). -/
theorem defect_shadow_indivisible_three : Indivisible 8 (shadowProcess 3) := by
  intro h
  obtain ⟨K, _, hK⟩ := h 1 2 (by decide)
  exact no_join_three ⟨K, hK⟩

/-- **The Kramers–Wannier defect's shadow process is indivisible** (`N = 4`). -/
theorem defect_shadow_indivisible_four : Indivisible 16 (shadowProcess 4) := by
  intro h
  obtain ⟨K, _, hK⟩ := h 1 2 (by decide)
  exact no_join_four ⟨K, hK⟩

/-! ## Contrast: the invertible symmetry `η` -/

/-- `η` as a table: its own shadow (entries `0` and `1`). -/
def etaT (N : Nat) : ChanceTable := fun i j => ((eta N i j : Int) : Rat)

theorem eta_squares_three : TEq 8 (tmul 8 (etaT 3) (etaT 3)) idT :=
  checkTEq_sound 8 _ _ (by decide +kernel)
theorem eta_squares_four : TEq 16 (tmul 16 (etaT 4) (etaT 4)) idT :=
  checkTEq_sound 16 _ _ (by decide +kernel)

theorem etaT_stochastic_three : Stochastic 8 (etaT 3) := by
  refine ⟨?_, ?_⟩
  · have h : ∀ i, i < 8 → ∀ j, j < 8 → 0 ≤ etaT 3 i j := by decide +kernel
    exact fun i j hi hj => h i hi j hj
  · have h : ∀ j, j < 8 → sumTo 8 (fun i => etaT 3 i j) = 1 := by decide +kernel
    exact h
theorem etaT_stochastic_four : Stochastic 16 (etaT 4) := by
  refine ⟨?_, ?_⟩
  · have h : ∀ i, i < 16 → ∀ j, j < 16 → 0 ≤ etaT 4 i j := by decide +kernel
    exact fun i j hi hj => h i hi j hj
  · have h : ∀ j, j < 16 → sumTo 16 (fun i => etaT 4 i j) = 1 := by decide +kernel
    exact h

/-- **The invertible symmetry's shadow divides**: `η` joins the shadow of `η` to that of `η² = 1`. -/
theorem eta_shadow_divides_three : DividesFrom 8 (etaT 3) idT :=
  ⟨etaT 3, etaT_stochastic_three, fun i k hi hk => (eta_squares_three i k hi hk).symm⟩
theorem eta_shadow_divides_four : DividesFrom 16 (etaT 4) idT :=
  ⟨etaT 4, etaT_stochastic_four, fun i k hi hk => (eta_squares_four i k hi hk).symm⟩

/-! ## On the seams: the shadow cannot tell which seam was flipped -/

open ObeliskV6.Bridges.KramersWannierSeams in
/-- Every entry of `X_j D` and of `D Z_j Z_{j+1}` is `±1` (3 sites, every `j`): both shadows are
the uniform table, the shadow of `D` itself. -/
theorem seam_shadow_blind_three :
    (List.range 3).all (fun j => (List.range 8).all fun i => (List.range 8).all fun k =>
      mul 8 (Xop j) (D 3) i k * mul 8 (Xop j) (D 3) i k == 1 &&
      mul 8 (D 3) (ZZop 3 j) i k * mul 8 (D 3) (ZZop 3 j) i k == 1) = true := by
  decide +kernel

open ObeliskV6.Bridges.KramersWannierSeams in
/-- The same on 4 sites. -/
theorem seam_shadow_blind_four :
    (List.range 4).all (fun j => (List.range 16).all fun i => (List.range 16).all fun k =>
      mul 16 (Xop j) (D 4) i k * mul 16 (Xop j) (D 4) i k == 1 &&
      mul 16 (D 4) (ZZop 4 j) i k * mul 16 (D 4) (ZZop 4 j) i k == 1) = true := by
  decide +kernel

/-! ## The mirror: non-invertible, positive, divisible -/

open Obelisk.MeridianSymmetry in
/-- **The mirror's shadow divides.** `L` keeps non-negative functions non-negative, sends a
constant `c` to `2c` (so `L/2` is an average), and `L (L f) = 2 (f + T_{sx} f)` on half-turn-even
`f`: the two-step average is the one-step average applied twice. -/
theorem mirror_shadow_divisible :
    (∀ f : Plane → Int, (∀ p, 0 ≤ f p) → ∀ p, 0 ≤ MirrorFusion.L f p) ∧
    (∀ (c : Int) (p : Plane), MirrorFusion.L (fun _ => c) p = 2 * c) ∧
    (∀ f : Plane → Int, MirrorFusion.HalfTurnEven f → ∀ p,
      MirrorFusion.L (MirrorFusion.L f) p = 2 * (f p + MirrorFusion.T sx f p)) := by
  refine ⟨fun f hf p => ?_, fun c p => ?_, fun f hf p => MirrorFusion.mirror_square f hf p⟩
  · unfold MirrorFusion.L
    have h1 := hf (act s1 p)
    have h2 := hf (act (s1.mul sy) p)
    omega
  · show c + c = 2 * c
    omega

end ObeliskV6.Bridges.DefectShadow
