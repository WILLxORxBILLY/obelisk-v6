import ObeliskV6.Bridges.OmegaExtension
import ObeliskV6.Bridges.QuaternionPartitionFunction

/-!
# Join: the partition function of the theory extended by the swap

Lean core only. Builds on `Bridges.OmegaExtension` (the 4-cocycle `Ω` on
`Gt = (Q₈ × ⟨nappe⟩) ⋊ ⟨s⟩`, order `32`, restricting to `ω` on the even part `G₊ = Q₈ × ⟨nappe⟩`)
and `Bridges.QuaternionPartitionFunction` (the same sum for `G₊`).

**The number** (`partition_Gt`): with `16 · Z` replaced by `32 · Z`, the Dijkgraaf–Witten partition
function of `S¹ × S³/Q₈` is `52` untwisted (`1664 / 32`) and `19` with `Ω` (`608 / 32`). There are `208`
homomorphisms `Q₈ → Gt` (`homsT_length`), and `96` of them reach the swap sector (`homsT_odd`). The
holonomy along `S¹` ranges over all of the centralizer, odd elements included. This is the first
number attached to the full symmetry, the swap that carries the mirror's non-invertible defect included.

**Ω is one extension, and the value does not move** (`partition_coset_000` here; the other seven
extensions in `Bridges.SwapPartitionCosetsA` and `Bridges.SwapPartitionCosetsB`, one `decide +kernel`
each, so that each file checks in a few minutes). Two extensions of `ω`
differ by a class that restricts to `0` on `G₊`. Cups with the swap parity `σ` restrict to `0` there
as cochains. On the pairs `(ρ, g)` of `S¹ × S³/Q₈` the classes `σ ∪ u ∪ v ∪ w`
(`u, v, w ∈ {σ, a, x + y}`), `σ ∪ c̄` and `c̄ ∪ σ` span three directions. They are represented by
`σ ∪ σ ∪ σ ∪ a`, `σ ∪ a ∪ a ∪ a` and `σ ∪ c̄` (`research/abelian-blind-twist/swap_coset.py`). For all
`8` extensions `Ω + Σ εᵢ kᵢ`, `Z = 19`. This span need not be the whole kernel of restriction
`H⁴(Gt) → H⁴(G₊)`, which is not computed here.

**The swap makes `Ω` visible to abelian probes** (research script, by holonomy class). The classes
with even abelian image of order `4` die (`6 → 0`), because their centralizers contain odd elements.
`Ω` is not blind on abelian subgroups that meet the swap sector. The classes with image `Q₈` die as
for `ω` (`12 → 0`, forced by the restriction to `G₊`).

The reading is the one in `QuaternionPartitionFunction`: the sum is Dijkgraaf–Witten's `Z`, with the
identifications of `π₁` and of the fundamental class.
-/
namespace ObeliskV6.Bridges.SwapPartition

open ObeliskV6.Bridges.QuaternionClass (Q cyc)
open ObeliskV6.Bridges.SwapExtension (Gt tmul)
open ObeliskV6.Bridges.OmegaExtension (Omega cbar toΓ ta)

/-- The map `Q₈ → Gt` with `i ↦ A`, `j ↦ B`. -/
def extT (A B : Gt) (q : Q) : Gt :=
  let k := tmul A B
  let m := tmul A A
  match q.val with
  | 0 => 0 | 1 => A | 2 => B | 3 => k
  | 4 => m | 5 => tmul m A | 6 => tmul m B | _ => tmul m k

def isHomT (p : Gt × Gt) : Bool :=
  (List.finRange 8).all fun g => (List.finRange 8).all fun h =>
    extT p.1 p.2 (QuaternionClass.mul g h) == tmul (extT p.1 p.2 g) (extT p.1 p.2 h)

/-- All homomorphisms `Q₈ → Gt`. -/
def homsT : List (Gt × Gt) :=
  ((List.finRange 32).flatMap fun a => (List.finRange 32).map fun b => (a, b)).filter isHomT

/-- The swap parity. -/
def sig (u : Gt) : Nat := u.val / 16


/-- The shuffle `[g] × ρ_*(cyc)` in `Gt`. -/
def crossT (g : Gt) (c : List (Int × Gt × Gt × Gt)) : List (Int × Gt × Gt × Gt × Gt) :=
  c.flatMap fun s =>
    [(s.1, g, s.2.1, s.2.2.1, s.2.2.2), (-s.1, s.2.1, g, s.2.2.1, s.2.2.2),
     (s.1, s.2.1, s.2.2.1, g, s.2.2.2), (-s.1, s.2.1, s.2.2.1, s.2.2.2, g)]

def pushT (p : Gt × Gt) : List (Int × Gt × Gt × Gt) :=
  cyc.map fun t => (t.1, extT p.1 p.2 t.2.1, extT p.1 p.2 t.2.2.1, extT p.1 p.2 t.2.2.2)

/-- The parity of the pairing of a `ℤ/2` 4-cochain with a 4-chain. -/
def par (w : Gt → Gt → Gt → Gt → Nat) (c : List (Int × Gt × Gt × Gt × Gt)) : Int :=
  (c.map fun t => t.1 * (w t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 : Int)).sum % 2

def centT (p : Gt × Gt) : List Gt :=
  (List.finRange 32).filter fun g => tmul g p.1 == tmul p.1 g && tmul g p.2 == tmul p.2 g

/-- The part of `32 · Z_w` coming from the homomorphisms in `l`. -/
def zSum (w : Gt → Gt → Gt → Gt → Nat) (l : List (Gt × Gt)) : Int :=
  (l.map fun p => ((centT p).map fun g =>
    if par w (crossT g (pushT p)) = 0 then (1 : Int) else -1).sum).sum

/-- `32 · Z_w(S¹ × S³/Q₈)` for `Gt`. -/
def thirtytwoZ (w : Gt → Gt → Gt → Gt → Nat) : Int := zSum w homsT

theorem zSum_append (w : Gt → Gt → Gt → Gt → Nat) (l l' : List (Gt × Gt)) :
    zSum w (l ++ l') = zSum w l + zSum w l' := by
  simp only [zSum, List.map_append, List.sum_append]

/-- Homomorphisms `0` to `25` of `homsT`, as `(ρ i, ρ j)`. -/
def homs0 : List (Gt × Gt) :=
  [(0, 0), (0, 4), (0, 8), (0, 12), (0, 16), (0, 19), (0, 20), (0, 23), (0, 24),
   (0, 27), (0, 28), (0, 31), (1, 2), (1, 3), (1, 6), (1, 7), (1, 10), (1, 11),
   (1, 14), (1, 15), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11)]

/-- Homomorphisms `26` to `51` of `homsT`, as `(ρ i, ρ j)`. -/
def homs1 : List (Gt × Gt) :=
  [(2, 13), (2, 15), (3, 1), (3, 2), (3, 5), (3, 6), (3, 9), (3, 10), (3, 13),
   (3, 14), (4, 0), (4, 4), (4, 8), (4, 12), (4, 16), (4, 19), (4, 20), (4, 23),
   (4, 24), (4, 27), (4, 28), (4, 31), (5, 2), (5, 3), (5, 6), (5, 7)]

/-- Homomorphisms `52` to `77` of `homsT`, as `(ρ i, ρ j)`. -/
def homs2 : List (Gt × Gt) :=
  [(5, 10), (5, 11), (5, 14), (5, 15), (6, 1), (6, 3), (6, 5), (6, 7), (6, 9),
   (6, 11), (6, 13), (6, 15), (7, 1), (7, 2), (7, 5), (7, 6), (7, 9), (7, 10),
   (7, 13), (7, 14), (8, 0), (8, 4), (8, 8), (8, 12), (8, 16), (8, 19)]

/-- Homomorphisms `78` to `103` of `homsT`, as `(ρ i, ρ j)`. -/
def homs3 : List (Gt × Gt) :=
  [(8, 20), (8, 23), (8, 24), (8, 27), (8, 28), (8, 31), (9, 2), (9, 3), (9, 6),
   (9, 7), (9, 10), (9, 11), (9, 14), (9, 15), (10, 1), (10, 3), (10, 5), (10, 7),
   (10, 9), (10, 11), (10, 13), (10, 15), (11, 1), (11, 2), (11, 5), (11, 6)]

/-- Homomorphisms `104` to `129` of `homsT`, as `(ρ i, ρ j)`. -/
def homs4 : List (Gt × Gt) :=
  [(11, 9), (11, 10), (11, 13), (11, 14), (12, 0), (12, 4), (12, 8), (12, 12), (12, 16),
   (12, 19), (12, 20), (12, 23), (12, 24), (12, 27), (12, 28), (12, 31), (13, 2), (13, 3),
   (13, 6), (13, 7), (13, 10), (13, 11), (13, 14), (13, 15), (14, 1), (14, 3)]

/-- Homomorphisms `130` to `155` of `homsT`, as `(ρ i, ρ j)`. -/
def homs5 : List (Gt × Gt) :=
  [(14, 5), (14, 7), (14, 9), (14, 11), (14, 13), (14, 15), (15, 1), (15, 2), (15, 5),
   (15, 6), (15, 9), (15, 10), (15, 13), (15, 14), (16, 0), (16, 4), (16, 8), (16, 12),
   (16, 16), (16, 20), (16, 24), (16, 28), (19, 0), (19, 4), (19, 8), (19, 12)]

/-- Homomorphisms `156` to `181` of `homsT`, as `(ρ i, ρ j)`. -/
def homs6 : List (Gt × Gt) :=
  [(19, 19), (19, 23), (19, 27), (19, 31), (20, 0), (20, 4), (20, 8), (20, 12), (20, 16),
   (20, 20), (20, 24), (20, 28), (23, 0), (23, 4), (23, 8), (23, 12), (23, 19), (23, 23),
   (23, 27), (23, 31), (24, 0), (24, 4), (24, 8), (24, 12), (24, 16), (24, 20)]

/-- Homomorphisms `182` to `207` of `homsT`, as `(ρ i, ρ j)`. -/
def homs7 : List (Gt × Gt) :=
  [(24, 24), (24, 28), (27, 0), (27, 4), (27, 8), (27, 12), (27, 19), (27, 23), (27, 27),
   (27, 31), (28, 0), (28, 4), (28, 8), (28, 12), (28, 16), (28, 20), (28, 24), (28, 28),
   (31, 0), (31, 4), (31, 8), (31, 12), (31, 19), (31, 23), (31, 27), (31, 31)]

/-- The `208` homomorphisms, in eight blocks of `26`: each `decide +kernel` below runs on one block,
so that no single check holds the whole sum in memory. -/
theorem homsT_eq :
    homsT = homs0 ++ homs1 ++ homs2 ++ homs3 ++ homs4 ++ homs5 ++ homs6 ++ homs7 := by
  decide +kernel

theorem homsT_length : homsT.length = 208 := by rw [homsT_eq]; rfl

/-- Homomorphisms whose image meets the swap sector. -/
theorem homsT_odd : (homsT.filter fun p => sig p.1 == 1 || sig p.2 == 1).length = 96 := by
  rw [homsT_eq]; decide

theorem thirtytwoZ_split (w : Gt → Gt → Gt → Gt → Nat) :
    thirtytwoZ w = zSum w homs0 + zSum w homs1 + zSum w homs2 + zSum w homs3 +
      zSum w homs4 + zSum w homs5 + zSum w homs6 + zSum w homs7 := by
  simp only [thirtytwoZ, homsT_eq, zSum_append]

theorem untwisted_0 : zSum (fun _ _ _ _ => 0) homs0 = 248 := by decide +kernel
theorem untwisted_1 : zSum (fun _ _ _ _ => 0) homs1 = 248 := by decide +kernel
theorem untwisted_2 : zSum (fun _ _ _ _ => 0) homs2 = 224 := by decide +kernel
theorem untwisted_3 : zSum (fun _ _ _ _ => 0) homs3 = 128 := by decide +kernel
theorem untwisted_4 : zSum (fun _ _ _ _ => 0) homs4 = 248 := by decide +kernel
theorem untwisted_5 : zSum (fun _ _ _ _ => 0) homs5 = 152 := by decide +kernel
theorem untwisted_6 : zSum (fun _ _ _ _ => 0) homs6 = 208 := by decide +kernel
theorem untwisted_7 : zSum (fun _ _ _ _ => 0) homs7 = 208 := by decide +kernel
theorem omega_0 : zSum Omega homs0 = 192 := by decide +kernel
theorem omega_1 : zSum Omega homs1 = 96 := by decide +kernel
theorem omega_2 : zSum Omega homs2 = 64 := by decide +kernel
theorem omega_3 : zSum Omega homs3 = 0 := by decide +kernel
theorem omega_4 : zSum Omega homs4 = 64 := by decide +kernel
theorem omega_5 : zSum Omega homs5 = 48 := by decide +kernel
theorem omega_6 : zSum Omega homs6 = 88 := by decide +kernel
theorem omega_7 : zSum Omega homs7 = 56 := by decide +kernel

/-- **`Z(S¹ × S³/Q₈)` for the swap-extended theory: `52` untwisted, `19` with `Ω`.** -/
theorem partition_Gt : thirtytwoZ (fun _ _ _ _ => 0) = 1664 ∧ thirtytwoZ Omega = 608 := by
  constructor <;> rw [thirtytwoZ_split]
  · rw [untwisted_0, untwisted_1, untwisted_2, untwisted_3,
      untwisted_4, untwisted_5, untwisted_6, untwisted_7]; rfl
  · rw [omega_0, omega_1, omega_2, omega_3,
      omega_4, omega_5, omega_6, omega_7]; rfl

/-- The three kernel directions detected on `S¹ × S³/Q₈`. -/
def k1 (p q r z : Gt) : Nat := sig p * sig q * sig r * ta z
def k2 (p q r z : Gt) : Nat := sig p * ta q * ta r * ta z
def k3 (p q r z : Gt) : Nat := sig p * cbar (toΓ q) (toΓ r) (toΓ z)

/-- `Ω + ε₁ k₁ + ε₂ k₂ + ε₃ k₃`. -/
def OmegaPlus (e1 e2 e3 : Nat) (p q r z : Gt) : Nat :=
  Omega p q r z + e1 * k1 p q r z + e2 * k2 p q r z + e3 * k3 p q r z

/-- Each `kᵢ` vanishes on the even part `G₊` (as a cochain). -/
theorem k_vanish_even : ∀ p q r z : Gt, sig p = 0 → sig q = 0 → sig r = 0 → sig z = 0 →
    k1 p q r z = 0 ∧ k2 p q r z = 0 ∧ k3 p q r z = 0 := by
  intro p q r z hp _ _ _
  simp [k1, k2, k3, hp]

/-- The extension `Ω + 0` is `Ω` itself, so its value is `partition_Gt`'s. -/
theorem partition_coset_000 : thirtytwoZ (OmegaPlus 0 0 0) = 608 := by
  have h : OmegaPlus 0 0 0 = Omega := by
    funext p q r z
    simp only [OmegaPlus, Nat.zero_mul, Nat.add_zero]
  rw [h]
  exact partition_Gt.2

end ObeliskV6.Bridges.SwapPartition
