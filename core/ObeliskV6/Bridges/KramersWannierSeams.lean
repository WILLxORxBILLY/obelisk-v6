import Obelisk.Readings.IntervalCochains
import ObeliskV6.Fusion.KramersWannier

/-!
# Join: the prefix transform is Kramers–Wannier on the seams

Lean core only. Joins `Obelisk.Readings.IntervalCochains` (one-bit cochains on the boundary's
intervals) to `ObeliskV6.Fusion.KramersWannier` (the lattice duality defect `D`).

**The transform.** Bits `X 0, X 1, …` on the seams between neighbouring cut points. The prefix
`Z j = X 0 ⊕ … ⊕ X (j − 1)` lives on the cut points (`Z 0 = 0`). Then:
* `seam_is_coboundary`: `X i = Z i ⊕ Z (i + 1)`: the seam bits are the coboundary of the prefix.
* `interval_endpoints`: the `xor` of the seams over an interval `[a, b)` is `Z a ⊕ Z b`. A
  relation spread over a whole interval is a relation between its two endpoints.
* `interval_field_flat`: so the interval field `U a b = ⊕_{a ≤ i < b} X i` has every triangle
  `xor` zero, and it is the coboundary `IntervalCochains.bit_flat_iff_coboundary` promises, with
  potential `Z`.
* `prefix_injective`, `seam_of_prefix`: the prefix determines the seams and conversely: the map is
  a bijection, with inverse the coboundary.

**The defect.** `KramersWannier.D(s', s) = (−1)^{Σ_j s'_j (s_j ⊕ s_{j+1})}` pairs `s'` with the
coboundary of `s`. `intertwine_three`, `intertwine_four`: `X_j D = D Z_j Z_{j+1}` on the periodic
chains of 3 and 4 sites, for every site `j`: the defect carries the seam flip `X_j` on one side to
the domain-wall reading `Z_j Z_{j+1}` on the other. Strings in one description are endpoint pairs
in the other.

**Source.** v2 `2031/interval-acquisition.md` (17 Nov 2026): `Z_j = ∏_{i ≤ j} X_i`,
`∏_{i=a}^{b} X_i = Z_{a−1} Z_b`, read there as the Kramers–Wannier / domain-wall map.
-/
namespace ObeliskV6.Bridges.KramersWannierSeams

open ObeliskV6.Fusion.KramersWannier

/-- The prefix: `Z j = X 0 ⊕ … ⊕ X (j − 1)`. -/
def Z (X : Nat → Bool) : Nat → Bool
  | 0 => false
  | j + 1 => Z X j ^^ X j

/-- The interval field: `U a b = ⊕_{a ≤ i < b} X i` (empty when `b ≤ a`). -/
def U (X : Nat → Bool) (a b : Nat) : Bool := Z X a ^^ Z X b

theorem seam_is_coboundary (X : Nat → Bool) (i : Nat) : X i = (Z X i ^^ Z X (i + 1)) := by
  show X i = (Z X i ^^ (Z X i ^^ X i))
  cases Z X i <;> cases X i <;> rfl

/-- `xor` of the seams from `a` up to `a + m`. -/
def seamXor (X : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => false
  | m + 1 => seamXor X a m ^^ X (a + m)

theorem interval_endpoints (X : Nat → Bool) (a : Nat) :
    ∀ m, seamXor X a m = (Z X a ^^ Z X (a + m))
  | 0 => by cases Z X a <;> rfl
  | m + 1 => by
      show (seamXor X a m ^^ X (a + m)) = (Z X a ^^ (Z X (a + m) ^^ X (a + m)))
      rw [interval_endpoints X a m]
      cases Z X a <;> cases Z X (a + m) <;> cases X (a + m) <;> rfl

theorem interval_field_flat (X : Nat → Bool) (n : Nat) :
    ∀ i j k, i < n → j < n → k < n → (U X i j ^^ U X j k ^^ U X k i) = false := by
  intro i j k _ _ _
  unfold U
  cases Z X i <;> cases Z X j <;> cases Z X k <;> rfl

/-- Through `IntervalCochains`: the interval field is a one-bit coboundary on the cut points. -/
theorem interval_field_coboundary (X : Nat → Bool) (n : Nat) :
    ∃ v : Nat → Bool, ∀ i j, i < n → j < n → U X i j = (v i ^^ v j) :=
  (Obelisk.IntervalCochains.bit_flat_iff_coboundary n (U X)).mp (interval_field_flat X n)

/-- The prefix determines the seams. -/
theorem seam_of_prefix (X Y : Nat → Bool) (h : ∀ j, Z X j = Z Y j) : ∀ i, X i = Y i := by
  intro i
  rw [seam_is_coboundary X i, seam_is_coboundary Y i, h i, h (i + 1)]

theorem prefix_injective (X Y : Nat → Bool) (h : Z X = Z Y) : X = Y :=
  funext (seam_of_prefix X Y (fun j => by rw [h]))

/-- Every function on the cut points with `W 0 = false` is a prefix: of its own coboundary. -/
theorem prefix_surjective (W : Nat → Bool) (h0 : W 0 = false) :
    ∀ j, Z (fun i => W i ^^ W (i + 1)) j = W j
  | 0 => h0.symm ▸ rfl
  | j + 1 => by
      show (Z _ j ^^ (W j ^^ W (j + 1))) = W (j + 1)
      rw [prefix_surjective W h0 j]
      cases W j <;> cases W (j + 1) <;> rfl

/-! ## The defect on the periodic chain -/

/-- `X_j`: flip bit `j`. -/
def Xop (j s' s : Nat) : Int := if s' = s ^^^ 2 ^ j then 1 else 0

/-- `Z_j Z_{j+1}`: the sign of the domain wall between sites `j` and `j + 1` (mod `N`). -/
def ZZop (N j s' s : Nat) : Int :=
  if s' = s then (if (bit s j + bit s ((j + 1) % N)) % 2 = 0 then 1 else -1) else 0

/-- `X_j D = D Z_j Z_{j+1}` for every site of the 3-site chain. -/
theorem intertwine_three :
    (List.range 3).all (fun j => allEq 8 (mul 8 (Xop j) (D 3)) (mul 8 (D 3) (ZZop 3 j))) = true := by
  decide +kernel

/-- `X_j D = D Z_j Z_{j+1}` for every site of the 4-site chain. -/
theorem intertwine_four :
    (List.range 4).all (fun j => allEq 16 (mul 16 (Xop j) (D 4)) (mul 16 (D 4) (ZZop 4 j))) = true := by
  decide +kernel

end ObeliskV6.Bridges.KramersWannierSeams
