import ObeliskV6.Bridges.QuaternionFourClass
import ObeliskV6.Bridges.MirrorTwoCategory

/-!
# Join: the swap of the two fields extends the boundary 2-category, and lifts the mirror defect

Lean core only. `C = 2Vect^ω_{G₊}` with `G₊ = Q₈ × ⟨nappe⟩` is `Bridges.BoundaryTwoCategory`'s
datum, with `ω` from `Bridges.QuaternionFourClass`. The `D₈` mirror is `Bridges.MirrorTwoCategory`:
the Klein datum `K` with the swap `X ↔ Z` and the gauged `⟨X⟩`, which carries a Tambara–Yamagami
defect `D` with `D □ D = V_[e] ⊞ V_[Z]`.

**1. The TY route over `G₊` is closed** (`ty_route_closed`). Décoppet–Yu's Prop. 5.3.4 asks for a
subgroup `H` such that `H` and `gHg⁻¹` (`g` odd) factor `G₊` exactly. Then
`|H|² = |G₊| = 16`. But every subgroup of order 4 contains `(−1, 0)` (`order4_contains`):
* every element squares to `1` or to `−1` (`squares`);
* the elements that square to `1` are `±1` and `±nappe`, which is only four elements.
So two subgroups of order 4 always meet in `(−1, 0)`, and no defect over `G₊` has odd sector
`2Vect`. Witness: `(−1, 0)`.

**2. The swap.** `σ` exchanges `i ↔ j` on `Q₈` (so `k ↦ −k`) and fixes the nappe.
* `sigma_aut`: it is an automorphism of order 2.
* `sigma_outer`: it is not conjugation by any element of `G₊`.
* `sigma_covers_swap`: on the characters it is the field exchange `x ↔ y`, which is the swap
  `X ↔ Z` of `K`.
* `sigma_preserves_omega`: it preserves `ω`. `σ*ω + ω = δ(θ ∪ a)` mod 2, with `θ` explicit,
  `δθ = σ*(x x y) + x x y` on `Q₈`. So `σ*ω ≡ ω` in `ℚ/ℤ`.
The extension group is `Gt = G₊ ⋊ ⟨s⟩` of order 32, with `s` acting by `σ` (`Gt_group`).

**3. The odd sector lifts the mirror.** Take `H = ⟨i⟩ × ⟨nappe⟩`.
* `one_double_coset`: `H \ Gt₋ / H` is a single double coset.
* `conj_H`: `sHs⁻¹ = ⟨j⟩ × ⟨nappe⟩`.
* `H_meet`: `H ∩ sHs⁻¹ = N = ⟨−1, nappe⟩`.
* `omega_trivial_on_H`: `ω` is trivial on `H`, because `H` is abelian. This is what makes the
  gauging consistent (`dψ = ω|_H`).
* `to_mirror`: the quotient `Gt → Gt/N = D₈` is a homomorphism, with kernel exactly `N`.
  * It sends `H` onto `⟨X⟩` and `s` to the mirror.
  * It sends `sHs⁻¹` onto `⟨Z⟩`, the support `[e, Z]` of the `D₈` fusion `D □ D`
    (`MirrorTwoCategory.mirror_ty_fusion`).
So `(Gt, H)` modulo `N` is `(D₈, ⟨X⟩)`. The mirror's non-invertible defect, with its fusion support,
is the image of the swap sector of `C`.

Derivation, not formalized: in the proof of Décoppet–Yu's Prop. 5.3.4 (quoted in
`Cited.FusionExtensions`), the odd sector of `C(Gt, H, ω, ψ)` is
`⊞_{[g] ∈ H\Gt₋/H} Mod(Vect^{ξ_g}_{H ∩ gHg⁻¹})`. With one double coset it is
`Mod(Vect^ξ_N)`, `N = (ℤ/2)²`. So the swap defect of `C` is non-invertible, and its odd sector is
larger than `2Vect` by `N`, the kernel that collapses it to the `D₈` mirror. That the extension
class `ω` extends from `G₊` to `Gt` is assumed; σ-invariance is the necessary condition proved
here.
-/
namespace ObeliskV6.Bridges.SwapExtension

open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Cited.PointedMorita

/-! ## 1. The TY route is closed -/

/-- `(−1, 0)`. -/
def m1 : G := 4

theorem squares : ∀ g : G, gmul g g = 0 ∨ gmul g g = m1 := by decide

/-- A subgroup of `G₊` given by a membership test. -/
def IsSub (H : G → Bool) : Prop := H 0 = true ∧ ∀ a b, H a = true → H b = true → H (gmul a b) = true

def count (H : G → Bool) : Nat := (List.finRange 16).countP fun g => H g

theorem count_le (H K : G → Bool) (h : ∀ g, H g = true → K g = true) : count H ≤ count K := by
  unfold count
  induction (List.finRange 16) with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have := h a
    cases hH : H a <;> cases hK : K a <;> simp_all <;> omega

/-- The elements squaring to `1` other than `(−1, 0)`: `1`, `nappe`, `−nappe`. -/
def K3 (g : G) : Bool := g.val = 0 || g.val = 8 || g.val = 12

theorem K3_count : count K3 = 3 := by decide

theorem sq_one_iff : ∀ g : G, gmul g g = 0 → g ≠ m1 → K3 g = true := by decide

/-- Every subgroup of order 4 contains `(−1, 0)`. -/
theorem order4_contains (H : G → Bool) (hH : IsSub H) (h4 : count H = 4) : H m1 = true := by
  by_cases hx : ∃ g, H g = true ∧ gmul g g = m1
  · obtain ⟨g, hg, hsq⟩ := hx
    rw [← hsq]; exact hH.2 g g hg hg
  · refine Classical.byContradiction fun hm => ?_
    have hsub : ∀ g, H g = true → K3 g = true := fun g hg => by
      rcases squares g with h | h
      · exact sq_one_iff g h (fun e => hm (e ▸ hg))
      · exact absurd ⟨g, hg, h⟩ hx
    have := count_le H K3 hsub
    rw [K3_count] at this
    omega

/-- **No exact factorization by subgroups of order 4**: two subgroups of order 4 always share
`(−1, 0)`. So Décoppet–Yu's Prop. 5.3.4 cannot hold over `G₊`. -/
theorem ty_route_closed (H H' : G → Bool) (hH : IsSub H) (hH' : IsSub H')
    (h4 : count H = 4) (h4' : count H' = 4) :
    ¬ ∀ g, H g = true → H' g = true → g = 0 := fun h =>
  absurd (h m1 (order4_contains H hH h4) (order4_contains H' hH' h4')) (by decide)

/-! ## 2. The swap -/

/-- `σ`: `i ↔ j`, `k ↦ −k`, on `Q₈`; the nappe fixed. -/
def sQ : List Nat := [0, 2, 1, 7, 4, 6, 5, 3]

def sigma (g : G) : G := ⟨8 * (g.val / 8) + sQ.getD (g.val % 8) 0 % 8, by omega⟩

theorem sigma_aut : (∀ g h : G, sigma (gmul g h) = gmul (sigma g) (sigma h)) ∧
    ∀ g : G, sigma (sigma g) = g := by
  decide

def ginv (g : G) : G := ((List.finRange 16).find? fun h => gmul g h = 0).getD 0

theorem sigma_outer : ∀ c : G, ∃ g : G, sigma g ≠ gmul (gmul c g) (ginv c) := by decide

/-- `σ` exchanges the two characters `x ↔ y`: the swap of the two fields. -/
theorem sigma_covers_swap : ∀ g : G,
    QuaternionClass.x (pq (sigma g)) = QuaternionClass.y (pq g) ∧
      QuaternionClass.y (pq (sigma g)) = QuaternionClass.x (pq g) ∧ aa (sigma g) = aa g := by
  decide

/-- `θ` on `Q₈`, with `δθ = σ*(x ∪ x ∪ y) + x ∪ x ∪ y` mod 2. -/
def θset : List (Nat × Nat) := [(1, 5), (1, 7), (2, 4), (2, 7), (3, 1), (3, 4), (4, 2), (4, 3), (4, 4), (4, 5), (5, 1), (5, 2), (5, 4), (5, 5), (6, 1), (6, 3), (6, 6), (6, 7), (7, 1), (7, 5), (7, 6), (7, 7)]

def θ (g h : G) : Nat := if θset.contains ((pq g).val, (pq h).val) then 1 else 0

/-- `σ*ω + ω` (mod 2). -/
def omMove (g h k l : G) : Nat := om (sigma g) (sigma h) (sigma k) (sigma l) + om g h k l

/-- `σ*ω + ω = δ(θ ∪ a)` mod 2. -/
theorem sigma_preserves_omega_mod2 :
    halfTriv gmul omMove univ (fun g h k => θ g h * aa k) = true := by
  decide +kernel

/-- `σ*ω ≡ ω` in `ℚ/ℤ`: `(σ*ω + ω)/2` is a coboundary. -/
theorem sigma_preserves_omega : TrivialOn gmul univ (half4 omMove) :=
  trivial_of_halfTriv gmul omMove univ univ _ (fun _ h => h) sigma_preserves_omega_mod2

/-! ## The extension `Gt = G₊ ⋊ ⟨s⟩` -/

abbrev Gt := Fin 32

def tmul (u v : Gt) : Gt :=
  let g : G := ⟨u.val % 16, by omega⟩
  let h : G := ⟨v.val % 16, by omega⟩
  let h' := if u.val / 16 = 1 then sigma h else h
  ⟨16 * ((u.val / 16 + v.val / 16) % 2) + (gmul g h').val, by
    have := (gmul g h').isLt; omega⟩

def tone : Gt := 0
def s : Gt := 16
def tinv (u : Gt) : Gt := ((List.finRange 32).find? fun v => tmul u v = tone).getD 0

theorem Gt_group : (∀ a b c : Gt, tmul (tmul a b) c = tmul a (tmul b c)) ∧
    (∀ a : Gt, tmul tone a = a ∧ tmul a tone = a ∧ tmul a (tinv a) = tone) := by
  decide +kernel

/-! ## 3. The odd sector lifts the mirror -/

/-- `H = ⟨i⟩ × ⟨nappe⟩`, inside `Gt`. -/
def inH (u : Gt) : Bool := u.val < 16 && Mi ⟨u.val % 16, by omega⟩

def tconj (g u : Gt) : Gt := tmul (tmul g u) (tinv g)

def Hl : List Gt := (List.finRange 32).filter inH
def odds : List Gt := (List.finRange 32).filter fun u => u.val ≥ 16

theorem one_double_coset : odds.all (fun g => odds.all fun g' => Hl.any fun h1 => Hl.any fun h2 =>
    tmul (tmul h1 g) h2 == g') = true := by
  decide +kernel

/-- `sHs⁻¹ = ⟨j⟩ × ⟨nappe⟩`. -/
theorem conj_H : ∀ u : Gt, inH u = true →
    (tconj s u).val < 16 ∧ Mj ⟨(tconj s u).val % 16, by omega⟩ = true := by
  decide

/-- `N = ⟨−1, nappe⟩`. -/
def inN (u : Gt) : Bool := u.val < 16 && (u.val % 8 = 0 || u.val % 8 = 4)

theorem H_meet : ∀ u : Gt, (inH u && Hl.any fun h => tconj s h == u) = inN u := by decide +kernel

/-- `ω` is trivial on `H`, which is abelian. -/
theorem omega_trivial_on_H : TrivialOn gmul Mi (half4 om) :=
  abelian_blind Mi (by decide)

/-! ### The quotient to `D₈` -/

open ObeliskV6.Bridges in
/-- `Gt → D₈`: `(g, ε) ↦ ((x g, y g), ε)`. -/
def toD (u : Gt) : MirrorExtension.D :=
  let q := pq ⟨u.val % 16, by omega⟩
  ((QuaternionClass.x q == 1, QuaternionClass.y q == 1), u.val / 16 == 1)

theorem to_mirror :
    (∀ u v : Gt, toD (tmul u v) = MirrorExtension.mul (toD u) (toD v)) ∧
    (∀ u : Gt, toD u = MirrorExtension.one ↔ inN u = true) ∧
    toD s = MirrorExtension.mirror ∧
    (Hl.map toD).eraseDups = MirrorTwoCategory.Hset ∧
    ((Hl.map (tconj s)).map toD).eraseDups = MirrorTwoCategory.d8X.conjH MirrorExtension.mirror := by
  decide +kernel

end ObeliskV6.Bridges.SwapExtension
