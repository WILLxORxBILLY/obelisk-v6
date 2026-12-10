import ObeliskV6.Fusion.Rings
import ObeliskV6.Cited.ZSMV

/-!
# The entropic order parameter from fusion data: Ising `(4, 4, 2)`, Rep(S₃) `(6, 6, 3/2)`, and
# constant exactly when every label is invertible

Lean core only. Rationals. A join of the fusion layer (`ObeliskV6.Fusion.Rings`, the shared fusion
rings) to information, through one cited fact: `ObeliskV6.Cited.ZSMV.Eq_4_4`, the counting form of
eq. (4.4) of JHEP06(2026)083. Every theorem that uses the cited fact takes it as a hypothesis.

In the sandwich, a vacuum `v_a` of the completely broken phase is labelled by a simple object `a`.
The conditional expectation `E` keeps only the part of an operator attached to the trivial bulk
line. The entropic order parameter `S(v_a | v_a ∘ E)` is the information the vacuum loses when the
lines across the slab are no longer observed; the paper gives `S = log(dim / d_a²)`. Here
`e a = exp S`, so `e a = dim / d_a²`.

Proved:
* `const_iff_all_one`: for any labels `0, …, size − 1` with positive squared sizes and the unit
  of size one, the values `e a` are all equal exactly when every label has `d² = 1`.
* `pointed_values`: if every label has `d² = 1` (an invertible symmetry), `e a = size` on every
  vacuum: `S = log |G|`.
* `ising_values`: for `Fusion.ising` (labels `1, η, N`) with squared sizes `isingDsq = (1, 1, 2)`
  (the sizes `Fusion.Ising.dsq` forced by the rules, `isingDsq_agrees`), `e = (4, 4, 2)`, i.e.
  `S = (log 4, log 4, log 2)`: eq. (4.18), derived from the shared ring.
* `repS3_values`: for `Fusion.repS3` (labels `1, sgn, std`) with `repS3Dsq = (1, 1, 4)` (the
  dimensions `1, 1, 2` respect the fusion rules, `repS3_dims_respect`), `e = (6, 6, 3/2)`: eq. (4.9).
* `ising_dsq_one_iff`, `repS3_dsq_one_iff`: in both rings `d_a² = 1` exactly when `a` is
  invertible (`Fusion.FusionRing.Invertible`); so `ising_const_iff_invertible`,
  `repS3_const_iff_invertible`: **the order parameter is the same on every vacuum exactly when every
  label is invertible.** The entropic order parameter detects non-invertibility.
-/
namespace ObeliskV6.Bridges.Information.EntropicOrder

open ObeliskV6.Cited.ZSMV ObeliskV6.Fusion

/-- `dim = Σ_{a < size} d_a²`. -/
def dim (size : Nat) (dsq : Nat → Nat) : Nat := ((List.range size).map dsq).sum

theorem le_dim (dsq : Nat → Nat) {size a : Nat} (ha : a < size) : dsq a ≤ dim size dsq := by
  unfold dim
  induction size with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h : a < m
    · have := ih h; omega
    · have : a = m := by omega
      subst this; omega

theorem dim_all_one (dsq : Nat → Nat) (size : Nat) (h : ∀ a, a < size → dsq a = 1) :
    dim size dsq = size := by
  unfold dim
  induction size with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (fun a ha => h a (by omega))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h m (by omega)]
    omega

/-- With the unit of size one, constant values `dim / d²` force every `d² = 1`, and conversely. -/
theorem const_iff_all_one (size : Nat) (hs : 0 < size) (dsq : Nat → Nat) (h1 : dsq 0 = 1)
    (hpos : ∀ a, a < size → 0 < dsq a) (e : Nat → Rat) (he : Eq_4_4 size dsq e) :
    (∀ a, a < size → e a = e 0) ↔ ∀ a, a < size → dsq a = 1 := by
  have htot : 0 < dim size dsq := by have := le_dim dsq hs; omega
  have hT : ((dim size dsq : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp htot
  constructor
  · intro h a ha
    have e1 := h a ha
    rw [he a ha, he 0 hs, h1] at e1
    have hx0 : ((dsq a : Nat) : Rat) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (hpos a ha))
    change ((dim size dsq : Nat) : Rat) / _ = ((dim size dsq : Nat) : Rat) / _ at e1
    have hq : ((dsq a : Nat) : Rat) = 1 := by grind
    exact_mod_cast hq
  · intro h a ha
    rw [he a ha, he 0 hs, h a ha, h1]

/-- An invertible (pointed) symmetry: every vacuum has `e = size` (`S = log |G|`). -/
theorem pointed_values (size : Nat) (dsq : Nat → Nat) (h : ∀ a, a < size → dsq a = 1)
    (e : Nat → Rat) (he : Eq_4_4 size dsq e) : ∀ a, a < size → e a = (size : Rat) := by
  intro a ha
  rw [he a ha, h a ha]
  change ((dim size dsq : Nat) : Rat) / ((1 : Nat) : Rat) = _
  rw [dim_all_one dsq size h]
  grind

/-! ## Ising -/

/-- Squared sizes of `Fusion.ising`: `d(1)² = d(η)² = 1`, `d(N)² = 2`. -/
def isingDsq : Nat → Nat
  | 2 => 2
  | _ => 1

/-- They are the sizes forced by the rules (`Fusion.Ising.dsq`), under `1, η, N ↦ 0, 1, 2`. -/
theorem isingDsq_agrees :
    isingDsq 0 = Ising.dsq .one ∧ isingDsq 1 = Ising.dsq .eta ∧ isingDsq 2 = Ising.dsq .N :=
  ⟨rfl, rfl, rfl⟩

/-- **Ising: `e = (4, 4, 2)`**, i.e. `S = (log 4, log 4, log 2)`. -/
theorem ising_values (e : Nat → Rat) (he : Eq_4_4 ising.size isingDsq e) :
    e 0 = 4 ∧ e 1 = 4 ∧ e 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [he 0 (by decide)]; show ((4 : Nat) : Rat) / ((1 : Nat) : Rat) = 4; grind
  · rw [he 1 (by decide)]; show ((4 : Nat) : Rat) / ((1 : Nat) : Rat) = 4; grind
  · rw [he 2 (by decide)]; show ((4 : Nat) : Rat) / ((2 : Nat) : Rat) = 2; grind

theorem ising_dsq_one_iff : ∀ a, a < ising.size → (isingDsq a = 1 ↔ ising.Invertible a) := by
  decide

theorem ising_const_iff_invertible (e : Nat → Rat) (he : Eq_4_4 ising.size isingDsq e) :
    (∀ a, a < ising.size → e a = e 0) ↔ ∀ a, a < ising.size → ising.Invertible a := by
  rw [const_iff_all_one ising.size (by decide) isingDsq rfl (fun a _ => by unfold isingDsq; split <;> omega) e he]
  exact ⟨fun h a ha => (ising_dsq_one_iff a ha).mp (h a ha),
    fun h a ha => (ising_dsq_one_iff a ha).mpr (h a ha)⟩

theorem ising_not_const (e : Nat → Rat) (he : Eq_4_4 ising.size isingDsq e) : e 2 ≠ e 0 := by
  rw [(ising_values e he).2.2, (ising_values e he).1]; grind

/-! ## Rep(S₃) -/

/-- Squared dimensions of `Fusion.repS3`: `1, 1, 4`. -/
def repS3Dsq : Nat → Nat
  | 2 => 4
  | _ => 1

/-- The dimensions `1, 1, 2` respect the fusion rules: `d_a d_b = Σ_c N_{ab}^c d_c`. -/
theorem repS3_dims_respect :
    ∀ a, a < 3 → ∀ b, b < 3 →
      (if a = 2 then 2 else 1) * (if b = 2 then 2 else 1) =
        sumTo (fun c => repS3.N a b c * (if c = 2 then 2 else 1)) 3 := by
  decide

/-- **Rep(S₃): `e = (6, 6, 3/2)`**, i.e. `S = (log 6, log 6, log 3/2)`. -/
theorem repS3_values (e : Nat → Rat) (he : Eq_4_4 repS3.size repS3Dsq e) :
    e 0 = 6 ∧ e 1 = 6 ∧ e 2 = 3 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [he 0 (by decide)]; show ((6 : Nat) : Rat) / ((1 : Nat) : Rat) = 6; grind
  · rw [he 1 (by decide)]; show ((6 : Nat) : Rat) / ((1 : Nat) : Rat) = 6; grind
  · rw [he 2 (by decide)]; show ((6 : Nat) : Rat) / ((4 : Nat) : Rat) = 3 / 2; grind

theorem repS3_dsq_one_iff : ∀ a, a < repS3.size → (repS3Dsq a = 1 ↔ repS3.Invertible a) := by
  decide

theorem repS3_const_iff_invertible (e : Nat → Rat) (he : Eq_4_4 repS3.size repS3Dsq e) :
    (∀ a, a < repS3.size → e a = e 0) ↔ ∀ a, a < repS3.size → repS3.Invertible a := by
  rw [const_iff_all_one repS3.size (by decide) repS3Dsq rfl (fun a _ => by unfold repS3Dsq; split <;> omega) e he]
  exact ⟨fun h a ha => (repS3_dsq_one_iff a ha).mp (h a ha),
    fun h a ha => (repS3_dsq_one_iff a ha).mpr (h a ha)⟩

end ObeliskV6.Bridges.Information.EntropicOrder
