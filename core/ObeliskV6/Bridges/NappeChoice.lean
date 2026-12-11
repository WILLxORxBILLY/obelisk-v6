import ObeliskV6.Bridges.ConeSign
import ObeliskV6.Bridges.QuaternionDomainWall

/-!
# Join: the nappe is its own factor, and identifying it with `−1` is a different theory

Lean core only. The nappe is the map `M ↦ −M` on the four coordinates `(m₁, m₂, δ₁, δ₂)`
(`QuaternionDomainWall.nappe`). `F` and `c` are the cone's two reflections on those coordinates.
The spin lift of that pair is `Q₈` (`ConeSign.quaternion_lift`), whose central `−1` covers the
identity rotation. This module separates the two readings of the nappe.

**It is its own factor.** `F²`, `c²` and the nappe squared are the identity, the nappe commutes
with both, and on the test vector `(1,1,1,1)` the eight maps `nappe^e ∘ F^a ∘ c^b` are eight
different vectors. So the nappe is not one of `id, F, c, Fc`, and
`⟨F, c, nappe⟩ ≅ ⟨F, c⟩ × ⟨nappe⟩`. The spin `−1` is the blade `(−1, 0)`, mask `0`, which covers
the identity; the nappe moves the test vector, so it is not that blade.

**Identifying it with `Q₈`'s own `−1` is a different theory.** In `G = Q₈ × ℤ/2` the nappe
generator `t` and `Q₈`'s `−1` are distinct central involutions (three of them, with their
product). The class `ω = (x ∪ x ∪ y ∪ a)/2` pairs to `−3/2` on `(S³/Q₈) × S¹` when the circle
is `t`. The same cycle with the circle taken to be `Q₈`'s `−1` has `a = 0` on every term, so
the pairing is `0`. The quotient that forces `t = −1` is `Q₈`.

**Scope.** This module compares `G = Q₈ × ⟨nappe⟩` against the quotient `G = Q₈` that identifies
the nappe `t` with `Q₈`'s central `−1`; it does not classify other central extensions (such as
`Q₈ ∘ C₄`).
-/
namespace ObeliskV6.Bridges.NappeChoice

open ObeliskV6.Bridges.QuaternionClass
open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Bridges.QuaternionDomainWall
open ObeliskV6.Bridges.ConeSign

abbrev V := Int × Int × Int × Int

def v0 : V := (1, 1, 1, 1)

theorem squares (v : V) :
    actF (actF v) = v ∧ actC (actC v) = v ∧ nappe (nappe v) = v := by
  simp [actF, actC, nappe]

theorem commutes (v : V) :
    nappe (actF v) = actF (nappe v) ∧ nappe (actC v) = actC (nappe v) := by
  simp [actF, actC, nappe]

/-- The eight maps `nappe^e ∘ F^a ∘ c^b` send `(1,1,1,1)` to eight different vectors, and the
four with `e = 0` are the Klein group. The nappe is the one that flips the first coordinate. -/
theorem eight_distinct :
    v0 = (1, 1, 1, 1) ∧
    actF v0 = (1, 1, -1, -1) ∧
    actC v0 = (1, -1, 1, -1) ∧
    actF (actC v0) = (1, -1, -1, 1) ∧
    nappe v0 = (-1, -1, -1, -1) ∧
    nappe (actF v0) = (-1, -1, 1, 1) ∧
    nappe (actC v0) = (-1, 1, -1, 1) ∧
    nappe (actF (actC v0)) = (-1, 1, 1, -1) := by
  decide

/-- **The nappe is its own factor of the linear group.** It squares to the identity, commutes
with `F` and `c`, and it is not `id`, `F`, `c` or `Fc`. -/
theorem nappe_is_factor (v : V) :
    nappe (nappe v) = v ∧ nappe (actF v) = actF (nappe v) ∧ nappe (actC v) = actC (nappe v) ∧
      nappe v0 ≠ v0 ∧ nappe v0 ≠ actF v0 ∧ nappe v0 ≠ actC v0 ∧
      nappe v0 ≠ actF (actC v0) := by
  refine ⟨(squares v).2.2, (commutes v).1, (commutes v).2, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [eight_distinct]
    decide

/-- The spin `−1` covers the identity rotation. The nappe does not. -/
theorem spin_minus_covers_identity :
    bmul Fhat Fhat = (-1, 0) ∧ nappe v0 ≠ v0 := by
  refine ⟨quaternion_lift.1, ?_⟩
  simp only [eight_distinct]
  decide

/-! ## The two circles -/

/-- `Q₈`'s own `−1`, the element `4` in `4s + u`. -/
def qMinus : Q := ⟨4, by decide⟩

/-- That element, read in `G = Q₈ × ℤ/2` at nappe bit `0`. -/
def gMinus : G := ι qMinus

theorem aa_iota (q : Q) : aa (ι q) = 0 := by
  simp only [aa, ι]
  omega

theorem aa_gMinus : aa gMinus = 0 := aa_iota qMinus

/-- The shuffle of a 3-chain of `Q₈` with the circle `[z]`. -/
def crossAt (z : G) (c : List (Int × Q × Q × Q)) : List (Int × G × G × G × G) :=
  c.flatMap fun s =>
    let g := ι s.2.1
    let h := ι s.2.2.1
    let k := ι s.2.2.2
    [(-s.1, z, g, h, k), (s.1, g, z, h, k), (-s.1, g, h, z, k), (s.1, g, h, k, z)]

theorem aa_crossAt {z : G} (hz : aa z = 0) {c : List (Int × Q × Q × Q)}
    {t : Int × G × G × G × G} (ht : t ∈ crossAt z c) : aa t.2.2.2.2 = 0 := by
  simp only [crossAt, List.mem_flatMap] at ht
  obtain ⟨s, _, hs⟩ := ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simpa using aa_iota s.2.2.2
  · simpa using aa_iota s.2.2.2
  · simpa using aa_iota s.2.2.2
  · simpa using hz

theorem om_of_aa_zero {l : G} (hl : aa l = 0) (g h k : G) : om g h k l = 0 := by
  simp [om, hl]

theorem int_mul_zero_div (n : Int) : (n : Rat) * (((0 : Nat) : Rat) / 2) = 0 := by
  grind

theorem pair4_of_om_zero {c : List (Int × G × G × G × G)}
    (h : ∀ t ∈ c, om t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = 0) :
    pair4 (half4 om) c = 0 := by
  induction c with
  | nil => simp [pair4]
  | cons t c ih =>
    simp only [pair4, List.map_cons, List.sum_cons, half4]
    rw [h t (List.mem_cons_self ..), int_mul_zero_div]
    have ih' : pair4 (half4 om) c = 0 := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [pair4, half4] at ih'
    grind

/-- **Around `Q₈`'s `−1`, `ω` pairs to `0`.** Every term has nappe bit `0`, so `ω = β ∪ a` vanishes. -/
theorem minus_circle_pairs :
    pair4 (half4 om) (crossAt gMinus cyc) = 0 := by
  refine pair4_of_om_zero ?_
  intro t ht
  exact om_of_aa_zero (aa_crossAt aa_gMinus ht) _ _ _

/-- **The two readings are different theories.** Around the nappe, `ω` pairs to `−3/2`. Around
`Q₈`'s `−1`, the same cycle pairs to `0`. -/
theorem theories_differ :
    pair4 (half4 om) C4 = -3 / 2 ∧ pair4 (half4 om) (crossAt gMinus cyc) = 0 :=
  ⟨C4_pairing, minus_circle_pairs⟩

/-! ## Forcing `t = −1` quotients onto `Q₈` -/

/-- Send `(q, a)` to `q · (−1)^a`. This is the quotient by `t · (−1)`. -/
def collapse (g : G) : Q :=
  mul (if aa g = 1 then qMinus else 0) (pq g)

theorem collapse_hom : ∀ g h : G, collapse (gmul g h) = mul (collapse g) (collapse h) := by
  decide

theorem collapse_nappe : collapse tt = qMinus := by decide

theorem collapse_minus : collapse gMinus = qMinus := by decide

/-- `t · (−1)` is a nontrivial element of the kernel, so the quotient identifies them. -/
theorem collapse_kernel :
    collapse (gmul tt gMinus) = 0 ∧ gmul tt gMinus ≠ 0 := by
  decide

theorem collapse_surjective : ∀ q : Q, ∃ g : G, collapse g = q := by
  decide

/-- **Three nontrivial central involutions:** `−1`, the nappe `t`, and their product. -/
def centralInvolutions : List G :=
  (List.finRange 16).filter fun g =>
    gmul g g == 0 && (List.finRange 16).all fun h => gmul g h == gmul h g

theorem three_central_involutions : centralInvolutions = [0, 4, 8, 12] := by
  decide

end ObeliskV6.Bridges.NappeChoice
