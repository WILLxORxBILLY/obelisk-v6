import Obelisk.Readings.Obstructions

/-! **Carried into v6** from obelisk-v5 `Obelisk/MeridianSymmetry.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Linear maps of the signed meridian plane: the order-8 reflection group, its subgroups, cosets and normalizer. Adds linear reflections of the signed meridian plane and inherits the weight/metric declarations of `Readings.Obstructions`. Its words for cosets ("wall", "apex", "axial") are v5's labels. -/

/-!
# The square in the signed meridian

Eight linear symmetries of the signed meridian plane: swap the two coordinates, or not, and
give each output coordinate a sign. This is the reflection group of the square, order 8.

Two of those maps have both been called a half-turn.

* `sy` sends `(x, y)` to `(x, −y)`. On the meridian `v = 0`, with `y` the transverse
  coordinate and `x = 1 − h` the depth below `A`, this is `halfTurn` from
  `Obstructions.lean`. It is a reflection of the meridian and a half-turn about the axis
  in the solid.
* `c` sends `(x, y)` to `(−x, −y)`. This is the half-turn of the meridian plane itself.
  It is the center of the group.

`sy` generates a subgroup of order 2. That subgroup is not normal: reflection in the
diagonal conjugates it to `sx`, `(x, y) ↦ (−x, y)`, which continues the meridian through
the plane `h = 1` through `A`. The normalizer is the Klein group `{e, sx, sy, c}`. The center is
`{e, c}`.

The three double cosets of `⟨sy⟩` have sizes 2, 2 and 4. For the coset of the diagonal
reflection both indices equal 2: `|HgH| / |H|` and `|H| / |H ∩ gHg⁻¹|`. That common value
is the index the seat report calls a quantum dimension. The name is Ostrik's; the count
is what is proved here.

Source: seat 7 (`reviews/2026-12-05/seats/seat-07-report.md`), which states that `⟨sy⟩` is
not normal, that its normalizer is the Klein group and that the double cosets have sizes
2, 2 and 4, and names this count as a Lean target. This module proves those statements.

Scope: the group acts on the whole signed meridian plane through A. Only `e` and `sy` map
the declared body's signed meridian (`0 ≤ x ≤ 1`, `|y| ≤ 1`) to itself. `s1` is the mirror
Φ on the half `y ≥ 0`. The other five move part of the body above the plane `h = 1` through `A`, which the
body does not contain (decision 8).
-/

namespace Obelisk.MeridianSymmetry

open Obelisk

/-- A sign in the meridian representation. -/
inductive Sign where
  | pos
  | neg
deriving DecidableEq, Repr, BEq

namespace Sign

/-- Product of signs. `neg` is the nontrivial element. -/
def mul : Sign → Sign → Sign
  | pos, s => s
  | neg, pos => neg
  | neg, neg => pos

theorem mul_assoc (a b c : Sign) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_comm (a b : Sign) : a.mul b = b.mul a := by
  cases a <;> cases b <;> rfl

theorem mul_self (a : Sign) : a.mul a = pos := by
  cases a <;> rfl

theorem mul_pos (a : Sign) : a.mul pos = a := by
  cases a <;> rfl

theorem pos_mul (a : Sign) : pos.mul a = a := by
  rfl

end Sign

/-- One symmetry of the square: optionally swap the coordinates, then sign each output. -/
structure Sym where
  swap : Bool
  ex : Sign
  ey : Sign
deriving DecidableEq, Repr, BEq

/-- A point of the signed meridian, in the coordinates `(depth below A, transverse)`. -/
structure Plane where
  x : Int
  y : Int
deriving DecidableEq, Repr

def smul : Sign → Int → Int
  | .pos, n => n
  | .neg, n => -n

/-- Identity. -/
def e : Sym := ⟨false, .pos, .pos⟩

/-- Axial half-turn on the meridian: `(x, y) ↦ (x, −y)`. -/
def sy : Sym := ⟨false, .pos, .neg⟩

/-- Reflection through the plane `h = 1` through `A`: `(x, y) ↦ (−x, y)`. -/
def sx : Sym := ⟨false, .neg, .pos⟩

/-- Half-turn of the meridian plane: `(x, y) ↦ (−x, −y)`. The center. -/
def c : Sym := ⟨false, .neg, .neg⟩

/-- Reflection in the diagonal, the boundary `x = y`: `(x, y) ↦ (y, x)`. -/
def s1 : Sym := ⟨true, .pos, .pos⟩

/-- Quarter turn `(x, y) ↦ (−y, x)`. -/
def r : Sym := ⟨true, .neg, .pos⟩

/-- Three-quarter turn `(x, y) ↦ (y, −x)`. -/
def r3 : Sym := ⟨true, .pos, .neg⟩

/-- Reflection in the other diagonal: `(x, y) ↦ (−y, −x)`. -/
def s2 : Sym := ⟨true, .neg, .neg⟩

/-- The eight symmetries. -/
def elts : List Sym := [e, sy, sx, c, s1, r, r3, s2]

namespace Sym

/-- Apply the right factor first. -/
def mul (g h : Sym) : Sym where
  swap := g.swap != h.swap
  ex := g.ex.mul (if g.swap then h.ey else h.ex)
  ey := g.ey.mul (if g.swap then h.ex else h.ey)

/-- Inverse. Every non-swap element is an involution; a quarter turn inverts to the other. -/
def inv (g : Sym) : Sym where
  swap := g.swap
  ex := if g.swap then g.ey else g.ex
  ey := if g.swap then g.ex else g.ey

end Sym

/-- The representation on the meridian. -/
def act (g : Sym) (p : Plane) : Plane :=
  let a := if g.swap then p.y else p.x
  let b := if g.swap then p.x else p.y
  ⟨smul g.ex a, smul g.ey b⟩

theorem act_e (x y : Int) : act e ⟨x, y⟩ = ⟨x, y⟩ := rfl

theorem act_sy (x y : Int) : act sy ⟨x, y⟩ = ⟨x, -y⟩ := rfl

theorem act_sx (x y : Int) : act sx ⟨x, y⟩ = ⟨-x, y⟩ := rfl

theorem act_c (x y : Int) : act c ⟨x, y⟩ = ⟨-x, -y⟩ := rfl

theorem act_s1 (x y : Int) : act s1 ⟨x, y⟩ = ⟨y, x⟩ := rfl

theorem act_r (x y : Int) : act r ⟨x, y⟩ = ⟨-y, x⟩ := rfl

theorem act_r3 (x y : Int) : act r3 ⟨x, y⟩ = ⟨y, -x⟩ := rfl

theorem act_s2 (x y : Int) : act s2 ⟨x, y⟩ = ⟨-y, -x⟩ := rfl

theorem smul_mul (a b : Sign) (n : Int) : smul (a.mul b) n = smul a (smul b n) := by
  cases a <;> cases b <;> simp [smul, Sign.mul]

/-- Multiplication is composition of the meridian maps. -/
theorem act_mul (g h : Sym) (p : Plane) : act (g.mul h) p = act g (act h p) := by
  obtain ⟨sg, xg, yg⟩ := g
  obtain ⟨sh, xh, yh⟩ := h
  cases sg <;> cases sh <;> cases xg <;> cases yg <;> cases xh <;> cases yh <;>
    simp [act, Sym.mul, smul, Sign.mul, Int.neg_neg]

theorem mul_assoc (a b c : Sym) : (a.mul b).mul c = a.mul (b.mul c) := by
  obtain ⟨sa, xa, ya⟩ := a
  obtain ⟨sb, xb, yb⟩ := b
  obtain ⟨sc, xc, yc⟩ := c
  cases sa <;> cases sb <;> cases sc <;>
    cases xa <;> cases ya <;> cases xb <;> cases yb <;> cases xc <;> cases yc <;>
    rfl

theorem mul_one (g : Sym) : g.mul e = g := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> rfl

theorem one_mul (g : Sym) : e.mul g = g := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> rfl

theorem mul_inv (g : Sym) : g.mul g.inv = e := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> rfl

theorem inv_mul (g : Sym) : g.inv.mul g = e := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> rfl

/-- The point `(1, 2)` separates the eight maps. -/
def probe : Plane := ⟨1, 2⟩

def decode (p : Plane) : Sym where
  swap := p.x.natAbs == 2
  ex := if p.x < 0 then .neg else .pos
  ey := if p.y < 0 then .neg else .pos

theorem decode_probe (g : Sym) : decode (act g probe) = g := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> rfl

/-- Different symmetries move `(1, 2)` to different points, so there are eight of them. -/
theorem faithful (g h : Sym) (hact : act g probe = act h probe) : g = h := by
  have hg := decode_probe g
  have hh := decode_probe h
  rw [hact] at hg
  rw [← hh, hg]

theorem elts_complete (g : Sym) : g ∈ elts := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;>
    simp [elts, e, sy, sx, c, s1, r, r3, s2]

theorem elts_unique (g : Sym) : (elts.filter (· == g)).length = 1 := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> decide

/-- Membership in `⟨sy⟩ = {e, sy}`. -/
def inH (g : Sym) : Bool := !g.swap && (g.ex == .pos)

theorem inH_iff (g : Sym) : inH g = true ↔ g = e ∨ g = sy := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> decide

theorem h_closed (g h : Sym) (hg : inH g = true) (hh : inH h = true) : inH (g.mul h) = true := by
  obtain ⟨sg, exg, eyg⟩ := g
  obtain ⟨sh, exh, eyh⟩ := h
  cases sg <;> cases exg <;> cases eyg <;> cases sh <;> cases exh <;> cases eyh <;>
    simp [inH, Sym.mul, Sign.mul] at hg hh ⊢ <;>
    (try cases hg) <;> (try cases hh) <;> decide

theorem h_square (g : Sym) (hg : inH g = true) : g.mul g = e := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> simp [inH, Sym.mul, Sign.mul, e] at hg ⊢

/-- The diagonal reflection conjugates the axial half-turn to reflection through the plane
`h = 1` through `A`, which is outside `⟨sy⟩`. -/
theorem axial_subgroup_not_normal :
    inH sy = true ∧ sy.mul sy = e ∧ s1.mul s1 = e ∧
      (s1.mul sy).mul s1 = sx ∧ inH sx = false := by
  decide

theorem sy_s1_fail_to_commute : sy.mul s1 ≠ s1.mul sy := by
  decide

/-- `c` commutes with every symmetry, and it is the only nontrivial element that does. -/
theorem center_iff (g : Sym) : (∀ h : Sym, g.mul h = h.mul g) ↔ g = e ∨ g = c := by
  constructor
  · intro hcomm
    obtain ⟨s, ex, ey⟩ := g
    cases s <;> cases ex <;> cases ey
    · exact Or.inl rfl
    · have h := hcomm s1
      simp [Sym.mul, Sign.mul, s1] at h
    · have h := hcomm s1
      simp [Sym.mul, Sign.mul, s1] at h
    · exact Or.inr rfl
    · have h := hcomm sy
      simp [Sym.mul, Sign.mul, sy] at h
    · have h := hcomm sy
      simp [Sym.mul, Sign.mul, sy] at h
    · have h := hcomm sy
      simp [Sym.mul, Sign.mul, sy] at h
    · have h := hcomm sy
      simp [Sym.mul, Sign.mul, sy] at h
  · intro hg h
    rcases hg with rfl | rfl
    · rw [one_mul, mul_one]
    · obtain ⟨s, ex, ey⟩ := h
      cases s <;> cases ex <;> cases ey <;> rfl

/-- The Klein group: the four symmetries that do not swap the coordinates. -/
def inKlein (g : Sym) : Bool := !g.swap

theorem klein_iff (g : Sym) : inKlein g = true ↔ g = e ∨ g = sx ∨ g = sy ∨ g = c := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> decide

/-- An element normalizes `⟨sy⟩` exactly when it lies in the Klein group.
Conjugation is `g * sy * g⁻¹`, and `inv` is the two-sided inverse. -/
theorem normalizer_iff (g : Sym) :
    inH ((g.mul sy).mul g.inv) = true ↔ inKlein g = true := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> decide

inductive Coset where
  | axial
  | apex
  | wall
deriving DecidableEq, Repr, BEq

/-- The double coset of an element under `⟨sy⟩`, read off the representation. -/
def coset (g : Sym) : Coset :=
  if g.swap then .wall else if g.ex == .pos then .axial else .apex

theorem coset_axial_iff (g : Sym) : coset g = .axial ↔ g = e ∨ g = sy := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> decide

theorem coset_apex_iff (g : Sym) : coset g = .apex ↔ g = sx ∨ g = c := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> decide

theorem coset_wall_iff (g : Sym) : coset g = .wall ↔ g = s1 ∨ g = r ∨ g = r3 ∨ g = s2 := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> decide

theorem axial_products :
    e.mul (e.mul e) = e ∧ e.mul (e.mul sy) = sy ∧
      sy.mul (e.mul e) = sy ∧ sy.mul (e.mul sy) = e := by
  decide

theorem apex_products :
    e.mul (sx.mul e) = sx ∧ e.mul (sx.mul sy) = c ∧
      sy.mul (sx.mul e) = c ∧ sy.mul (sx.mul sy) = sx := by
  decide

theorem wall_products :
    e.mul (s1.mul e) = s1 ∧ e.mul (s1.mul sy) = r ∧
      sy.mul (s1.mul e) = r3 ∧ sy.mul (s1.mul sy) = s2 := by
  decide

theorem axial_double_coset (g : Sym) :
    (∃ h1 h2 : Sym, inH h1 = true ∧ inH h2 = true ∧ h1.mul (e.mul h2) = g) ↔
      coset g = .axial := by
  constructor
  · intro ⟨h1, h2, hh1, hh2, hg⟩
    rcases (inH_iff h1).mp hh1 with rfl | rfl <;>
      rcases (inH_iff h2).mp hh2 with rfl | rfl <;>
      rw [← hg] <;> rfl
  · intro hg
    rcases (coset_axial_iff g).mp hg with rfl | rfl
    · exact ⟨e, e, rfl, rfl, axial_products.1⟩
    · exact ⟨e, sy, rfl, rfl, axial_products.2.1⟩

theorem apex_double_coset (g : Sym) :
    (∃ h1 h2 : Sym, inH h1 = true ∧ inH h2 = true ∧ h1.mul (sx.mul h2) = g) ↔
      coset g = .apex := by
  constructor
  · intro ⟨h1, h2, hh1, hh2, hg⟩
    rcases (inH_iff h1).mp hh1 with rfl | rfl <;>
      rcases (inH_iff h2).mp hh2 with rfl | rfl <;>
      rw [← hg] <;> rfl
  · intro hg
    rcases (coset_apex_iff g).mp hg with rfl | rfl
    · exact ⟨e, e, rfl, rfl, apex_products.1⟩
    · exact ⟨e, sy, rfl, rfl, apex_products.2.1⟩

theorem wall_double_coset (g : Sym) :
    (∃ h1 h2 : Sym, inH h1 = true ∧ inH h2 = true ∧ h1.mul (s1.mul h2) = g) ↔
      coset g = .wall := by
  constructor
  · intro ⟨h1, h2, hh1, hh2, hg⟩
    rcases (inH_iff h1).mp hh1 with rfl | rfl <;>
      rcases (inH_iff h2).mp hh2 with rfl | rfl <;>
      rw [← hg] <;> rfl
  · intro hg
    rcases (coset_wall_iff g).mp hg with rfl | rfl | rfl | rfl
    · exact ⟨e, e, rfl, rfl, wall_products.1⟩
    · exact ⟨e, sy, rfl, rfl, wall_products.2.1⟩
    · exact ⟨sy, e, rfl, rfl, wall_products.2.2.1⟩
    · exact ⟨sy, sy, rfl, rfl, wall_products.2.2.2⟩

def card (p : Sym → Bool) : Nat := (elts.filter p).length

theorem card_axial : card (fun g => coset g == .axial) = 2 := by decide

theorem card_apex : card (fun g => coset g == .apex) = 2 := by decide

theorem card_wall : card (fun g => coset g == .wall) = 4 := by decide

theorem card_H : card inH = 2 := by decide

/-- `s1 ⟨sy⟩ s1⁻¹ = {e, sx}`. -/
def inConjugate (g : Sym) : Bool := g == e || g == sx

theorem conjugate_iff (g : Sym) :
    (g = (s1.mul e).mul s1 ∨ g = (s1.mul sy).mul s1) ↔ g = e ∨ g = sx := by
  obtain ⟨s, ex, ey⟩ := g
  cases s <;> cases ex <;> cases ey <;> decide

theorem card_intersection : card (fun g => inH g && inConjugate g) = 1 := by decide

/-- Both indices of the "wall" coset are 2. The first is `|Hs₁H| / |H|`. The second is
`|H| / |H ∩ s₁Hs₁⁻¹|`. -/
theorem mirror_line_index :
    card (fun g => coset g == .wall) / card inH = 2 ∧
      card inH / card (fun g => inH g && inConjugate g) = 2 := by
  decide

open Lean.Grind

/-! ## The same two maps on the solid's meridian -/

/-- Depth below the plane `h = 1` through `A`. -/
def depthBelowA {α : Type} [CommRing α] (p : Cart α) : α := 1 - p.h

/-- Reflection through the plane `h = 1` through `A`. -/
def throughA {α : Type} [CommRing α] (p : Cart α) : Cart α := ⟨p.u, p.v, 2 - p.h⟩

/-- On the meridian `v = 0`, `halfTurn` preserves depth below A and negates the transverse
coordinate. `throughA` negates that depth and preserves the transverse coordinate. Doing
both negates both, which is the central map `c`. -/
theorem meridian_halfTurns {α : Type} [CommRing α] (y h : α) :
    let p : Cart α := ⟨y, 0, h⟩
    depthBelowA (halfTurn p) = depthBelowA p ∧ (halfTurn p).u = -y ∧ (halfTurn p).v = 0 ∧
      depthBelowA (throughA p) = -depthBelowA p ∧ (throughA p).u = y ∧ (throughA p).v = 0 ∧
      depthBelowA (halfTurn (throughA p)) = -depthBelowA p ∧
      (halfTurn (throughA p)).u = -y ∧ (halfTurn (throughA p)).v = 0 := by
  simp only [halfTurn, throughA, depthBelowA]
  grind

end Obelisk.MeridianSymmetry
