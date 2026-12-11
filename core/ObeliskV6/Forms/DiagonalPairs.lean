import ObeliskV6.Forms.Diagonal

/-!
# Forms — the diagonal on agents: a pair of ports is where self-description becomes consistent

Lean core only. Continues `ObeliskV6.Forms.Diagonal`, which showed that a change of directions
defeats every self-description exactly when it moves every direction, and that the interior
duality `J` does so. Here the things described are **agents**, unordered pairs of directions
(`Obelisk.Readings.Games.PortGraph`, C54), and a change acts on an agent by acting on both of its
ports.

**The obstruction does not survive the pairing.** Every change with `A² ≠ 0` (interior or exterior)
leaves some agent where it is, so on agents none of them defeats every self-description
(`pair_not_escape`); in particular `J` defeats self-description on directions and not on agents
(`J_directions_not_agents`). The reason is that `A² = sq A · I`: up to scale every such `A` is an
involution of the directions (`act_act_same`), so it swaps `d` with `A d`, and the pair `{d, A d}`
is fixed.

**Which agents.** The element with ports `p` and `q` is `ofPorts p q` (`ofPorts_ports`: it has
`p` and `q` as ports). The exact identity behind everything below is
`wedge_app : (A p) ∧ q = tr(ofPorts(p, q) · A)` (`wedge_app`), symmetric in `p` and `q`. So:
* `swap_iff_trMul`: `A` carries `p` to `q` exactly when it carries `q` to `p`, exactly when
  `tr(ofPorts(p, q) · A) = 0`, which by `Traceless.anticomm` is: the agent's element anticommutes
  with `A`.
* `interior_fixes_agent_iff`: an interior element has no port, so the agents it leaves in place
  are exactly the agents it swaps: exactly the agents whose element anticommutes with it.
* `J_fixes_agent_iff`: for `J` this reads `p.u q.u + p.w q.w = 0`; `J_fixes_Z_agent`: the agent
  of `Z`, ports `[1 : 0]` and `[0 : 1]`, is one of them, and `Z` anticommutes with `J`.

In the terms of `Diagonal`: a single direction cannot be a consistent self-description under `J`;
a pair of directions can, and the pairs that can are exactly the elements that anticommute with
`J`, the family of the exterior dualities `X` and `Z`. That an involution of the projective line
is fixed on the pairs it swaps, and that those pairs are the binary quadratics apolar to it, is
classical (involutions of the line, von Staudt; apolarity of binary forms, Grace–Young 1903). What
is added is reading it as the answer to the diagonal argument of `Diagonal` on the agents of C54:
the interior's obstruction holds for one direction and is lifted by a pair.
-/
namespace ObeliskV6.Forms.DiagonalPairs

open ObeliskV6.Forms.BinaryForm (Same)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Diagonal

/-! ## 1. Up to scale, every element with `A² ≠ 0` is an involution of the directions -/

theorem app_app (A : Traceless) (u w : Rat) :
    A.app (A.app u w).1 (A.app u w).2 = (A.sq * u, A.sq * w) := by
  simp only [Traceless.app, Traceless.sq, Prod.mk.injEq]; constructor <;> grind

/-- With `A² ≠ 0`, `A` kills no direction. -/
theorem app_ne_zero (A : Traceless) (hs : A.sq ≠ 0) (d : Dir) : A.app d.u d.w ≠ (0, 0) := by
  intro h
  have e := app_app A d.u d.w
  rw [h] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Traceless.app] at e1 e2
  have hu : d.u = 0 := by
    rcases Rat.mul_eq_zero.mp (by grind : A.sq * d.u = 0) with h | h
    · exact absurd h hs
    · exact h
  have hw : d.w = 0 := by
    rcases Rat.mul_eq_zero.mp (by grind : A.sq * d.w = 0) with h | h
    · exact absurd h hs
    · exact h
  rcases d.ne with h | h
  · exact h hu
  · exact h hw

theorem act_coords (A : Traceless) (hs : A.sq ≠ 0) (d : Dir) :
    (act A d).u = (A.app d.u d.w).1 ∧ (act A d).w = (A.app d.u d.w).2 := by
  unfold act
  split
  · exact absurd ‹_› (app_ne_zero A hs d)
  · exact ⟨rfl, rfl⟩

theorem sameDir_refl (d : Dir) : SameDir d d := by
  simp only [SameDir, Same]; grind

theorem sameDir_symm {d e : Dir} (h : SameDir d e) : SameDir e d := by
  simp only [SameDir, Same] at *; grind

/-- **`A` applied twice returns every direction.** -/
theorem act_act_same (A : Traceless) (hs : A.sq ≠ 0) (d : Dir) : SameDir (act A (act A d)) d := by
  obtain ⟨h1, h2⟩ := act_coords A hs (act A d)
  obtain ⟨k1, k2⟩ := act_coords A hs d
  have e := app_app A d.u d.w
  simp only [SameDir, Same, h1, h2, k1, k2, e]
  grind

/-! ## 2. Agents and the change acting on them -/

/-- An agent read as an ordered pair of directions; `SamePair` forgets the order. -/
abbrev Pair := Dir × Dir

def SamePair (p q : Pair) : Prop :=
  (SameDir p.1 q.1 ∧ SameDir p.2 q.2) ∨ (SameDir p.1 q.2 ∧ SameDir p.2 q.1)

/-- A change acts on an agent by acting on both of its ports. -/
def pairAct (A : Traceless) (p : Pair) : Pair := (act A p.1, act A p.2)

/-- **The pair `{d, A d}` is left in place.** -/
theorem swap_pair_fixed (A : Traceless) (hs : A.sq ≠ 0) (d : Dir) :
    SamePair (pairAct A (d, act A d)) (d, act A d) :=
  Or.inr ⟨sameDir_refl _, act_act_same A hs d⟩

/-- It is a genuine agent (two different directions) exactly when `d` is not a port of `A`. -/
theorem swap_pair_distinct (A : Traceless) (d : Dir) :
    ¬ SameDir d (act A d) ↔ A.fixPoly d.u d.w ≠ 0 := by
  rw [ne_eq, ← act_same_iff]
  exact not_congr ⟨sameDir_symm, sameDir_symm⟩

/-- With `A² ≠ 0`, some direction is not a port. -/
theorem exists_non_port (A : Traceless) (hs : A.sq ≠ 0) : ∃ d : Dir, A.fixPoly d.u d.w ≠ 0 := by
  refine Classical.byContradiction fun hn => hs ?_
  have h : ∀ d : Dir, A.fixPoly d.u d.w = 0 := fun d =>
    Classical.byContradiction fun e => hn ⟨d, e⟩
  have h1 := h ⟨1, 0, Or.inl (by decide)⟩
  have h2 := h ⟨0, 1, Or.inr (by decide)⟩
  have h3 := h ⟨1, 1, Or.inl (by decide)⟩
  simp only [Traceless.fixPoly] at h1 h2 h3
  simp only [Traceless.sq]
  have hc : A.c = 0 := by grind
  have hb : A.b = 0 := by grind
  have ha : A.a = 0 := by grind
  rw [ha, hb, hc]; grind

/-- **Every change with `A² ≠ 0` leaves a genuine agent in place.** -/
theorem exists_fixed_agent (A : Traceless) (hs : A.sq ≠ 0) :
    ∃ p : Pair, ¬ SameDir p.1 p.2 ∧ SamePair (pairAct A p) p := by
  obtain ⟨d, hd⟩ := exists_non_port A hs
  exact ⟨(d, act A d), (swap_pair_distinct A d).mpr hd, swap_pair_fixed A hs d⟩

/-- **So on agents no such change defeats every self-description.** -/
theorem pair_not_escape (A : Traceless) (hs : A.sq ≠ 0) : ¬ Escape SamePair (pairAct A) := by
  rw [escape_iff_moves_all]
  intro h
  obtain ⟨p, -, hp⟩ := exists_fixed_agent A hs
  exact h p hp

/-- **`J` defeats every self-description on directions and none on agents.** -/
theorem J_directions_not_agents : EscapeT J ∧ ¬ Escape SamePair (pairAct J) :=
  ⟨J_escape, pair_not_escape J (by rw [J_sq]; decide)⟩

/-! ## 3. Which agents: the ones whose element anticommutes with the change -/

/-- The element with ports `p` and `q`: its fixed-direction form is `(p ∧ x)(q ∧ x)`. -/
def ofPorts (p q : Dir) : Traceless :=
  ⟨(p.w * q.u + p.u * q.w) / 2, -(p.u * q.u), p.w * q.w⟩

theorem ofPorts_ports (p q : Dir) :
    (ofPorts p q).fixPoly p.u p.w = 0 ∧ (ofPorts p q).fixPoly q.u q.w = 0 := by
  simp only [ofPorts, Traceless.fixPoly]; constructor <;> grind

theorem ofPorts_comm (p q : Dir) : ofPorts q p = ofPorts p q := by
  simp only [ofPorts, Traceless.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- **The identity:** `(A p) ∧ q = tr(ofPorts(p, q) · A)`. -/
theorem wedge_app (A : Traceless) (p q : Dir) :
    (A.app p.u p.w).1 * q.w - (A.app p.u p.w).2 * q.u = Traceless.trMul (ofPorts p q) A := by
  simp only [Traceless.app, ofPorts, Traceless.trMul]; grind

/-- **`A` carries `p` to `q` exactly when it carries `q` to `p`, exactly when the agent's element
has `tr(B A) = 0` with `A`.** -/
theorem swap_iff_trMul (A : Traceless) (hs : A.sq ≠ 0) (p q : Dir) :
    (SameDir (act A p) q ∧ SameDir (act A q) p) ↔ Traceless.trMul (ofPorts p q) A = 0 := by
  obtain ⟨h1, h2⟩ := act_coords A hs p
  obtain ⟨k1, k2⟩ := act_coords A hs q
  have e1 := wedge_app A p q
  have e2 := wedge_app A q p
  rw [ofPorts_comm] at e2
  simp only [SameDir, Same, h1, h2, k1, k2]
  constructor
  · rintro ⟨a, -⟩; grind
  · intro h; constructor <;> grind

/-- **An interior element leaves in place exactly the agents it swaps, and those are the agents
whose element anticommutes with it** (`tr(BA) = 0` is `AB + BA = 0`, `Traceless.anticomm`). -/
theorem interior_fixes_agent_iff (A : Traceless) (h : A.sq < 0) (p : Pair) :
    SamePair (pairAct A p) p ↔ Traceless.trMul (ofPorts p.1 p.2) A = 0 := by
  have hs : A.sq ≠ 0 := by grind
  have noport : ∀ d : Dir, ¬ SameDir (act A d) d := fun d hd => by
    rw [act_same_iff] at hd
    obtain ⟨hu, hw⟩ := interior_no_port A h d.u d.w hd
    rcases d.ne with e | e
    · exact e hu
    · exact e hw
  rw [← swap_iff_trMul A hs]
  constructor
  · rintro (⟨a, -⟩ | ⟨a, b⟩)
    · exact absurd a (noport _)
    · exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    exact Or.inr ⟨a, b⟩

/-- **For `J`: the agents it leaves in place are the pairs with `p.u q.u + p.w q.w = 0`.** -/
theorem J_fixes_agent_iff (p : Pair) :
    SamePair (pairAct J p) p ↔ p.1.u * p.2.u + p.1.w * p.2.w = 0 := by
  rw [interior_fixes_agent_iff J (by rw [J_sq]; decide)]
  simp only [ofPorts, Traceless.trMul, J]
  constructor <;> intro h <;> grind

def Zt : Traceless := ⟨1, 0, 0⟩
def e0 : Dir := ⟨1, 0, Or.inl (by decide)⟩
def e1 : Dir := ⟨0, 1, Or.inr (by decide)⟩

/-- **The agent of `Z` is one of them**: its element is `½ Z`, `Z` anticommutes with `J`, and `J`
leaves the agent in place (it swaps its two ports). -/
theorem J_fixes_Z_agent :
    ofPorts e0 e1 = Traceless.smul (1 / 2) Zt ∧ Traceless.trMul Zt J = 0 ∧ SamePair (pairAct J (e0, e1)) (e0, e1) ∧
      ¬ SameDir e0 e1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ofPorts, Traceless.smul, Zt, e0, e1, Traceless.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
  · simp only [Traceless.trMul, Zt, J]; grind
  · rw [J_fixes_agent_iff]; simp only [e0, e1]; grind
  · simp only [SameDir, Same, e0, e1]; grind

end ObeliskV6.Forms.DiagonalPairs
