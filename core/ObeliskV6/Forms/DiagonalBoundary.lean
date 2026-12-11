import ObeliskV6.Forms.DiagonalPairs

/-!
# Forms — the diagonal on agents at the boundary: the roles of interior and boundary exchange

Lean core only. Continues `ObeliskV6.Forms.Diagonal` and `ObeliskV6.Forms.DiagonalPairs`.

On **directions** (`Diagonal`): the interior moves every direction, so it defeats every
self-description; the boundary leaves exactly one direction in place, so it never does.

On **agents** (`DiagonalPairs`): the interior leaves in place every agent whose element
anticommutes with it. Here: **a nonzero boundary element leaves no agent in place**
(`boundary_fixes_no_agent`). It sends every direction into its one port's line, so it collapses
every pair of different directions, and the image of an agent is never that agent.

So passing from one direction to a pair of directions exchanges the two roles
(`roles_exchange`): the interior obstructs one direction and admits pairs; the boundary admits one
direction and obstructs every pair; and the interior splits completely into consistent pairs
`{d, J d}`, one through each direction (`J_partner_unique`, `J_partner_exists`). The point `A` (`A = 0`) leaves everything in place on both.

The identity under it: `(A p) ∧ (A q) = −A² · (p ∧ q)` (`wedge_app_app`), the determinant of `A`
is `−A²`, and the boundary is where it vanishes. `sameDir_trans` is the transitivity of "same
direction" for nonzero vectors.
-/
namespace ObeliskV6.Forms.DiagonalBoundary

open ObeliskV6.Forms.BinaryForm (Same)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Diagonal
open ObeliskV6.Forms.DiagonalPairs

theorem sameDir_trans {d e f : Dir} (h1 : SameDir d e) (h2 : SameDir e f) : SameDir d f := by
  simp only [SameDir, Same] at *
  have k1 : e.u * (d.u * f.w - d.w * f.u) = 0 := by grind
  have k2 : e.w * (d.u * f.w - d.w * f.u) = 0 := by grind
  rcases e.ne with h | h
  · rcases Rat.mul_eq_zero.mp k1 with k | k
    · exact absurd k h
    · exact k
  · rcases Rat.mul_eq_zero.mp k2 with k | k
    · exact absurd k h
    · exact k

/-- `(A p) ∧ (A q) = −A² · (p ∧ q)`: the determinant of `A` is `−A²`. -/
theorem wedge_app_app (A : Traceless) (p q : Rat × Rat) :
    (A.app p.1 p.2).1 * (A.app q.1 q.2).2 - (A.app p.1 p.2).2 * (A.app q.1 q.2).1 =
      -A.sq * (p.1 * q.2 - p.2 * q.1) := by
  simp only [Traceless.app, Traceless.sq]; grind

/-- A direction that is not a port is not killed, and `act` is `A` on it. -/
theorem act_coords_of_nonport (A : Traceless) (d : Dir) (hd : A.fixPoly d.u d.w ≠ 0) :
    (act A d).u = (A.app d.u d.w).1 ∧ (act A d).w = (A.app d.u d.w).2 := by
  unfold act
  split
  · rename_i h
    exact absurd (by rw [fixPoly_wedge, h]; grind) hd
  · exact ⟨rfl, rfl⟩

/-- On the boundary, any two directions that are not ports are carried to the same direction. -/
theorem boundary_collapse (A : Traceless) (h : A.sq = 0) (p q : Dir)
    (hp : A.fixPoly p.u p.w ≠ 0) (hq : A.fixPoly q.u q.w ≠ 0) : SameDir (act A p) (act A q) := by
  obtain ⟨a1, a2⟩ := act_coords_of_nonport A p hp
  obtain ⟨b1, b2⟩ := act_coords_of_nonport A q hq
  have e := wedge_app_app A (p.u, p.w) (q.u, q.w)
  simp only [SameDir, Same, a1, a2, b1, b2]
  rw [e, h]; grind

/-- **A nonzero boundary element leaves no agent in place.** -/
theorem boundary_fixes_no_agent (A : Traceless) (hA : A ≠ Traceless.zero) (h : A.sq = 0)
    (p q : Dir) (hpq : ¬ SameDir p q) : ¬ SamePair (pairAct A (p, q)) (p, q) := by
  intro hfix
  simp only [SamePair, pairAct] at hfix
  -- a port `d` has `act A d` in the same direction as `d`
  have port_same : ∀ d : Dir, A.fixPoly d.u d.w = 0 → SameDir (act A d) d :=
    fun d hd => (act_same_iff A d).mpr hd
  by_cases hp : A.fixPoly p.u p.w = 0
  · by_cases hq : A.fixPoly q.u q.w = 0
    · exact hpq (boundary_one_port A hA h p.u p.w q.u q.w hp hq)
    · rcases hfix with ⟨-, k⟩ | ⟨k, -⟩
      · exact hq ((act_same_iff A q).mp k)
      · exact hpq (sameDir_trans (sameDir_symm (port_same p hp)) k)
  · by_cases hq : A.fixPoly q.u q.w = 0
    · rcases hfix with ⟨k, -⟩ | ⟨-, k⟩
      · exact hp ((act_same_iff A p).mp k)
      · exact hpq (sameDir_symm (sameDir_trans (sameDir_symm (port_same q hq)) k))
    · rcases hfix with ⟨k, -⟩ | ⟨k1, k2⟩
      · exact hp ((act_same_iff A p).mp k)
      · -- `q ~ A p ~ A q ~ p`
        have c := boundary_collapse A h p q hp hq
        exact hpq (sameDir_symm (sameDir_trans (sameDir_symm k1) (sameDir_trans c k2)))

/-- **Each direction has exactly one partner under `J`.** If `J` leaves the agent `{p, q}` in place,
then `q` is `J p`: the interior splits into the pairs `{d, J d}`, one through each direction. -/
theorem J_partner_unique (p q : Dir) (h : SamePair (pairAct J (p, q)) (p, q)) :
    SameDir q (act J p) := by
  rw [J_fixes_agent_iff] at h
  obtain ⟨a1, a2⟩ := act_coords J (by rw [J_sq]; decide) p
  simp only [SameDir, Same]
  rw [a1, a2]
  simp only [Traceless.app, J]
  grind

/-- And `{p, J p}` is such an agent. -/
theorem J_partner_exists (p : Dir) : SamePair (pairAct J (p, act J p)) (p, act J p) :=
  swap_pair_fixed J (by rw [J_sq]; decide) p

/-- **The roles exchange.** On directions the interior (`J`) defeats every self-description and the
boundary does not; on agents the interior leaves an agent in place and a nonzero boundary element
leaves none. -/
theorem roles_exchange (A : Traceless) (hA : A ≠ Traceless.zero) (h : A.sq = 0) :
    (EscapeT J ∧ ¬ EscapeT A) ∧
      ((∃ p : Pair, ¬ SameDir p.1 p.2 ∧ SamePair (pairAct J p) p) ∧
        ∀ p : Pair, ¬ SameDir p.1 p.2 → ¬ SamePair (pairAct A p) p) :=
  ⟨⟨J_escape, boundary_not_escape A h⟩,
    ⟨exists_fixed_agent J (by rw [J_sq]; decide),
      fun p hp => boundary_fixes_no_agent A hA h p.1 p.2 hp⟩⟩

end ObeliskV6.Forms.DiagonalBoundary
