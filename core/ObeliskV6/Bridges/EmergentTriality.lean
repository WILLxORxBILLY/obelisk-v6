import Obelisk.Distinctions
import Obelisk.SharedPorts
import ObeliskV6.Cocycles.Z2xZ2
import ObeliskV6.Bridges.SignedWords
import ObeliskV6.Bridges.RefinementTable
import ObeliskV6.Bridges.DistinctionGroup
import ObeliskV6.Bridges.ManyCells
import ObeliskV6.Bridges.Games.MagicSquare

/-!
# Join: emergent 3-cocycle, Magic Square frustration, and two-cell order-3 triality

Lean core only. Joins `Obelisk.Distinctions` (`exchIs`) and `Obelisk.SharedPorts` to
`Cocycles.Z2xZ2`, `Bridges.SignedWords`, `Bridges.RefinementTable`, `Bridges.DistinctionGroup`,
`Bridges.ManyCells`, and `Bridges.Games.MagicSquare`.

**Forced, no new choice.** The 1-cell and 2-cell structures use the existing labellings of
`Bridges.DistinctionGroup` and `Bridges.ManyCells`. Everything else—the cup-product 3-cocycle,
its quadratic refinement, the Magic Square parity frustration, and the two-cell order-3 triality
operator `J2` with `J2² + J2 + I = 0`—follows without any further choice.

**Part 1 (1-cell + nappe).** `G1 := Bool × G` carries `omega1 a b c = a.1 && omegaCellB b.2 c.2`,
the cup product of the nappe bit with `SignedWords.omega`.
* `omega1_cocycle`: `omega1` is a 3-cocycle on `G1`.
* `comm1_nappe_eq_chiB`, `sQuad1_nappe_eq_words_refinement`: transgression at the nappe element
  `nappe1 = (true, zero)` recovers the commutator form `chiB` and the words quadratic refinement
  `refine (false, false)`.
* `magic_square_parity_frustration`: `sQuad1 nappe1` gives `false, false, true` on `gX, gZ, gXZ`,
  multiplying to `true` (`-1`), while `MagicSquare.classical_eight_of_nine` caps classical play at
  `8 / 9`.

**Part 2 (2-cell + 2-nappe triality).** On `W2 := G × G`, define `J2 w = (dIs w.2, add (dIs w.1) w.2)`
from `DistinctionGroup.dIs` (the `exchIs` involution of `Obelisk.Distinctions`).
* `J2_triality`, `J2_cube`: `J2 (J2 w) + J2 w + w = 0` and `J2 (J2 (J2 w)) = w`.
* `P2_eq_manyCells_symp`, `J2_selfAdjoint`: `P2` is `ManyCells.symp` on two cells and `J2` is
  self-adjoint for `P2`, producing the symplectic pencil `P2`, `Q2 u v = P2 (J2 u) v`, and
  `R2 u v = xor (P2 u v) (Q2 u v)`.
* `P2_nondegenerate`, `Q2_nondegenerate`, `R2_nondegenerate`: all three forms are nondegenerate.
* `lagE_isotropic_all_three`, `lagF_isotropic_all_three`: two complementary 2-dimensional subgroups
  are simultaneously Lagrangian for `P2`, `Q2`, and `R2`.
* `omega2_cocycle`: `omega2 a b c = xor (a.1.1 && bP b.2 c.2) (a.1.2 && bQ b.2 c.2)` is a
  3-cocycle on `G2 := (Bool × Bool) × W2`.
-/

namespace ObeliskV6.Bridges.EmergentTriality

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.RefinementTable
open ObeliskV6.Bridges.DistinctionGroup

/-! ## Algebraic cocycle helper over `Bool` -/

theorem cup_cocycle {α : Type} (addA : α → α → α) (b : α → α → Bool)
    (hbL : ∀ x y z, b (addA x y) z = xor (b x z) (b y z))
    (hbR : ∀ x y z, b x (addA y z) = xor (b x y) (b x z))
    (a₁ b₁ c₁ d₁ : Bool) (a₂ b₂ c₂ d₂ : α) :
    let f : Bool × α → Bool × α → Bool × α → Bool := fun x y z => x.1 && b y.2 z.2
    let addP : Bool × α → Bool × α → Bool × α := fun x y => (xor x.1 y.1, addA x.2 y.2)
    xor (xor (xor (xor (f (b₁, b₂) (c₁, c₂) (d₁, d₂))
      (f (addP (a₁, a₂) (b₁, b₂)) (c₁, c₂) (d₁, d₂)))
      (f (a₁, a₂) (addP (b₁, b₂) (c₁, c₂)) (d₁, d₂)))
      (f (a₁, a₂) (b₁, b₂) (addP (c₁, c₂) (d₁, d₂))))
      (f (a₁, a₂) (b₁, b₂) (c₁, c₂)) = false := by
  dsimp only
  rw [hbL b₂ c₂ d₂, hbR b₂ c₂ d₂]
  simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  cases b₁ && b c₂ d₂ <;> cases a₁ && b c₂ d₂ <;> cases a₁ && b b₂ d₂ <;>
    cases a₁ && b b₂ c₂ <;> rfl

/-! ## Part 1: 1-cell + nappe 3-cocycle and Magic Square parity frustration -/

abbrev G1 := Bool × G

def add1 (a b : G1) : G1 := (xor a.1 b.1, add a.2 b.2)

def omegaCellB (a b : G) : Bool := a.1 && b.2

theorem omegaCellB_eq_signedWords (a b : G) :
    (if omegaCellB a b then (1 : Int) else 0) = SignedWords.omega a b := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> rfl

theorem omegaCellB_add_left (x y z : G) :
    omegaCellB (add x y) z = xor (omegaCellB x z) (omegaCellB y z) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rcases z with ⟨_ | _, _ | _⟩ <;> rfl

theorem omegaCellB_add_right (x y z : G) :
    omegaCellB x (add y z) = xor (omegaCellB x y) (omegaCellB x z) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rcases z with ⟨_ | _, _ | _⟩ <;> rfl

def omega1 (a b c : G1) : Bool := a.1 && omegaCellB b.2 c.2

def d4B1 (f : G1 → G1 → G1 → Bool) (a b c d : G1) : Bool :=
  xor (xor (xor (xor (f b c d) (f (add1 a b) c d)) (f a (add1 b c) d)) (f a b (add1 c d))) (f a b c)

theorem omega1_cocycle (a b c d : G1) : d4B1 omega1 a b c d = false := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  rcases c with ⟨c₁, c₂⟩
  rcases d with ⟨d₁, d₂⟩
  exact cup_cocycle add omegaCellB omegaCellB_add_left omegaCellB_add_right a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂

def alpha1 (g x y : G1) : Bool :=
  xor (xor (omega1 g x y) (omega1 x y g)) (omega1 x g y)

def gamma1 (g h x : G1) : Bool :=
  xor (xor (omega1 g h x) (omega1 x g h)) (omega1 g x h)

def comm1 (g x y : G1) : Bool :=
  xor (alpha1 g x y) (alpha1 g y x)

def sQuad1 (g x : G1) : Bool :=
  xor (gamma1 g g x) (alpha1 g x x)

def nappe1 : G1 := (true, zero)

theorem alpha1_nappe_eq_cell (x y : G) :
    alpha1 nappe1 (false, x) (false, y) = omegaCellB x y := by
  simp [alpha1, omega1, nappe1]

theorem comm1_nappe_eq_chiB (x y : G) :
    comm1 nappe1 (false, x) (false, y) = chiB x y := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> decide

theorem sQuad1_nappe_eq_words_refinement (x : G) :
    sQuad1 nappe1 (false, x) = refine (false, false) x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> decide

theorem sQuad1_nappe_isRefinement :
    isRefinement (fun x => sQuad1 nappe1 (false, x)) = true := by
  decide

theorem magic_square_parity_frustration :
    xor (xor (sQuad1 nappe1 (false, gX)) (sQuad1 nappe1 (false, gZ)))
      (sQuad1 nappe1 (false, gXZ)) = true ∧
    comm1 nappe1 (false, gX) (false, gZ) = true ∧
    sQuad1 nappe1 (false, gX) = false ∧
    sQuad1 nappe1 (false, gZ) = false ∧
    sQuad1 nappe1 (false, gXZ) = true := by
  decide

theorem magic_square_classical_gap_witness :
    xor (xor (sQuad1 nappe1 (false, gX)) (sQuad1 nappe1 (false, gZ)))
      (sQuad1 nappe1 (false, gXZ)) = true ∧
    ObeliskV6.Bridges.Games.MagicSquare.winsCount 0 0 = 8 :=
  ⟨magic_square_parity_frustration.1,
    ObeliskV6.Bridges.Games.MagicSquare.classical_eight_of_nine.2⟩

/-! ## Part 2: 2-cell + 2-nappe order-3 triality from `exchIs` -/

abbrev W2 := G × G
abbrev G2 := (Bool × Bool) × W2

def addW2 (u v : W2) : W2 := (add u.1 v.1, add u.2 v.2)
def zeroW2 : W2 := (zero, zero)

/-- Order-3 triality operator built from `DistinctionGroup.dIs` (`exchIs`). -/
def J2 (w : W2) : W2 := (dIs w.2, add (dIs w.1) w.2)

theorem dIs_add (x y : G) : dIs (add x y) = add (dIs x) (dIs y) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl

theorem dIs_twice (x : G) : dIs (dIs x) = x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

theorem add_self_G (x : G) : add x x = zero := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

theorem add_assoc_G (x y z : G) : add (add x y) z = add x (add y z) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rcases z with ⟨_ | _, _ | _⟩ <;> rfl

theorem add_zero_G (x : G) : add x zero = x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

theorem J2_linear (u v : W2) : J2 (addW2 u v) = addW2 (J2 u) (J2 v) := by
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem J2_triality (w : W2) : addW2 (addW2 (J2 (J2 w)) (J2 w)) w = zeroW2 := by
  rcases w with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem J2_cube (w : W2) : J2 (J2 (J2 w)) = w := by
  rcases w with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def P2 (u v : W2) : Bool := xor (chiB u.1 v.1) (chiB u.2 v.2)
def Q2 (u v : W2) : Bool := P2 (J2 u) v
def R2 (u v : W2) : Bool := xor (P2 u v) (Q2 u v)

theorem P2_eq_manyCells_symp (u v : W2) :
    P2 u v = ManyCells.symp [u.1.1, u.2.1] [u.1.2, u.2.2] [v.1.1, v.2.1] [v.1.2, v.2.2] := by
  simp only [P2, chiB, ManyCells.symp]
  cases u.1.1 <;> cases u.1.2 <;> cases u.2.1 <;> cases u.2.2 <;>
    cases v.1.1 <;> cases v.1.2 <;> cases v.2.1 <;> cases v.2.2 <;> rfl

theorem J2_selfAdjoint (u v : W2) : P2 (J2 u) v = P2 u (J2 v) := by
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem P2_nondegenerate (u : W2) (hu : u ≠ zeroW2) : ∃ v : W2, P2 u v = true := by
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact absurd rfl hu
  · exact ⟨((false, false), (true, false)), rfl⟩
  · exact ⟨((false, false), (false, true)), rfl⟩
  · exact ⟨((false, false), (false, true)), rfl⟩
  · exact ⟨((true, false), (false, false)), rfl⟩
  · exact ⟨((true, false), (false, false)), rfl⟩
  · exact ⟨((true, false), (false, false)), rfl⟩
  · exact ⟨((true, false), (false, false)), rfl⟩
  · exact ⟨((false, true), (false, false)), rfl⟩
  · exact ⟨((false, true), (false, false)), rfl⟩
  · exact ⟨((false, true), (false, false)), rfl⟩
  · exact ⟨((false, true), (false, false)), rfl⟩
  · exact ⟨((false, true), (false, false)), rfl⟩
  · exact ⟨((false, true), (false, false)), rfl⟩
  · exact ⟨((false, true), (false, false)), rfl⟩
  · exact ⟨((false, true), (false, false)), rfl⟩

theorem Q2_nondegenerate (u : W2) (hu : u ≠ zeroW2) : ∃ v : W2, Q2 u v = true := by
  have hJu : J2 u ≠ zeroW2 := by
    intro h
    apply hu
    have hc := J2_cube u
    rw [h] at hc
    simpa [J2, dIs, add, zeroW2, zero] using hc.symm
  exact P2_nondegenerate (J2 u) hJu

theorem R2_nondegenerate (u : W2) (hu : u ≠ zeroW2) : ∃ v : W2, R2 u v = true := by
  have hJJ : J2 (J2 u) ≠ zeroW2 := by
    intro h
    apply hu
    have hc := J2_cube u
    rw [h] at hc
    simpa [J2, dIs, add, zeroW2, zero] using hc.symm
  obtain ⟨v, hv⟩ := P2_nondegenerate (J2 (J2 u)) hJJ
  refine ⟨v, ?_⟩
  have hr : R2 u v = P2 (J2 (J2 u)) v := by
    rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rcases v with ⟨⟨e, f⟩, ⟨g, h⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases e <;> cases f <;> cases g <;> cases h <;> rfl
  rw [hr, hv]

def e1W2 : W2 := ((true, false), (false, false))
def f1W2 : W2 := ((false, true), (false, false))

def lagE : List W2 := [zeroW2, e1W2, J2 e1W2, addW2 e1W2 (J2 e1W2)]
def lagF : List W2 := [zeroW2, f1W2, J2 f1W2, addW2 f1W2 (J2 f1W2)]

theorem lagE_isotropic_all_three :
    lagE.all (fun u => lagE.all fun v =>
      !(P2 u v) && !(Q2 u v) && !(R2 u v)) = true := by
  decide

theorem lagF_isotropic_all_three :
    lagF.all (fun u => lagF.all fun v =>
      !(P2 u v) && !(Q2 u v) && !(R2 u v)) = true := by
  decide

def bP (u v : W2) : Bool := xor (u.1.1 && v.1.2) (u.2.1 && v.2.2)

def bQ (u v : W2) : Bool :=
  xor (xor (u.1.1 && v.2.1) (u.1.2 && v.2.2)) (u.2.1 && v.2.2)

theorem bP_eq_manyCells_wordSign (u v : W2) :
    bP u v = ManyCells.wordSign [u.1.2, u.2.2] [u.1.1, u.2.1] [v.1.2, v.2.2] [v.1.1, v.2.1] := by
  simp only [bP, ManyCells.wordSign]
  cases u.1.1 <;> cases u.2.1 <;> cases v.1.2 <;> cases v.2.2 <;> rfl

theorem bP_comm_eq_P2 (u v : W2) : xor (bP u v) (bP v u) = P2 u v := by
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem bQ_comm_eq_Q2 (u v : W2) : xor (bQ u v) (bQ v u) = Q2 u v := by
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem bP_add_left (x y z : W2) : bP (addW2 x y) z = xor (bP x z) (bP y z) := by
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases y with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  rcases z with ⟨⟨i, j⟩, ⟨k, l⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> cases j <;> cases k <;> cases l <;> rfl

theorem bP_add_right (x y z : W2) : bP x (addW2 y z) = xor (bP x y) (bP x z) := by
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases y with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  rcases z with ⟨⟨i, j⟩, ⟨k, l⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> cases j <;> cases k <;> cases l <;> rfl

theorem bQ_add_left (x y z : W2) : bQ (addW2 x y) z = xor (bQ x z) (bQ y z) := by
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases y with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  rcases z with ⟨⟨i, j⟩, ⟨k, l⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> cases j <;> cases k <;> cases l <;> rfl

theorem bQ_add_right (x y z : W2) : bQ x (addW2 y z) = xor (bQ x y) (bQ x z) := by
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases y with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  rcases z with ⟨⟨i, j⟩, ⟨k, l⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> cases j <;> cases k <;> cases l <;> rfl

def add2 (a b : G2) : G2 :=
  ((xor a.1.1 b.1.1, xor a.1.2 b.1.2), addW2 a.2 b.2)

def omega2 (a b c : G2) : Bool :=
  xor (a.1.1 && bP b.2 c.2) (a.1.2 && bQ b.2 c.2)

def d4B2 (f : G2 → G2 → G2 → Bool) (a b c d : G2) : Bool :=
  xor (xor (xor (xor (f b c d) (f (add2 a b) c d)) (f a (add2 b c) d)) (f a b (add2 c d))) (f a b c)

theorem omega2_cocycle (a b c d : G2) : d4B2 omega2 a b c d = false := by
  rcases a with ⟨⟨a₁, a₂⟩, aw⟩
  rcases b with ⟨⟨b₁, b₂⟩, bw⟩
  rcases c with ⟨⟨c₁, c₂⟩, cw⟩
  rcases d with ⟨⟨d₁, d₂⟩, dw⟩
  have h1 := cup_cocycle addW2 bP bP_add_left bP_add_right a₁ b₁ c₁ d₁ aw bw cw dw
  have h2 := cup_cocycle addW2 bQ bQ_add_left bQ_add_right a₂ b₂ c₂ d₂ aw bw cw dw
  dsimp only at h1 h2
  simp only [d4B2, omega2, add2]
  have rearrange : ∀ p₁ p₂ q₁ q₂ r₁ r₂ s₁ s₂ t₁ t₂ : Bool,
      xor (xor (xor (xor (xor p₁ p₂) (xor q₁ q₂)) (xor r₁ r₂)) (xor s₁ s₂)) (xor t₁ t₂) =
      xor (xor (xor (xor (xor p₁ q₁) r₁) s₁) t₁) (xor (xor (xor (xor p₂ q₂) r₂) s₂) t₂) := by
    intro p₁ p₂ q₁ q₂ r₁ r₂ s₁ s₂ t₁ t₂
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> cases r₁ <;> cases r₂ <;>
      cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;> rfl
  rw [rearrange, h1, h2]
  rfl

end ObeliskV6.Bridges.EmergentTriality
