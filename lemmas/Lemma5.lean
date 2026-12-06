/-!
# Lemma 5 — the four braided structures on Vec_ℤ₂ in the ansatz, and the pair swap

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma5.lean`.

Vocabulary: technical terms are used in the sense of `DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

Within the ansatz `ω = 4w·abc`, `c = t·ab` (units 1/8) the two equations of `hexOK` (a scalar form of the hexagon axioms; see Lemma 10)
have four solutions;
that every braided structure on `Vec_ℤ₂` is, up to braided equivalence, one of these four is DGNO arXiv:0906.0620 Prop. 2.41
(pointed braided categories ↔ pre-metric groups), cited. *Reading* via the source below: these are
the end-point data of the `m`-string at a boundary of the 3+1D ℤ/2 topological order.

Source of the reading: Zhao–Lou–Zhang–Hung–Kong–Tian, *String Condensations in 3+1D and Lagrangian Algebras*,
arXiv:2208.07865v2, §3.2–3.4. In the 3+1D ℤ/2 topological order the `m`-string can end on a
boundary in two ways, `A₁ = (1 ⊕ m)₁` (smooth) and `A₂ = (1 ⊕ m)₂` (twisted smooth). Each comes
with a braiding `β_{m,m}` on the end point: `±1` for `A₁`, `±i` for `A₂`; `A₂` also has the
associator `α_{m,m,m} = −1`.

Proved here, by counting only (CORE). Labels ℤ/2; associator `ω(a,b,c) = 4w·abc` and braiding
`c(a,b) = t·ab`, both in units of 1/8 (so `q(1) = e^{2πi t/8}`):
1. Both hexagons hold for exactly **four** `(w, t)`: `(0,0), (0,4), (1,2), (1,6)`, i.e.
   `q(1) ∈ {1, −1, i, −i}` (`braidings`).
2. On all four, the associator is the square of the braiding: `ω(1,1,1) = q(1)²` (`twist_is_q_sq`).
   So `q = ±1` have trivial associator (plain pair) and `q = ±i` have `ω(1,1,1) = −1` (twisted pair).
3. The twisted associator `ω(a,b,c) = abc/2` is not a coboundary for any 2-cochain `β`: Lemma 0's loop
   sum, now over ℤ/2, kills every coboundary and reads `1/2` on `ω` (`omega_not_coboundary`).
   This is the ℤ/2 twin of Lemma 0. Also over `ℚ/ℤ`, with rational `β`
   (`omega_not_coboundary_Q`).
4. The swap `(w,t) ↦ (w+1, t+2)` (flip the associator; the hexagon then forces `q ↦ q·i`) maps the
   four structures onto themselves and exchanges the plain pair with the twisted pair
   (`swap_closed`, `swap_exchanges`). On the two pairs it is an involution (`swap_twice`). On the
   four structures it is **not**: twice gives `(w, t+4)` (`swap_sq_not_id`), and `t+6` works as
   well as `t+2` (`swap6_exchanges`). So only the pair-level statement is claimed.

From the source, not proved here:
* within each pair the two structures are isomorphic algebras ("two commutative algebra
  structures that are isomorphic to each other", §3.2; same for `±i`, §3.3), so the four
  structures give **two** ways to end, `A₁` and `A₂`, not four;
* at an `A₁` end the end point carries "either a bosonic m charge or a fermionic f charge", and
  moving an `e` particle to the end changes one into the other (§3.2): one boundary, with a boson
  end and a fermion end that convert into each other; at an `A₂` end, a semion or anti-semion (§3.3);
* "The algebra A₂ does not have an analogue in 2 + 1D" (§3.3);
* fermion: the twist is `θ = q` (DGNO §2.11.5, eq. (26)), and a simple object of twist −1 is
  called a fermion (Gaiotto–Kulp arXiv:2008.05960 §3, "one anyon f of topological spin −1");
  so `q(1) = −1` is a fermion of the braided structure. In the source this is the "fermionic f
  charge" carried by an end point **at the boundary**; nothing here places a fermion away from the boundary;
* the invertible wall `φ` (`φ² ≃ Id`) exchanges `A₁` and `A₂`; it is the identity on objects with
  `φ_{m,m,m} = −1`, i.e. it flips the associator (§3.4). On the two pairs `{A₁, A₂}` the swap in (4)
  is the involution exchanging them, as `φ` is; no structure-level reading of `φ` is claimed;
* the paper names three boundaries (`A_e`, `A₁`, `A₂`) and says every 3+1D topological order has
  infinitely many; nothing here says these are all.

Encoding: the paper's 2-associator `α_{m,m,m}` and 2-commutator `β_{m,m}` are modelled as an
abelian 3-cocycle `(ω, c)` on ℤ/2. The four solutions are the four braided structures on `Vec_ℤ₂`
(boson, fermion, semion, anti-semion), which is 2+1D data: the 3+1D ℤ/2 topological order is cited (ZLZHKT), and the
computation is one dimension lower. *Reading:* matching them to the end-point charges of ZLZHKT
§3.2–3.3.

Invertible or not: **invertible**. ℤ/2 is a group and `φ` is an invertible wall (ZLZHKT §3.4, cited).
-/
namespace Obelisk.Lemma5

/-! ## 1–2. The four braided structures on ℤ/2 -/

def om (w a b c : Nat) : Int := 4 * w * a * b * c
def br (t a b : Nat) : Int := t * a * b

def bits : List Nat := [0, 1]

def hexOK (w t : Nat) : Bool :=
  bits.all fun a => bits.all fun b => bits.all fun d =>
    (om w b d a + br t a ((b + d) % 2) + om w a b d - (br t a b + om w b a d + br t a d)) % 8 == 0 &&
    (-om w d a b + br t ((a + b) % 2) d - om w a b d - (br t a d - om w a d b + br t b d)) % 8 == 0

def candidates : List (Nat × Nat) :=
  (List.range 2).flatMap fun w => (List.range 8).map fun t => (w, t)

def sols : List (Nat × Nat) := candidates.filter fun p => hexOK p.1 p.2

/-- **Exactly four braided structures:** `q(1) ∈ {1, −1, i, −i}`. -/
theorem braidings : sols = [(0, 0), (0, 4), (1, 2), (1, 6)] := by decide +kernel

/-- **The associator is the square of the braiding**, `ω(1,1,1) = q(1)²` (units of 1/8). -/
theorem twist_is_q_sq : sols.all (fun p => 4 * p.1 % 8 == 2 * p.2 % 8) = true := by decide +kernel

/-- Plain pair: `q(1) = ±1`. -/
def plain (p : Nat × Nat) : Bool := p.2 % 4 == 0

theorem two_plain_two_twisted :
    sols.filter plain = [(0, 0), (0, 4)] ∧ sols.filter (fun p => !plain p) = [(1, 2), (1, 6)] ∧
    (sols.filter plain).all (fun p => p.1 == 0) = true ∧
    (sols.filter (fun p => !plain p)).all (fun p => p.1 == 1) = true := by decide +kernel

/-! ## 3. The twisted associator is not a coboundary (Lemma 0 over ℤ/2) -/

/-- `ω(a,b,c) = abc/2`, in units of 1/2. -/
def ω (a b c : Fin 2) : Int := a.val * b.val * c.val

theorem omega_cocycle : ∀ a b c d : Fin 2,
    (ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c) % 2 = 0 := by
  decide

def cob (β : Fin 2 → Fin 2 → Int) (a b c : Fin 2) : Int :=
  β b c - β (a + b) c + β a (b + c) - β a b

def loop (f : Fin 2 → Fin 2 → Fin 2 → Int) (a c : Fin 2) : Int := f a 0 c + f a 1 c

theorem loop_kills_coboundary (β : Fin 2 → Fin 2 → Int) (a c : Fin 2) : loop (cob β) a c = 0 := by
  match a, c with
  | 0, 0 => simp [loop, cob] <;> omega
  | 0, 1 => simp [loop, cob] <;> omega
  | 1, 0 => simp [loop, cob] <;> omega
  | 1, 1 => simp [loop, cob] <;> omega

theorem loop_omega : loop ω 1 1 = 1 := by decide

/-- **No relabelling removes the twist.** -/
theorem omega_not_coboundary :
    ¬ ∃ β : Fin 2 → Fin 2 → Int, ∀ a b c, (ω a b c - cob β a b c) % 2 = 0 := by
  rintro ⟨β, hβ⟩
  have h0 := hβ 1 0 1
  have h1 := hβ 1 1 1
  have hz := loop_kills_coboundary β 1 1
  have hv := loop_omega
  simp only [loop] at hz hv
  omega

/-- **Over ℚ/ℤ:** no relabelling with rational values removes `ω/2` modulo integers. -/
def cobQ (β : Fin 2 → Fin 2 → Rat) (a b c : Fin 2) : Rat :=
  β b c - β (a + b) c + β a (b + c) - β a b

theorem omega_not_coboundary_Q :
    ¬ ∃ β : Fin 2 → Fin 2 → Rat, ∀ a b c, ∃ m : Int, (ω a b c : Rat) / 2 - cobQ β a b c = m := by
  rintro ⟨β, hβ⟩
  obtain ⟨m0, h0⟩ := hβ 1 0 1
  obtain ⟨m1, h1⟩ := hβ 1 1 1
  have z : cobQ β 1 0 1 + cobQ β 1 1 1 = 0 := by
    simp only [cobQ]
    have : (1 : Fin 2) + 1 = 0 := by decide
    rw [this]; simp; grind
  have p0 : (ω 1 0 1 : Rat) = 0 := by simp [ω]
  have p1 : (ω 1 1 1 : Rat) = 1 := by simp [ω]
  have e : ((2 * (m0 + m1) : Int) : Rat) = 1 := by push_cast; grind
  have : (2 * (m0 + m1) : Int) = 1 := by exact_mod_cast e
  omega

/-! ## 4. The swap exchanges the plain pair with the twisted pair -/

def swap (p : Nat × Nat) : Nat × Nat := ((p.1 + 1) % 2, (p.2 + 2) % 8)

theorem swap_closed : sols.map swap = [(1, 2), (1, 6), (0, 4), (0, 0)] ∧
    (sols.map swap).all (fun p => sols.contains p) = true := by decide +kernel

theorem swap_exchanges : sols.all (fun p => plain (swap p) == !plain p) = true := by decide +kernel

theorem swap_twice : sols.all (fun p => plain (swap (swap p)) == plain p) = true := by
  decide +kernel

/-- Not an involution on the four structures: twice is `(w, t+4)`. -/
theorem swap_sq_not_id : sols.all (fun p => swap (swap p) != p) = true := by decide +kernel

def swap6 (p : Nat × Nat) : Nat × Nat := ((p.1 + 1) % 2, (p.2 + 6) % 8)

/-- `t+6` works as well as `t+2`. -/
theorem swap6_exchanges : sols.all (fun p => sols.contains (swap6 p) && plain (swap6 p) == !plain p)
    = true := by decide +kernel

end Obelisk.Lemma5

#print axioms Obelisk.Lemma5.braidings
#print axioms Obelisk.Lemma5.twist_is_q_sq
#print axioms Obelisk.Lemma5.two_plain_two_twisted
#print axioms Obelisk.Lemma5.omega_cocycle
#print axioms Obelisk.Lemma5.loop_kills_coboundary
#print axioms Obelisk.Lemma5.omega_not_coboundary
#print axioms Obelisk.Lemma5.swap_closed
#print axioms Obelisk.Lemma5.swap_exchanges
#print axioms Obelisk.Lemma5.swap_twice
#print axioms Obelisk.Lemma5.swap_sq_not_id
#print axioms Obelisk.Lemma5.swap6_exchanges
#print axioms Obelisk.Lemma5.omega_not_coboundary_Q
