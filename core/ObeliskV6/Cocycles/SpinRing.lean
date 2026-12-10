/-!
# Cocycles — spin structures on a path and on a ring: one and two

Lean core only. Bits on edges, `xor`, finite recursion.

A spin structure on a one-dimensional region is a ℤ/2 cohomology class: bits on the edges, two
assignments being the same structure when they differ by the coboundary `v i ⊕ v (i + 1)` of bits
on the sites (a change of frame at each site). Its round-trip `xor` is its *holonomy*: the sign a
fermion picks up going once round.

**Proved.**
* `path_one`: on a path of `m` sites every edge assignment is a coboundary: one spin structure.
* `ring_coboundary_iff`: on a ring of `m ≥ 1` sites an edge assignment is a coboundary exactly
  when its holonomy is `0`.
* `ring_same_iff`: two assignments are the same spin structure exactly when their holonomies are
  equal; `ring_two`: both holonomies occur. So a ring carries exactly two spin structures. They
  are named here by holonomy only, `false` and `true`; which one is called periodic for a fermion
  is a convention this module does not fix.
* `sum_over_structures`: summing a function over both holonomies is the same as summing over the
  two coboundary classes, and it is invariant under the flip of holonomy: the sum over spin
  structures does not depend on which one is called the reference. This is the finite form of
  bosonization: a fermionic quantity becomes bosonic by summing over the spin structure, which is
  a change of boundary condition round the ring.

**Reading (declared, not proved here).** Count spin structures by region, with each region
replaced by a graph of the same shape: the interior of the boundary is contractible (a path):
one; the exterior wraps the axis, because the point `A` lies in neither field (a ring): two; the
boundary surface itself, punctured at `A`, also wraps the axis: two. So `1, 2, 2`. The earlier
words "fermions interior, bosons exterior" are this count: only on the exterior is there a
choice of sign round `A` to sum over. The choice of graph for each region is the declared
structure; that the regions have these shapes is in `Obelisk/Geometry.lean`'s description of the
body and is not restated here.

Sources: whole-picture synthesis of 9 Dec 2026 (dots 7); v3 seat-07 report §2 (the sign of the
eigen-frame as a ℤ/2 flux along the axis, its twisted sector half-integer).
-/
namespace ObeliskV6.Cocycles.SpinRing

/-- `⊕_{i < k} e i`. -/
def xorTo (e : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xorTo e k ^^ e k

/-- The prefix potential: `v 0 = 0`, `v (i + 1) = v i ⊕ e i`. -/
def prefixPot (e : Nat → Bool) (i : Nat) : Bool := xorTo e i

/-- On a path of `m` sites (edges `i → i + 1`, `i + 1 < m`) every edge assignment is the coboundary
of its prefix: one spin structure. -/
theorem path_one (e : Nat → Bool) (m : Nat) :
    ∃ v : Nat → Bool, ∀ i, i + 1 < m → e i = (v i ^^ v (i + 1)) := by
  refine ⟨prefixPot e, fun i _ => ?_⟩
  show e i = (xorTo e i ^^ (xorTo e i ^^ e i))
  cases xorTo e i <;> cases e i <;> rfl

/-- Holonomy round a ring of `m` sites. -/
def holonomy (e : Nat → Bool) (m : Nat) : Bool := xorTo e m

/-- Edge `i` of the ring joins site `i` to site `i + 1 mod m`. -/
def RingCoboundary (e : Nat → Bool) (m : Nat) : Prop :=
  ∃ v : Nat → Bool, ∀ i, i < m → e i = (v i ^^ v ((i + 1) % m))

theorem xorTo_telescope (v : Nat → Bool) : ∀ k, xorTo (fun i => v i ^^ v (i + 1)) k = (v 0 ^^ v k)
  | 0 => by cases v 0 <;> rfl
  | k + 1 => by
      show (xorTo _ k ^^ (v k ^^ v (k + 1))) = (v 0 ^^ v (k + 1))
      rw [xorTo_telescope v k]
      cases v 0 <;> cases v k <;> cases v (k + 1) <;> rfl

theorem xorTo_congr (e f : Nat → Bool) : ∀ k, (∀ i, i < k → e i = f i) → xorTo e k = xorTo f k
  | 0, _ => rfl
  | k + 1, h => by
      show (xorTo e k ^^ e k) = (xorTo f k ^^ f k)
      rw [xorTo_congr e f k (fun i hi => h i (by omega)), h k (by omega)]

theorem xorTo_xor (e f : Nat → Bool) : ∀ k, xorTo (fun i => e i ^^ f i) k = (xorTo e k ^^ xorTo f k)
  | 0 => rfl
  | k + 1 => by
      show (xorTo _ k ^^ (e k ^^ f k)) = ((xorTo e k ^^ e k) ^^ (xorTo f k ^^ f k))
      rw [xorTo_xor e f k]
      cases xorTo e k <;> cases xorTo f k <;> cases e k <;> cases f k <;> rfl

/-- **On a ring, coboundary is zero holonomy.** -/
theorem ring_coboundary_iff (e : Nat → Bool) (m : Nat) (hm : 0 < m) :
    RingCoboundary e m ↔ holonomy e m = false := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  constructor
  · rintro ⟨v, hv⟩
    unfold holonomy
    show (xorTo e k ^^ e k) = false
    have hfirst : xorTo e k = xorTo (fun i => v i ^^ v (i + 1)) k :=
      xorTo_congr _ _ k (fun i hi => by rw [hv i (by omega), Nat.mod_eq_of_lt (by omega)])
    have hlast : e k = (v k ^^ v 0) := by
      rw [hv k (by omega)]; simp
    rw [hfirst, xorTo_telescope, hlast]
    cases v 0 <;> cases v k <;> rfl
  · intro h
    unfold holonomy at h
    refine ⟨prefixPot e, fun i hi => ?_⟩
    by_cases hik : i < k
    · rw [Nat.mod_eq_of_lt (by omega)]
      show e i = (xorTo e i ^^ (xorTo e i ^^ e i))
      cases xorTo e i <;> cases e i <;> rfl
    · have hi' : i = k := by omega
      subst hi'
      have hmod : (i + 1) % (i + 1) = 0 := Nat.mod_self _
      rw [hmod]
      show e i = (xorTo e i ^^ false)
      have h' : (xorTo e i ^^ e i) = false := h
      revert h'
      cases xorTo e i <;> cases e i <;> simp

/-- Two edge assignments are the same spin structure exactly when their holonomies agree. -/
theorem ring_same_iff (e f : Nat → Bool) (m : Nat) (hm : 0 < m) :
    RingCoboundary (fun i => e i ^^ f i) m ↔ holonomy e m = holonomy f m := by
  rw [ring_coboundary_iff _ m hm]
  unfold holonomy
  rw [xorTo_xor]
  cases xorTo e m <;> cases xorTo f m <;> simp

/-- The all-zero assignment and the assignment with one marked edge. -/
def marked (i : Nat) : Bool := i == 0

/-- **A ring carries exactly two spin structures**: both holonomies occur. -/
theorem ring_two (m : Nat) (hm : 0 < m) :
    holonomy (fun _ => false) m = false ∧ holonomy marked m = true := by
  constructor
  · unfold holonomy
    induction m with
    | zero => rfl
    | succ k ih => show (xorTo _ k ^^ false) = false; cases k with
      | zero => rfl
      | succ j => rw [ih (by omega)]; rfl
  · unfold holonomy
    induction m with
    | zero => omega
    | succ k ih =>
      show (xorTo marked k ^^ marked k) = true
      cases k with
      | zero => rfl
      | succ j =>
        rw [ih (by omega)]
        rfl

/-- **Summing over spin structures.** For any function `g` of the holonomy, the sum over both
structures is unchanged when the reference structure is flipped. -/
theorem sum_over_structures (g : Bool → Int) (s : Bool) :
    g (false ^^ s) + g (true ^^ s) = g false + g true := by
  cases s <;> simp [Int.add_comm]

end ObeliskV6.Cocycles.SpinRing
