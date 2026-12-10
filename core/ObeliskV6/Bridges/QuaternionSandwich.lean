import ObeliskV6.Bridges.QuaternionClass
import ObeliskV6.Cited.DijkgraafWitten

/-!
# Join: the `Q₈` class in the sandwich — same twists, every abelian boundary, one boundary fewer

Lean core only. The Dijkgraaf–Witten theory of `Q₈` with cocycle `ω = x ∪ x ∪ y / 2`
(`Bridges.QuaternionClass`) is the SymTFT, and `Vec^{Q₈}_ω` is its Dirichlet boundary. The class
is set against the untwisted theory `D(Q₈)` with boundary `Vec^{Q₈}`. The cited facts are
`Cited.DijkgraafWitten`: Ostrik's classification of module categories, and the twisted 2-cocycles
`β_a` of Coste–Gannon–Ruelle.

**The boundaries.**
* `trivialOn_iff`: for a subgroup `H` of `Q₈`, `ω` is trivial on `H` exactly when `H ≠ Q₈`.
  * Every proper subgroup is abelian (`proper_abelian`), and on abelian subgroups the class is a
    coboundary (`QuaternionClass.abelian_blind`).
  * On `Q₈` it is not (`QuaternionClass.not_coboundary`).
* `untwisted_trivialOn`: without the class, every subgroup is trivial.
* `boundaries` (conditional on Ostrik, Example 2.1), for both theories at once:
  * every abelian subgroup `A` labels a module category of `Vec^{Q₈}_ω` and of `Vec^{Q₈}`;
  * `Q₈` itself labels one of `Vec^{Q₈}` and none of `Vec^{Q₈}_ω`.
  So the two boundaries agree on every abelian (Lagrangian) probe. The one module category that
  tells them apart is the one where all of `Q₈` is gauged, which exists only without the class.

**The twists.** `β_a` is Coste–Gannon–Ruelle's Eq. (5.15) for `ω`.
* `beta_trivial`: for every `a ∈ Q₈` there is a trivialization `ε_a` of `β_a` on `C(a)` with
  `ε_a(a) = 0`, and values in `{0, 1/2}`. Read through their Eq. (5.21), no twist changes: the
  T-matrix of `D^ω(Q₈)` equals that of `D(Q₈)`, sector by sector.
* `central_rigid`: for the central elements `a = ±1`, every trivialization has `ε_a(a) ∈ ℤ`. So
  the twists of the flux sectors `(±1, χ)`, whose centralizer is all of `Q₈`, are unchanged
  whatever labelling is chosen.

So the class is invisible to the anyon twists and to every abelian boundary. It is seen only in
whether the boundary that gauges all of `Q₈` exists. This is a fusion-category fact:
`Vec^{Q₈}_ω` and `Vec^{Q₈}` have the same restriction to every abelian subgroup. Yet the second
has a module category labelled by all of `Q₈`, and the first has none.

Derivation, not formalized: the module category labelled by `(G, ψ)` has one simple object, so it
is a fiber functor, and `Vec^{Q₈}_ω` has none. The Schur multipliers of `Q₈` and of its cyclic
subgroups vanish. So
each admissible `H` carries exactly one `ψ`, and the counts of indecomposable module categories,
and so of gapped boundaries of the two SymTFTs, are `6` and `5`. Since the count is a Morita
invariant, the bulk theories `Z(Vec^{Q₈})` and `Z(Vec^{Q₈}_ω)` are inequivalent, although their
T-matrices agree.
-/
namespace ObeliskV6.Bridges.QuaternionSandwich

open ObeliskV6.Bridges.QuaternionClass
open ObeliskV6.Cited.DijkgraafWitten

/-- The twisted cocycle, as a `ℚ`-valued 3-cochain. -/
def ω : Q → Q → Q → Rat := half c3

/-- Subgroups of `Q₈` as bitmasks. -/
def memQ (s : Fin 256) (g : Q) : Bool := s.val.testBit g.val

def isSub (s : Fin 256) : Bool :=
  memQ s 0 && (List.finRange 8).all fun a => (List.finRange 8).all fun b =>
    !(memQ s a && memQ s b) || memQ s (mul a b)

def isAb (s : Fin 256) : Bool :=
  (List.finRange 8).all fun a => (List.finRange 8).all fun b =>
    !(memQ s a && memQ s b) || decide (mul a b = mul b a)

/-- All of `Q₈`. -/
def full : Fin 256 := ⟨255, by decide⟩

theorem proper_abelian : ∀ s : Fin 256, isSub s = true → s ≠ full → isAb s = true := by
  decide +kernel

theorem full_all : ∀ g : Q, memQ full g = true := by decide

theorem isSub_iff (s : Fin 256) : IsSubgroup (by decide) mul (memQ s) ↔ isSub s = true := by
  simp only [IsSubgroup, isSub, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, forall_const]
  constructor
  · rintro ⟨h0, hm⟩
    refine ⟨h0, fun a b => ?_⟩
    by_cases ha : memQ s a = true
    · by_cases hb : memQ s b = true
      · exact Or.inr (hm a b ha hb)
      · exact Or.inl (Or.inr (by simpa using hb))
    · exact Or.inl (Or.inl (by simpa using ha))
  · rintro ⟨h0, hm⟩
    refine ⟨h0, fun a b ha hb => ?_⟩
    rcases hm a b with (h | h) | h
    · simp [ha] at h
    · simp [hb] at h
    · exact h

theorem δ2_one (η : Q → Q → Rat) (g h k : Q) :
    δ2 mul one η g h k = η h k - η (mul g h) k + η g (mul h k) - η g h := by
  simp [δ2, one]

/-- `ω` is trivial on a subgroup `H` of `Q₈` exactly when `H ≠ Q₈`. -/
theorem trivialOn_iff (s : Fin 256) (hs : isSub s = true) :
    TrivialOn mul ω (memQ s) ↔ s ≠ full := by
  constructor
  · rintro ⟨ψ, hψ⟩ rfl
    apply not_coboundary
    refine ⟨ψ, fun g h k => ?_⟩
    rw [δ2_one]
    exact hψ g h k (full_all g) (full_all h) (full_all k)
  · intro hne
    have hab := proper_abelian s hs hne
    have hA : ∀ a b, memQ s a = true → memQ s b = true → mul a b = mul b a := by
      intro a b ha hb
      simp only [isAb, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_true_eq, forall_const] at hab
      rcases hab a b with (h | h) | h
      · simp [ha] at h
      · simp [hb] at h
      · exact h
    obtain ⟨η, hη⟩ := abelian_blind (memQ s) hA
    refine ⟨η, fun g h k hg hh hk => ?_⟩
    have := hη g h k hg hh hk
    rw [δ2_one] at this
    exact this

/-- Without the class every subgroup is trivial. -/
theorem untwisted_trivialOn (H : Q → Bool) : TrivialOn mul (fun _ _ _ => 0) H :=
  ⟨fun _ _ => 0, fun _ _ _ _ _ _ => ⟨0, by grind⟩⟩

/-- Conditional on Ostrik's Example 2.1 for `Vec^{Q₈}_ω` and for `Vec^{Q₈}`: they agree on every
abelian subgroup, and only the untwisted one has a module category labelled by all of `Q₈`. -/
theorem boundaries (hasT hasU : (Q → Bool) → Prop)
    (hT : ModuleCategories (by decide) mul ω hasT)
    (hU : ModuleCategories (by decide) mul (fun _ _ _ => 0) hasU) :
    (∀ s : Fin 256, isSub s = true → isAb s = true → hasT (memQ s) ∧ hasU (memQ s)) ∧
      hasU (memQ full) ∧ ¬ hasT (memQ full) := by
  have hfull : isSub full = true := by decide
  refine ⟨fun s hs hab => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hne : s ≠ full := by
      rintro rfl
      exact absurd hab (by decide)
    exact ((hT _ ((isSub_iff s).mpr hs)).mpr ((trivialOn_iff s hs).mpr hne))
  · exact (hU _ ((isSub_iff s).mpr hs)).mpr (untwisted_trivialOn _)
  · exact (hU _ ((isSub_iff full).mpr hfull)).mpr (untwisted_trivialOn _)
  · intro h
    exact (trivialOn_iff full hfull).mp ((hT _ ((isSub_iff full).mpr hfull)).mp h) rfl

/-! ## The twists -/

/-- The inverse in `Q₈`: `±1` are their own inverses, and `u⁻¹ = −u` for `u = i, j, k`. -/
def inv (g : Q) : Q := if g.val % 4 = 0 then g else ⟨(g.val + 4) % 8, Nat.mod_lt _ (by decide)⟩

theorem inv_spec : ∀ g : Q, mul g (inv g) = 0 ∧ mul (inv g) g = 0 := by decide

/-- `2 β_a`, mod `2`: the numerators of Eq. (5.15) for `ω = c3 / 2`. -/
def betaNum (a h g : Q) : Nat :=
  c3 a h g + c3 h (mul (inv h) (mul a h)) g + c3 h g (mul (inv (mul h g)) (mul a (mul h g)))

/-- The trivializations, in units of `1/2`: zero except on `C(±k)`. -/
def εnum (a c : Q) : Nat :=
  if a.val = 3 then c.val / 4 else if a.val = 7 then (if c.val = 3 ∨ c.val = 4 then 1 else 0)
  else 0

theorem εnum_check : ∀ a h g : Q, mul h a = mul a h → mul g a = mul a g →
    (betaNum a h g + εnum a h + εnum a g + εnum a (mul h g)) % 2 = 0 := by
  decide +kernel

theorem εnum_self : ∀ a : Q, εnum a a = 0 := by decide

theorem lift_beta (x y z e1 e2 e3 : Nat) (h : (x + y + z + e1 + e2 + e3) % 2 = 0) :
    ∃ m : Int, ((x : Rat) / 2 - (y : Rat) / 2 + (z : Rat) / 2)
      - ((e1 : Rat) / 2 + (e2 : Rat) / 2 - (e3 : Rat) / 2) = m := by
  obtain ⟨q, hq⟩ : ∃ q : Nat, x + y + z + e1 + e2 + e3 = 2 * q :=
    ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm⟩
  refine ⟨(q : Int) - y - e1 - e2, ?_⟩
  have hq' := congrArg (fun z : Nat => (z : Rat)) hq
  push_cast at hq' ⊢
  grind

/-- For every `a`, `β_a` is a coboundary on `C(a)` with `ε_a(a) = 0`. -/
theorem beta_trivial (a : Q) : ∃ ε : Q → Rat, ε a = 0 ∧
    ∀ h g : Q, mul h a = mul a h → mul g a = mul a g →
      ∃ m : Int, cgrBeta mul inv ω a h g - (ε h + ε g - ε (mul h g)) = m := by
  refine ⟨fun c => (εnum a c : Rat) / 2, by simp only [εnum_self]; grind, fun h g hh hg => ?_⟩
  have := lift_beta _ _ _ _ _ _ (εnum_check a h g hh hg)
  simpa [cgrBeta, ω, half, betaNum] using this

theorem beta_central_zero : ∀ h g : Q, betaNum 0 h g % 2 = 0 ∧ betaNum 4 h g % 2 = 0 := by
  decide +kernel

/-- Every trivialization of `β_a` for central `a` with `β_a ≡ 0` is a homomorphism modulo `ℤ`; at
`−1 = k²` it is an integer. -/
theorem central_rigid (a : Q) (ha : a = 0 ∨ a = 4) (ε : Q → Rat)
    (hε : ∀ h g : Q, ∃ m : Int, cgrBeta mul inv ω a h g - (ε h + ε g - ε (mul h g)) = m) :
    ∃ m : Int, ε a = m := by
  have hom : ∀ h g : Q, ∃ z : Int, ε h + ε g - ε (mul h g) = z := by
    intro h g
    obtain ⟨m, hm⟩ := hε h g
    have hb : ∃ k : Int, cgrBeta mul inv ω a h g = k := by
      have hp : betaNum a h g % 2 = 0 := by
        rcases ha with rfl | rfl
        · exact (beta_central_zero h g).1
        · exact (beta_central_zero h g).2
      obtain ⟨k, hk⟩ := lift_beta (c3 a h g) (c3 h (mul (inv h) (mul a h)) g)
        (c3 h g (mul (inv (mul h g)) (mul a (mul h g)))) 0 0 0 (by simpa [betaNum] using hp)
      exact ⟨k, by simp only [cgrBeta, ω, half]; push_cast at hk; grind⟩
    obtain ⟨k, hk⟩ := hb
    exact ⟨k - m, by push_cast; grind⟩
  obtain ⟨z0, h0⟩ := hom 0 0
  obtain ⟨z1, h1⟩ := hom 1 5
  obtain ⟨z2, h2⟩ := hom 2 6
  obtain ⟨z3, h3⟩ := hom 1 2
  obtain ⟨z4, h4⟩ := hom 5 6
  obtain ⟨z5, h5⟩ := hom 3 3
  have e0 : mul 0 0 = 0 := by decide
  have e1 : mul 1 5 = 0 := by decide
  have e2 : mul 2 6 = 0 := by decide
  have e3 : mul 1 2 = 3 := by decide
  have e4 : mul 5 6 = 3 := by decide
  have e5 : mul 3 3 = 4 := by decide
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5
  rcases ha with rfl | rfl
  · exact ⟨z0, by grind⟩
  · exact ⟨z1 + z2 + 2 * z0 - z3 - z4 - z5, by push_cast; grind⟩

end ObeliskV6.Bridges.QuaternionSandwich
