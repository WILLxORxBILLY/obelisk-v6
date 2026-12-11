import ObeliskV6.Bridges.MirrorFluxSectors

/-!
# Gapped boundaries of the mirror theory: anomaly and flux on each subgroup

Lean core only. Closes the subgroup-level part of the join named at the end of
`Bridges.MirrorTwoCategory`: for the `D₈` theory with `π̃ = pt/2` (`MirrorTwoCategory.pt`),
which subgroups `L ≤ D₈` carry a trivialisation of `π̃|_L` over `ℚ/ℤ`, and on those that do, which
fluxes keep a nonzero slant.

**Proved.**
* `subgroups_complete`: a subset of `D₈` (encoded as an 8-bit mask, bit `4t + 2k₁ + k₂`) that
  contains `1` and is closed under multiplication is one of exactly ten masks `subMasks`.
* `conjugacy_classes`: those ten fall into eight `D₈`-conjugacy classes. The only two merges are
  `⟨X⟩ ~ ⟨Z⟩` and `⟨m⟩ ~ ⟨XZ·m⟩`.
* `trivialised` / `trivialised_Q`: on each of the eight subgroups in `freeMasks` (`{e}`, the five
  of order two, the cyclic `C₄ = ⟨X·m⟩` and the mirror Klein group `⟨XZ, m⟩`) an explicit integer
  3-cochain `beta` gives `pt ≡ δ beta (mod 2)`, hence `π̃|_L = δ(beta/2)` modulo integers.
  `beta` is zero except on `C₄` (24 triples, `C4support`); on the other seven `pt` already
  vanishes as a cochain.
* `K_obstructed`, `D8_obstructed`: on `K = ⟨X, Z⟩` and on `D₈` no rational 3-cochain (on all of
  `D₈`, normalised or not) trivialises `π̃` modulo integers. Witness: the eight-term cycle of the
  loop sum `Cocycles.Z2xZ2.J` at `(X, Z)`, which annihilates every coboundary and gives `1/2`.
* `boundary_fluxes_vanish`: on every anomaly-free `L` and every flux `g ∈ L`, the slant
  `ι_g π̃`, restricted to the centraliser of `g` in `L`, is a coboundary over `ℚ/ℤ`, with the explicit
  2-cochain `eta L g` (the slant of `beta`).

**Reading against `MirrorFluxSectors`.** In the full centraliser in `D₈` the fluxes `X`, `Z`, `XZ`
detect the twist (`MirrorFluxSectors.trivial_iff`). The witness for `XZ` pairs it with `X`; no
anomaly-free subgroup contains a nonidentity Klein flux together with a partner that detects it, and
the two subgroups that would (`K`, `D₈`) are exactly the obstructed ones. So the detection happens
only in the bulk: every boundary that can be condensed sees zero flux slant.

**Not proved here.** That the gapped boundaries of the `D₈` Dijkgraaf–Witten theory are labelled
by pairs `(L, trivialisation)` up to conjugacy is the standard group-theoretical classification; it
is not cited in this repository, and nothing here depends on it. Under it, the eight anomaly-free
subgroups give six conjugacy classes of boundary supports (`SwapGappedBoundaries.six_classes`), with `H²`-torsor choices not counted.
-/
namespace ObeliskV6.Bridges.MirrorGappedBoundaries

open ObeliskV6.Bridges.MirrorExtension
open ObeliskV6.Bridges.MirrorTwoCategory (pt conj)
open ObeliskV6.Bridges.MirrorFluxSectors (insertFlux)

/-- Bit position of an element: `4t + 2k₁ + k₂`. -/
def idx (x : D) : Nat := (if x.2 then 4 else 0) + (if x.1.1 then 2 else 0) + (if x.1.2 then 1 else 0)

def memM (m : Nat) (x : D) : Bool := Nat.testBit m (idx x)

def isSub (m : Nat) : Bool :=
  memM m one && allD.all (fun a => allD.all fun b => !memM m a || !memM m b || memM m (mul a b))

def subMasks : List Nat := [1, 3, 5, 9, 15, 17, 105, 129, 153, 255]

/-- **The ten subgroups.** -/
theorem subgroups_complete : (List.range 256).filter isSub = subMasks := by decide +kernel

/-- The subgroup as a list of elements. -/
def L (m : Nat) : List D := allD.filter (memM m)

def conjM (g : D) (m : Nat) : Nat := (L m).foldl (fun acc x => acc ||| (1 <<< idx (conj g x))) 0

/-- Smallest mask in the conjugacy class. -/
def rep (m : Nat) : Nat := (allD.map fun g => conjM g m).foldl min m

/-- **Eight conjugacy classes**, with representatives `1, 3, 9, 15, 17, 105, 153, 255`. -/
theorem conjugacy_classes :
    (subMasks.map rep).eraseDups = [1, 3, 9, 15, 17, 105, 153, 255] ∧
    rep 5 = 3 ∧ rep 129 = 17 := by decide +kernel

def freeMasks : List Nat := [1, 3, 5, 9, 17, 105, 129, 153]

theorem free_and_obstructed : subMasks.filter (fun m => !freeMasks.contains m) = [15, 255] ∧
    freeMasks.all subMasks.contains = true := by decide

/-- The 24 triples of the trivialising cochain on `C₄ = ⟨X·m⟩` (mask 105). -/
def C4support : List (D × D × D) := [
    (((false, false), false), ((false, false), false), ((false, true), true)),
    (((false, false), false), ((false, false), false), ((true, true), false)),
    (((false, false), false), ((false, true), true), ((true, false), true)),
    (((false, false), false), ((false, true), true), ((true, true), false)),
    (((false, false), false), ((true, false), true), ((true, false), true)),
    (((false, false), false), ((true, false), true), ((true, true), false)),
    (((false, false), false), ((true, true), false), ((false, true), true)),
    (((false, false), false), ((true, true), false), ((true, true), false)),
    (((false, true), true), ((false, false), false), ((false, true), true)),
    (((false, true), true), ((false, false), false), ((true, true), false)),
    (((false, true), true), ((true, false), true), ((false, true), true)),
    (((false, true), true), ((true, false), true), ((true, true), false)),
    (((false, true), true), ((true, true), false), ((false, true), true)),
    (((false, true), true), ((true, true), false), ((true, true), false)),
    (((true, false), true), ((false, false), false), ((false, true), true)),
    (((true, false), true), ((false, false), false), ((true, true), false)),
    (((true, false), true), ((false, true), true), ((false, true), true)),
    (((true, false), true), ((false, true), true), ((true, true), false)),
    (((true, false), true), ((true, false), true), ((false, true), true)),
    (((true, false), true), ((true, false), true), ((true, true), false)),
    (((true, true), false), ((false, false), false), ((false, true), true)),
    (((true, true), false), ((false, false), false), ((true, true), false)),
    (((true, true), false), ((false, true), true), ((false, true), true)),
    (((true, true), false), ((false, true), true), ((true, true), false))]

/-- The trivialising 3-cochain, in units of `1/2`. -/
def beta (m : Nat) (a b c : D) : Int := if m == 105 && C4support.contains (a, b, c) then 1 else 0

private theorem memD (a : D) : a ∈ allD := by simpa using allD_complete a

/-- **Trivialisation mod 2** on each anomaly-free subgroup. -/
theorem trivialised : ∀ m ∈ freeMasks, ∀ a ∈ L m, ∀ b ∈ L m, ∀ c ∈ L m, ∀ d ∈ L m,
    (pt a b c d - d4 (beta m) a b c d) % 2 = 0 := by
  have h : freeMasks.all (fun m => (L m).all fun a => (L m).all fun b => (L m).all fun c =>
      (L m).all fun d => (pt a b c d - d4 (beta m) a b c d) % 2 == 0) = true := by decide +kernel
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h

/-- Rational 3-coboundary on `D₈`, no normalisation. -/
def cob4Q (B : D → D → D → Rat) (a b c d : D) : Rat :=
  B b c d - B (mul a b) c d + B a (mul b c) d - B a b (mul c d) + B a b c

/-- **Anomaly-free over `ℚ/ℤ`.** -/
theorem trivialised_Q (m : Nat) (hm : m ∈ freeMasks) : ∃ B : D → D → D → Rat,
    ∀ a ∈ L m, ∀ b ∈ L m, ∀ c ∈ L m, ∀ d ∈ L m, ∃ n : Int,
      (pt a b c d : Rat) / 2 - cob4Q B a b c d = n := by
  refine ⟨fun a b c => (beta m a b c : Rat) / 2, ?_⟩
  intro a ha b hb c hc d hd
  obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero (trivialised m hm a ha b hb c hc d hd)
  refine ⟨n, ?_⟩
  have e : ((pt a b c d - d4 (beta m) a b c d : Int) : Rat) = ((2 * n : Int) : Rat) := by rw [hn]
  simp only [cob4Q, d4] at e ⊢
  push_cast at e ⊢
  grind

/-- **`K = ⟨X, Z⟩` is obstructed** over `ℚ/ℤ`. -/
theorem K_obstructed : ¬ ∃ B : D → D → D → Rat, ∀ a b c d : D, memM 15 a = true →
    memM 15 b = true → memM 15 c = true → memM 15 d = true → ∃ n : Int,
      (pt a b c d : Rat) / 2 - cob4Q B a b c d = n := by
  rintro ⟨B, H⟩
  obtain ⟨n0, h0⟩ := H ((true, false), false) ((false, true), false) ((false, false), false) ((false, true), false) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n1, h1⟩ := H ((false, true), false) ((true, false), false) ((false, false), false) ((false, true), false) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n2, h2⟩ := H ((false, true), false) ((false, false), false) ((true, false), false) ((false, true), false) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n3, h3⟩ := H ((false, true), false) ((false, false), false) ((false, true), false) ((true, false), false) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n4, h4⟩ := H ((true, false), false) ((false, true), false) ((false, true), false) ((false, true), false) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n5, h5⟩ := H ((false, true), false) ((true, false), false) ((false, true), false) ((false, true), false) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n6, h6⟩ := H ((false, true), false) ((false, true), false) ((true, false), false) ((false, true), false) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n7, h7⟩ := H ((false, true), false) ((false, true), false) ((false, true), false) ((true, false), false) (by decide) (by decide) (by decide) (by decide)
  rw [show pt ((true, false), false) ((false, true), false) ((false, false), false) ((false, true), false) = 0 by decide] at h0
  rw [show pt ((false, true), false) ((true, false), false) ((false, false), false) ((false, true), false) = 0 by decide] at h1
  rw [show pt ((false, true), false) ((false, false), false) ((true, false), false) ((false, true), false) = 0 by decide] at h2
  rw [show pt ((false, true), false) ((false, false), false) ((false, true), false) ((true, false), false) = 0 by decide] at h3
  rw [show pt ((true, false), false) ((false, true), false) ((false, true), false) ((false, true), false) = 1 by decide] at h4
  rw [show pt ((false, true), false) ((true, false), false) ((false, true), false) ((false, true), false) = 0 by decide] at h5
  rw [show pt ((false, true), false) ((false, true), false) ((true, false), false) ((false, true), false) = 0 by decide] at h6
  rw [show pt ((false, true), false) ((false, true), false) ((false, true), false) ((true, false), false) = 0 by decide] at h7
  simp only [cob4Q, mul, ObeliskV6.Cocycles.Z2xZ2.add, sw, Bool.xor_true, Bool.xor_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false] at h0 h1 h2 h3 h4 h5 h6 h7
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7
  have e : ((n0 : Rat) - n1 + n2 - n3 + n4 - n5 + n6 - n7) = 1 / 2 := by
    rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]; grind
  have e2 : ((2 * (n0 - n1 + n2 - n3 + n4 - n5 + n6 - n7) : Int) : Rat) = ((1 : Int) : Rat) := by
    push_cast; rw [e]; grind
  have e' := Rat.intCast_inj.mp e2
  omega

/-- **`D₈` is obstructed**, by restriction to `K`. -/
theorem D8_obstructed : ¬ ∃ B : D → D → D → Rat, ∀ a b c d : D, memM 255 a = true →
    memM 255 b = true → memM 255 c = true → memM 255 d = true → ∃ n : Int,
      (pt a b c d : Rat) / 2 - cob4Q B a b c d = n := by
  rintro ⟨B, H⟩
  have all255 : ∀ x : D, memM 255 x = true := by
    rintro ⟨⟨a, b⟩, t⟩; cases a <;> cases b <;> cases t <;> decide
  exact K_obstructed ⟨B, fun a b c d _ _ _ _ => H a b c d (all255 a) (all255 b) (all255 c) (all255 d)⟩

/-- Centraliser of `g` in `L m`. -/
def centL (m : Nat) (g : D) : List D := (L m).filter (fun a => mul g a == mul a g)

/-- The slant of `beta`: the 2-cochain trivialising the flux. -/
def eta (m : Nat) (g a b : D) : Int := beta m g a b - beta m a g b + beta m a b g

theorem flux_mod2 : ∀ m ∈ freeMasks, ∀ g ∈ L m, ∀ a ∈ centL m g, ∀ b ∈ centL m g,
    ∀ c ∈ centL m g, (insertFlux g a b c - d3 (eta m g) a b c) % 2 = 0 := by
  have h : freeMasks.all (fun m => (L m).all fun g => (centL m g).all fun a =>
      (centL m g).all fun b => (centL m g).all fun c =>
        (insertFlux g a b c - d3 (eta m g) a b c) % 2 == 0) = true := by decide +kernel
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h

/-- **On every anomaly-free boundary every flux slant vanishes** over `ℚ/ℤ`. -/
theorem boundary_fluxes_vanish (m : Nat) (hm : m ∈ freeMasks) (g : D) (hg : g ∈ L m) :
    ∃ B : D → D → Rat, ∀ a ∈ centL m g, ∀ b ∈ centL m g, ∀ c ∈ centL m g, ∃ n : Int,
      (insertFlux g a b c : Rat) / 2 - MirrorFlux.cob B a b c = n := by
  refine ⟨fun a b => (eta m g a b : Rat) / 2, ?_⟩
  intro a ha b hb c hc
  obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero (flux_mod2 m hm g hg a ha b hb c hc)
  refine ⟨n, ?_⟩
  have e : ((insertFlux g a b c - d3 (eta m g) a b c : Int) : Rat) = ((2 * n : Int) : Rat) := by
    rw [hn]
  simp only [MirrorFlux.cob, d3] at e ⊢
  push_cast at e ⊢
  grind

end ObeliskV6.Bridges.MirrorGappedBoundaries
