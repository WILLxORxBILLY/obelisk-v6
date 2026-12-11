import ObeliskV6.Bridges.MirrorTwoCategory

/-!
# Central XZ flux of the mirror extension

Use the same group and twist as `MirrorTwoCategory`. In units of one half the
alternating insertion at the central element XZ is a nontrivial 3-cocycle,
although the 4-cocycle itself restricts to zero on the subgroup it generates.
This computes cochains, not a classification of objects in the centre.
-/
namespace ObeliskV6.Bridges.MirrorFlux

open ObeliskV6.Bridges.MirrorExtension ObeliskV6.Bridges.MirrorTwoCategory

private def z : D := iota (true, true)
private def u : D := iota (true, false)

/-- Alternating insertion of XZ into the four slots of `pt`, in half units. -/
def flux (a b c : D) : Int := pt z a b c - pt a z b c + pt a b z c - pt a b c z

private theorem memD (a : D) : a ∈ allD := by simpa using allD_complete a

/-- The flux factors into the parity-plus-mirror character and two parity characters. -/
theorem flux_formula (a b c : D) : flux a b c % 2 = ((x a + bv a.2) * x b * x c) % 2 := by
  have h : allD.all (fun a => allD.all (fun b => allD.all fun c =>
    flux a b c % 2 == ((x a + bv a.2) * x b * x c) % 2)) = true := by decide +kernel
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h a (memD a) b (memD b) c (memD c)

/-- Dividing `flux` by two gives a cocycle modulo integers. -/
theorem flux_cocycle (a b c d : D) : d4 flux a b c d % 2 = 0 := by
  have h : allD.all (fun a => allD.all (fun b => allD.all (fun c => allD.all fun d =>
    d4 flux a b c d % 2 == 0))) = true := by decide +kernel
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h a (memD a) b (memD b) c (memD c) d (memD d)

/-- Inhomogeneous rational 2-cochain differential; no normalization is assumed. -/
def cob (B : D → D → Rat) (a b c : D) : Rat :=
  B b c - B (mul a b) c + B a (mul b c) - B a b

/-- The bar cycle [X|X|X] + [X|1|X] detects the flux modulo integers. -/
theorem flux_not_coboundary : ¬ ∃ B : D → D → Rat, ∀ a b c, ∃ n : Int,
    (flux a b c : Rat) / 2 - cob B a b c = n := by
  rintro ⟨B, h⟩
  obtain ⟨n, hn⟩ := h u u u
  obtain ⟨m, hm⟩ := h u one u
  rw [show flux u u u = -1 by decide] at hn
  rw [show flux u one u = 0 by decide] at hm
  simp only [cob, show mul u u = one by decide, show mul u one = u by decide,
    show mul one u = u by decide] at hn hm
  have e : ((2 * (n + m) + 1 : Int) : Rat) = ((0 : Int) : Rat) := by push_cast; grind
  have e' : 2 * (n + m) + 1 = 0 := Rat.intCast_inj.mp e
  omega

end ObeliskV6.Bridges.MirrorFlux
