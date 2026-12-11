import ObeliskV6.Bridges.MirrorFlux

/-!
# Which fluxes see the mirror twist?

For every flux g of the same D₈ theory, compute the slant on its own centralizer.
The nonidentity Klein elements have nontrivial slant; for every other element
the chosen slant representative is identically zero on the centralizer.
-/
namespace ObeliskV6.Bridges.MirrorFluxSectors
open ObeliskV6.Bridges.MirrorExtension ObeliskV6.Bridges.MirrorTwoCategory

/-- Alternating insertion, interpreted on triples commuting with the flux. -/
def insertFlux (g a b c : D) : Int :=
  pt g a b c - pt a g b c + pt a b g c - pt a b c g

/-- Centralizer of the flux. -/
def cent (g : D) : List D := allD.filter (fun a => mul g a == mul a g)

/-- Nonidentity elements of the Klein subgroup. -/
def detects (g : D) : Bool := !g.2 && (g.1.1 || g.1.2)

/-- Vanishing in rational phases modulo integers on this centralizer. The
rational cochain may be extended arbitrarily outside the centralizer. -/
def trivial (g : D) : Prop := ∃ B : D → D → Rat, ∀ a ∈ cent g, ∀ b ∈ cent g, ∀ c ∈ cent g,
  ∃ n : Int, (insertFlux g a b c : Rat) / 2 - MirrorFlux.cob B a b c = n

private theorem memD (a : D) : a ∈ allD := by simpa using allD_complete a

/-- Each insertion satisfies the 3-cocycle identity on its own centralizer. -/
theorem cocycle (g a b c d : D) (ha : a ∈ cent g) (hb : b ∈ cent g)
    (hc : c ∈ cent g) (hd : d ∈ cent g) : d4 (insertFlux g) a b c d % 2 = 0 := by
  have h : allD.all (fun g => (cent g).all (fun a => (cent g).all (fun b =>
    (cent g).all (fun c => (cent g).all fun d => d4 (insertFlux g) a b c d % 2 == 0)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h g (memD g) a ha b hb c hc d hd

/-- The undetected sectors already vanish at the level of the chosen cochain. -/
theorem zero_cochain (g : D) (hg : detects g = false) (a b c : D) (ha : a ∈ cent g)
    (hb : b ∈ cent g) (hc : c ∈ cent g) : insertFlux g a b c = 0 := by
  have h : allD.all (fun g => detects g || (cent g).all (fun a => (cent g).all (fun b =>
    (cent g).all fun c => insertFlux g a b c == 0))) = true := by decide +kernel
  have hh := (List.all_eq_true.mp h) g (memD g)
  simp only [hg, Bool.false_or, List.all_eq_true, beq_iff_eq] at hh
  exact hh a ha b hb c hc

private def u (g : D) : D := if g.1.2 then iota (true,false) else iota (false,true)

/-- Exact detection criterion, with no normalization assumption on the coboundary. -/
theorem trivial_iff (g : D) : trivial g ↔ detects g = false := by
  constructor
  · rintro ⟨B,h⟩
    cases hg : detects g with
    | false => rfl
    | true =>
      have cert : ∀ g : D, detects g = true → u g ∈ cent g ∧ one ∈ cent g ∧
          mul (u g) (u g) = one ∧ mul one (u g) = u g ∧ mul (u g) one = u g ∧
          (insertFlux g (u g) (u g) (u g) + insertFlux g (u g) one (u g)) % 2 = 1 := by
        rintro ⟨⟨a,b⟩,t⟩; cases a <;> cases b <;> cases t <;> decide
      obtain ⟨hu,ho,h2,hl,hr,hodd⟩ := cert g hg
      obtain ⟨n,hn⟩ := h _ hu _ hu _ hu
      obtain ⟨m,hm⟩ := h _ hu _ ho _ hu
      simp only [MirrorFlux.cob,h2,hl,hr] at hn hm
      have e : ((insertFlux g (u g) (u g) (u g) + insertFlux g (u g) one (u g) : Int) : Rat) =
          ((2 * (n + m) : Int) : Rat) := by push_cast; grind
      have he := Rat.intCast_inj.mp e
      omega
  · intro hg
    refine ⟨fun _ _ => 0, ?_⟩
    intro a ha b hb c hc
    refine ⟨0, ?_⟩
    rw [zero_cochain g hg a b c ha hb hc]
    change (0 : Rat) / 2 - (0 - 0 + 0 - 0) = 0
    grind

end ObeliskV6.Bridges.MirrorFluxSectors
