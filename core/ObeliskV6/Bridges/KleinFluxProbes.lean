import ObeliskV6.Bridges.MirrorFlux

/-! # Two ordered probes recover a Klein flux

We present H³(K; ℚ/ℤ) by integer half-unit cocycles and arbitrary rational
coboundaries modulo integers on the classes under study. `same` is equality
of the represented classes; no assertion that every class is in the image.
-/
namespace ObeliskV6.Bridges.KleinFluxProbes
open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.MirrorExtension (iota)
open ObeliskV6.Bridges.MirrorTwoCategory (pt)

abbrev Co := G → G → G → Int

def F (g : G) : Co := slant (fun a b c d => pt (iota a) (iota b) (iota c) (iota d)) g

def probe (f : Co) (k : G) : Int := (f k zero k + f k k k) % 2

def decode (f : Co) : G := (probe f (false,true) == 1, probe f (true,false) == 1)

def same (f h : Co) : Prop := ∃ B : G → G → Rat, ∀ a b c, ∃ n : Int,
  ((f a b c - h a b c : Int) : Rat) / 2 - (B b c - B (add a b) c + B a (add b c) - B a b) = n

private theorem mem (g : G) : g ∈ allG := by obtain ⟨p,q⟩ := g; cases p <;> cases q <;> decide

theorem cocycle (g a b c d : G) : (F g b c d - F g (add a b) c d + F g a (add b c) d -
    F g a b (add c d) + F g a b c) % 2 = 0 := by
  have h : allG.all (fun g => allG.all (fun a => allG.all (fun b => allG.all (fun c => allG.all fun d =>
    (F g b c d - F g (add a b) c d + F g a (add b c) d - F g a b (add c d) + F g a b c) % 2 == 0)))) = true := by decide +kernel
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h g (mem g) a (mem a) b (mem b) c (mem c) d (mem d)

/-- A change of rational cochain representative preserves every probe bit. -/
theorem probe_invariant {f h : Co} (e : same f h) (k : G) : probe f k = probe h k := by
  obtain ⟨B,H⟩ := e
  obtain ⟨m,hm⟩ := H k zero k
  obtain ⟨n,hn⟩ := H k k k
  have hk : add k k = zero ∧ add k zero = k ∧ add zero k = k := by
    obtain ⟨p,q⟩ := k; cases p <;> cases q <;> decide
  simp only [hk.1,hk.2.1,hk.2.2] at hm hn
  have he : ((f k zero k - h k zero k + (f k k k - h k k k) : Int) : Rat) =
      ((2 * (m+n) : Int) : Rat) := by push_cast; grind
  have := Rat.intCast_inj.mp he
  unfold probe
  omega

theorem decode_flux (g : G) : decode (F g) = g := by
  obtain ⟨p,q⟩ := g; cases p <;> cases q <;> decide

/-- The split injection stated directly on representatives modulo rational coboundaries. -/
theorem injective_classes {g h : G} (e : same (F g) (F h)) : g = h := by
  rw [← decode_flux g, ← decode_flux h]
  unfold decode
  rw [probe_invariant e, probe_invariant e]

/-- Addition of fluxes corresponds to addition of the cocycles modulo integers. -/
theorem additive (g h : G) : same (F (add g h)) (fun a b c => F g a b c + F h a b c) := by
  have hh : allG.all (fun g => allG.all (fun h => allG.all (fun a => allG.all (fun b => allG.all fun c =>
    (F (add g h) a b c - (F g a b c + F h a b c)) % 2 == 0)))) = true := by decide +kernel
  simp only [List.all_eq_true, beq_iff_eq] at hh
  refine ⟨fun _ _ => 0, ?_⟩
  intro a b c
  let v := F (add g h) a b c - (F g a b c + F h a b c)
  have hv : v % 2 = 0 := hh g (mem g) h (mem h) a (mem a) b (mem b) c (mem c)
  refine ⟨v / 2, ?_⟩
  have he : v = 2 * (v / 2) := by omega
  have hr := congrArg (fun i : Int => (i : Rat)) he
  change (v : Rat) / 2 - (0 - 0 + 0 - 0) = _
  push_cast at hr
  grind

end ObeliskV6.Bridges.KleinFluxProbes
