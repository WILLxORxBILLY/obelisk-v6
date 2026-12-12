import ObeliskV6.Analysis.Information.MemoryBisector

/-!
# The mirror defect at the bisector placement, and the sign quadrant that forces the mirror

Mathlib, over `ℂ`. A reading, on the plane geometry of `Analysis.Information.MemoryBisector`.
There, one mirrored vertex pair `j ↔ c + 1 − j` (`v (c + 1 − j) = η·v̄ⱼ`) is enough for a polygon
in bisector contact to be the regular one (`bisector_regular_of_one`). Here: the global step,
from bisector contact to one mirrored pair, is reduced to a statement about **one edge**.

At vertex `i` the **mirror defect** is the number `κᵢ = η·v̄_{c+1−i} / vᵢ`: the vertex of the
mirrored polygon `u = R v` (`uᵢ = η·v̄_{c+1−i}`) divided by the vertex of `v`. The pair at `i` is
mirrored exactly when `κᵢ = 1`. Its two signs are carried, without division, by
* `defR v c i = |v_{c+1−i}|² − |vᵢ|²`, the sign of `|κᵢ| − 1`, and
* `defI v c η i = Im(η·v̄_{c+1−i}·v̄ᵢ)`, the sign of `Im κᵢ`.

The relabelling `i ↦ c + 1 − i` sends `κ` to `1/κ̄`: `defR` changes sign, `defI` does not
(`defR_rev`, `defI_rev`). This is the reversibility of the two-point step map (running the chain
from `i` and from `c + 1 − i` must agree).

Proved:
* `exists_mirror_of_cone`: if each step `i → i + 1` carries the closed cone
  `{defR ≥ 0, defI ≥ 0}` (minus the mirrored point) into the open one, and the same for
  `{defR ≤ 0, defI ≤ 0}` (`ConeStep`), then some vertex pair is mirrored. No parity split: if a
  defect enters a cone it stays in it all the way round, which the reversal forbids; if no defect
  is in either cone, every defect is in `{defR < 0 < defI}` or `{defI < 0 < defR}`, and the
  reversal carries it into a cone.
* `EdgeCone a η`: the one-edge statement. Four points `x = vᵢ`, `x' = vᵢ₊₁`, `y = v_{c+1−i}`,
  `y' = v_{c−i}` with the four contact points on their edges (`a·ȳ'` and `a·η²·ȳ` on `[x, x']`,
  `a·x̄` and `a·η²·x̄'` on `[y', y]`), both edges turning counter-clockwise, and the pair `x, y` not
  mirrored: if the defect of `(x, y)` is in a closed cone, the defect of `(x', y')` is in the open
  one. It depends on `a` and `η` only, not on `k`.
* `coneStep_of_edgeCone`: `EdgeCone` gives `ConeStep` for every polygon whose contact points lie
  on its edges (`OnEdges`).
* `bisector_regular_of_edgeCone`: **bisector contact with the contact points on the edges, and
  `EdgeCone a η`, give the regular polygon**: an orbit of one rotation `ρ`, `ρ ^ k = 1`,
  `|ρ| = 1`, `a²(1 + Re(ρ·η̄²)) = 1 + Re ρ`.

`EdgeCone a η` is the remaining statement. On exact sampling of the one-edge configuration space
(`ω = η² = e^{2πi/m}`, `m = 6, 7, 9, 12`) it holds for `a` up to `cos(π/m)` and fails just above
it; the bisector threshold `cos(π/k)/cos(π/k − π/m)` is at most `cos(π/m)` for every `k ≤ m`.
At `a = cos(π/m)` the regular solution of the contact system is the regular `m`-gon, so the step
holds up to the end of the window `k ≤ m`. Above `cos(π/m)` every sampled failure has an edge
turning by less than `2π/m` (`arg(x'/x) < 2π/m`); on edges turning by at least `2π/m` no failure
was found for `a` up to `0.99`.
-/

namespace ObeliskV6.Analysis.Information.MemoryBisectorCone

open Complex ComplexConjugate
open ObeliskV6.Analysis.Information.MemoryBisector

variable {k : ℕ}

/-- The modulus sign of the mirror defect at vertex `i`: `|v_{c+1−i}|² − |vᵢ|²`. -/
def defR (v : ZMod k → ℂ) (c i : ZMod k) : ℝ := normSq (v (c + 1 - i)) - normSq (v i)

/-- The angle sign of the mirror defect at vertex `i`: `Im(η·v̄_{c+1−i}·v̄ᵢ)`. -/
def defI (v : ZMod k → ℂ) (c : ZMod k) (η : ℂ) (i : ZMod k) : ℝ :=
  (η * conj (v (c + 1 - i)) * conj (v i)).im

theorem defR_rev (v : ZMod k → ℂ) (c i : ZMod k) : defR v c (c + 1 - i) = -defR v c i := by
  unfold defR; rw [show c + 1 - (c + 1 - i) = i by ring]; ring

theorem defI_rev (v : ZMod k → ℂ) (c : ZMod k) (η : ℂ) (i : ZMod k) :
    defI v c η (c + 1 - i) = defI v c η i := by
  unfold defI; rw [show c + 1 - (c + 1 - i) = i by ring]; ring_nf

/-- Each step `i → i + 1` carries the closed cones of the defect, minus the mirrored point, into
the open ones. -/
def ConeStep (v : ZMod k → ℂ) (c : ZMod k) (η : ℂ) : Prop :=
  ∀ i, v (c + 1 - i) ≠ η * conj (v i) →
    (0 ≤ defR v c i → 0 ≤ defI v c η i → 0 < defR v c (i + 1) ∧ 0 < defI v c η (i + 1)) ∧
    (defR v c i ≤ 0 → defI v c η i ≤ 0 → defR v c (i + 1) < 0 ∧ defI v c η (i + 1) < 0)

/-- Every index is reached from `j` in between `1` and `k` steps. -/
theorem reach [NeZero k] (j i : ZMod k) : ∃ n : ℕ, i = j + ((n : ZMod k) + 1) :=
  ⟨(i - j - 1).val, by rw [ZMod.natCast_zmod_val]; ring⟩

/-- **The cone forces a mirrored pair.** -/
theorem exists_mirror_of_cone [NeZero k] {v : ZMod k → ℂ} {c : ZMod k} {η : ℂ}
    (h : ConeStep v c η) : ∃ j, v (c + 1 - j) = η * conj (v j) := by
  by_contra hno
  push Not at hno
  -- a defect in the positive closed cone stays in the open one
  have pos : ∀ j, 0 ≤ defR v c j → 0 ≤ defI v c η j → False := by
    intro j h1 h2
    have run : ∀ n : ℕ, 0 < defR v c (j + ((n : ZMod k) + 1)) ∧
        0 < defI v c η (j + ((n : ZMod k) + 1)) := by
      intro n; induction n with
      | zero => simpa using (h j (hno j)).1 h1 h2
      | succ n ih =>
        have e : j + (((n + 1 : ℕ) : ZMod k) + 1) = j + ((n : ZMod k) + 1) + 1 := by
          push_cast; ring
        rw [e]; exact (h _ (hno _)).1 ih.1.le ih.2.le
    have all : ∀ i, 0 < defR v c i := fun i => by
      obtain ⟨n, rfl⟩ := reach j i; exact (run n).1
    have := all (c + 1 - j); rw [defR_rev] at this; linarith [all j]
  have neg : ∀ j, defR v c j ≤ 0 → defI v c η j ≤ 0 → False := by
    intro j h1 h2
    have run : ∀ n : ℕ, defR v c (j + ((n : ZMod k) + 1)) < 0 ∧
        defI v c η (j + ((n : ZMod k) + 1)) < 0 := by
      intro n; induction n with
      | zero => simpa using (h j (hno j)).2 h1 h2
      | succ n ih =>
        have e : j + (((n + 1 : ℕ) : ZMod k) + 1) = j + ((n : ZMod k) + 1) + 1 := by
          push_cast; ring
        rw [e]; exact (h _ (hno _)).2 ih.1.le ih.2.le
    have all : ∀ i, defR v c i < 0 := fun i => by
      obtain ⟨n, rfl⟩ := reach j i; exact (run n).1
    have := all (c + 1 - j); rw [defR_rev] at this; linarith [all j]
  -- otherwise the defect at `0` is in an open off-cone quadrant, and its reversal is in a cone
  have r := defR_rev v c 0
  have s := defI_rev v c η 0
  rcases le_or_gt 0 (defR v c 0) with h1 | h1
  · rcases le_or_gt 0 (defI v c η 0) with h2 | h2
    · exact pos 0 h1 h2
    · exact neg (c + 1 - 0) (by linarith) (by linarith)
  · rcases le_or_gt 0 (defI v c η 0) with h2 | h2
    · exact pos (c + 1 - 0) (by linarith) (by linarith)
    · exact neg 0 h1.le h2.le

/-- The contact points lie on the edges: `a·v̄_{c−i}` and `a·ω·v̄_{c+1−i}` on `[vᵢ, vᵢ₊₁]`. -/
def OnEdges (v : ZMod k → ℂ) (c : ZMod k) (a : ℝ) (ω : ℂ) : Prop :=
  ∀ i, (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (a : ℂ) * conj (v (c - i)) = v i + s * (v (i + 1) - v i)) ∧
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℂ) * ω * conj (v (c + 1 - i)) = v i + t * (v (i + 1) - v i))

/-- **The one-edge cone statement.** For `x = vᵢ`, `x' = vᵢ₊₁`, `y = v_{c+1−i}`, `y' = v_{c−i}`:
the contact points `a·ȳ'`, `a·η²·ȳ` on `[x, x']` and `a·x̄`, `a·η²·x̄'` on `[y', y]`, both edges
counter-clockwise, `(x, y)` not mirrored; a closed-cone defect at `(x, y)` gives an open-cone
defect at `(x', y')`. -/
def EdgeCone (a : ℝ) (η : ℂ) : Prop :=
  ∀ x x' y y' : ℂ,
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (a : ℂ) * conj y' = x + s * (x' - x)) →
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℂ) * η ^ 2 * conj y = x + t * (x' - x)) →
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (a : ℂ) * conj x = y' + s * (y - y')) →
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (a : ℂ) * η ^ 2 * conj x' = y' + t * (y - y')) →
    0 < (conj x * x').im → 0 < (conj y' * y).im → y ≠ η * conj x →
    (0 ≤ normSq y - normSq x → 0 ≤ (η * conj y * conj x).im →
      0 < normSq y' - normSq x' ∧ 0 < (η * conj y' * conj x').im) ∧
    (normSq y - normSq x ≤ 0 → (η * conj y * conj x).im ≤ 0 →
      normSq y' - normSq x' < 0 ∧ (η * conj y' * conj x').im < 0)

/-- `EdgeCone` gives the cone step on every polygon with its contact points on its edges. -/
theorem coneStep_of_edgeCone {v : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
    (he : EdgeCone a η) (hon : OnEdges v c a (η ^ 2))
    (ccw : ∀ i, 0 < (conj (v i) * v (i + 1)).im) : ConeStep v c η := by
  intro i hi
  have e1 : c + 1 - (i + 1) = c - i := by ring
  have e2 : c - (c - i) = i := by ring
  have e3 : c - i + 1 = c + 1 - i := by ring
  have e4 : c + 1 - (c - i) = i + 1 := by ring
  obtain ⟨⟨s, hs0, hs1, hs⟩, ⟨t, ht0, ht1, ht⟩⟩ := hon i
  obtain ⟨⟨s', hs0', hs1', hs'⟩, ⟨t', ht0', ht1', ht'⟩⟩ := hon (c - i)
  rw [e2, e3] at hs'
  rw [e4, e3] at ht'
  have hc := ccw (c - i)
  rw [e3] at hc
  have := he (v i) (v (i + 1)) (v (c + 1 - i)) (v (c - i)) ⟨s, hs0, hs1, hs⟩
    ⟨t, ht0, ht1, ht⟩ ⟨s', hs0', hs1', hs'⟩ ⟨t', ht0', ht1', ht'⟩ (ccw i) hc hi
  unfold defR defI
  rw [e1]
  exact this

/-- **Contact rigidity at the bisector placement, from the one-edge cone.** A polygon in bisector
contact, with its contact points on its edges and turning counter-clockwise, is the regular one
whenever `EdgeCone a η` holds. -/
theorem bisector_regular_of_edgeCone [NeZero k] {v p : ZMod k → ℂ} {c : ZMod k} {a : ℝ} {η : ℂ}
    (h : BisectorContact v p c a (η ^ 2)) (hon : OnEdges v c a (η ^ 2)) (he : EdgeCone a η)
    (ha : a ≠ 0) (hη : normSq η = 1) (hηi : η.im ≠ 0)
    (ccw : ∀ i, 0 < (conj (v i) * v (i + 1)).im) :
    ∃ ρ : ℂ, (∀ i, v (i + 1) = ρ * v i) ∧ ρ ^ k = 1 ∧ normSq ρ = 1 ∧
      a ^ 2 * (1 + (ρ * conj (η ^ 2)).re) = 1 + ρ.re := by
  obtain ⟨j, hj⟩ := exists_mirror_of_cone (coneStep_of_edgeCone he hon ccw)
  exact bisector_regular_of_one h ha hη hηi ccw j hj

end ObeliskV6.Analysis.Information.MemoryBisectorCone
