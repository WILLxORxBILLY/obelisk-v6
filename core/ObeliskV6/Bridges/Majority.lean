import ObeliskV6.Bridges.Information.OneBit
import ObeliskV6.Forms.VonStaudt

/-!
# Join: the majority theorem — agreeing on majority responses forces a projective map

Lean core only. Rationals. Joins `Bridges.Information.OneBit` (a symmetric response law below one
bit of collision entropy, with leaving the probe not a majority, has harmonic conjugation as its
majority) to `Forms.HarmonicResponse` (harmonic conjugation is the response of the exterior
element with the two ports) and `Forms.VonStaudt` (a bijection keeping harmonic quadruples is
projective).

**Setting.** A *response system* assigns to every two ports `p, q` and probe `r` a response law
`L p q r` (`OneBit.Law`), written in the frame where `p, q, r` are `0, ∞, 1`: an atom `u` stands for
the direction `g (u : 1)`, `g = VonStaudt.frameMap p q r` (`dirOf`). The system is *below one bit*
(`BelowOneBit`) when every law for distinct `p, q, r` is symmetric under `u ↦ u⁻¹`, has collision
probability above `½`, and gives weight at most `½` to `u = 1`.

**The group.** The symmetry `u ↦ u⁻¹` of each law is the covariance of the system under the map
that exchanges the two ports and fixes the probe (`x ↦ 1/x` in the frame), which has negative
determinant (`HarmonicResponse.swap_frame_det_neg`); the projective map produced at the end may
have either sign of determinant. So the group throughout is `PGL(2, ℚ)` with orientation reversal,
not its positive part.

**Proved.**
* `majority_is_harmonic`: in a system below one bit, an atom of weight above `½` is `−1`, and its
  direction is the harmonic conjugate `respond p q r`: the majority response of every (pair,
  probe) is the response of the exterior element with those ports (item 25 of the source list: the
  element names the majority).
* `harmonic_unique`: for distinct `p, q, r` the harmonic conjugate is unique.
* `keeps_of_conjugates`: a bijection of directions that respects lines and carries every harmonic
  conjugate to the harmonic conjugate of the images keeps every harmonic quadruple, degenerate
  ones included.
* `majority_theorem`: **if two systems are below one bit and a bijection `F` of directions carries
  the majority response of every (pair, probe) of the first to the majority response of the image
  in the second, then `F` is projective**: `F x` is on the line of `g x` for an invertible rational
  `g`. Order, density and continuity are not assumed.

**What it is.** Under `BelowOneBit` every majority is the harmonic conjugate
(`majority_is_harmonic`), so carrying majorities is the same as carrying harmonic conjugates, and
the theorem is von Staudt's theorem (`Forms.VonStaudt`). The content added here is the join: the
hypothesis that makes the majority the harmonic conjugate. `BelowOneBit` also excludes leaving the
probe as a majority (weight at most `½` at `u = 1`); without that clause the law `δ₁` is symmetric
with collision probability `1` and its majority is the identity.

The witnesses that the hypotheses are needed are on main: at exactly one bit the law
`½δ₂ + ½δ_{1/2}` has no majority (`OneBit.one_bit_sharp`), and incidence of ports alone does not
force the projective structure (`VonStaudt.incidence_not_enough`).
-/
namespace ObeliskV6.Bridges.Majority

open ObeliskV6.Bridges.Information.OneBit
open ObeliskV6.Forms.HarmonicQuadruple (M2 bracket det)
open ObeliskV6.Forms.BinaryForm (Same)
open ObeliskV6.Forms.HarmonicResponse (act NZ respond respond_split harmonic_response same_trans)
open ObeliskV6.Forms.VonStaudt (H frameMap von_staudt H_replace same_symm)

/-- The direction of the atom `u` in the frame of `(p, q, r)`. -/
def dirOf (p q r : Rat × Rat) (u : Rat) : Rat × Rat := act (frameMap p q r) (u, 1)

def Distinct (p q r : Rat × Rat) : Prop := bracket p q ≠ 0 ∧ bracket p r ≠ 0 ∧ bracket r q ≠ 0

/-- A response system below one bit. -/
def BelowOneBit (L : Rat × Rat → Rat × Rat → Rat × Rat → Law) : Prop :=
  ∀ p q r, Distinct p q r →
    (L p q r).Symmetric ∧ 1 / 2 < (L p q r).C ∧ (L p q r).w 1 ≤ 1 / 2

/-- The frame image of `(−1 : 1)` is the harmonic conjugate. -/
theorem minus_one_is_respond (p q r : Rat × Rat) (hd : Distinct p q r) :
    Same (dirOf p q r (-1)).1 (dirOf p q r (-1)).2 (respond p q r).1 (respond p q r).2 := by
  obtain ⟨hpq, hpr, hrq⟩ := hd
  let D := bracket p q
  let l := bracket p r / D
  let m := bracket r q / D
  have hr : r = (l * q.1 + m * p.1, l * q.2 + m * p.2) := by
    simp only [l, m, D, bracket] at *; simp only [Prod.ext_iff]; constructor <;> grind
  have rs := respond_split p q l m
  rw [← hr] at rs
  rw [rs]
  simp only [dirOf, frameMap, act, Same, l, m, D]
  grind

/-- **The majority of a system below one bit is the harmonic conjugate.** -/
theorem majority_is_harmonic (L : Rat × Rat → Rat × Rat → Rat × Rat → Law) (hL : BelowOneBit L)
    (p q r : Rat × Rat) (hd : Distinct p q r) (u : Rat) (hu : 1 / 2 < (L p q r).w u) :
    u = -1 ∧ Same (dirOf p q r u).1 (dirOf p q r u).2 (respond p q r).1 (respond p q r).2 := by
  obtain ⟨hs, hC, hid⟩ := hL p q r hd
  have hm := one_bit (L p q r) hs hC hid
  have e := majority_unique (L p q r) hu hm
  subst e
  exact ⟨rfl, minus_one_is_respond p q r hd⟩

/-- `[p r][q s] + [p s][q r] = [[p r] q + [q r] p, s]`. -/
theorem H_linear (p q r s : Rat × Rat) :
    bracket p r * bracket q s + bracket p s * bracket q r =
      bracket (bracket p r * q.1 + bracket q r * p.1, bracket p r * q.2 + bracket q r * p.2) s := by
  simp only [bracket]; grind

/-- **The harmonic conjugate is unique.** -/
theorem harmonic_unique (p q r s s' : Rat × Rat) (hd : Distinct p q r) (hs : NZ s) (hs' : NZ s')
    (h : H p q r s) (h' : H p q r s') : Same s.1 s.2 s'.1 s'.2 := by
  obtain ⟨hpq, hpr, hrq⟩ := hd
  let w : Rat × Rat := (bracket p r * q.1 + bracket q r * p.1, bracket p r * q.2 + bracket q r * p.2)
  have hw : NZ w := by
    refine Classical.byContradiction fun hn => ?_
    have a : w.1 = 0 := Classical.byContradiction fun e => hn (Or.inl e)
    have b : w.2 = 0 := Classical.byContradiction fun e => hn (Or.inr e)
    -- `[p, w] = [q r][p q]`... so `[q r] = 0`, contradiction.
    have : bracket q r * bracket p q = 0 := by
      have e : bracket p w = bracket q r * 0 + bracket p r * bracket p q := by
        simp only [w, bracket]; grind
      simp only [bracket, a, b] at e ⊢; simp only [w] at a b; grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · apply hrq; simp only [bracket] at e ⊢; grind
    · exact hpq e
  have e1 : Same w.1 w.2 s.1 s.2 := by
    simp only [H] at h; rw [H_linear] at h; simp only [Same, bracket, w] at h ⊢; grind
  have e2 : Same w.1 w.2 s'.1 s'.2 := by
    simp only [H] at h'; rw [H_linear] at h'; simp only [Same, bracket, w] at h' ⊢; grind
  exact same_trans _ _ _ hw (same_symm _ _ e1) e2

theorem respond_nz (p q r : Rat × Rat) (hd : Distinct p q r) : NZ (respond p q r) := by
  obtain ⟨hpq, hpr, hrq⟩ := hd
  refine Classical.byContradiction fun hn => ?_
  have a : (respond p q r).1 = 0 := Classical.byContradiction fun e => hn (Or.inl e)
  have b : (respond p q r).2 = 0 := Classical.byContradiction fun e => hn (Or.inr e)
  -- `[p, A r] = ([p,q]/2)·[r, p]`-type: the response of a probe off the ports is off the ports.
  have e : bracket p (respond p q r) = -(bracket p q * bracket p r) / 2 := by
    simp only [bracket, respond, ObeliskV6.Forms.PortCrossRatio.portElt,
      ObeliskV6.Forms.Traceless.Traceless.app]; grind
  simp only [bracket, a, b] at e
  have : bracket p q * bracket p r = 0 := by simp only [bracket] at *; grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · exact hpq e
  · exact hpr e

theorem H_self (p q : Rat × Rat) : H p q p p := by simp only [H, bracket]; grind
theorem H_self' (p q : Rat × Rat) : H p q q q := by simp only [H, bracket]; grind

/-- **Carrying harmonic conjugates keeps every harmonic quadruple.** -/
theorem keeps_of_conjugates (F : Rat × Rat → Rat × Rat)
    (nz : ∀ x, NZ x → NZ (F x))
    (lines : ∀ x y, NZ x → NZ y → Same x.1 x.2 y.1 y.2 → Same (F x).1 (F x).2 (F y).1 (F y).2)
    (inj : ∀ x y, NZ x → NZ y → Same (F x).1 (F x).2 (F y).1 (F y).2 → Same x.1 x.2 y.1 y.2)
    (conj : ∀ p q r, NZ p → NZ q → NZ r → Distinct p q r →
      Same (F (respond p q r)).1 (F (respond p q r)).2
        (respond (F p) (F q) (F r)).1 (respond (F p) (F q) (F r)).2)
    (p q r s : Rat × Rat) (hp : NZ p) (hq : NZ q) (hr : NZ r) (hs : NZ s) (h : H p q r s) :
    H (F p) (F q) (F r) (F s) := by
  have ndist : ∀ a b, NZ a → NZ b → bracket a b ≠ 0 → bracket (F a) (F b) ≠ 0 :=
    fun a b ha hb hn e => hn (inj a b ha hb e)
  by_cases hpq : bracket p q = 0
  · -- `p ~ q`: then `r ~ p` or `s ~ p`.
    have e : bracket p r * bracket p s = 0 := by
      obtain ⟨μ, hμ⟩ := ObeliskV6.Forms.PortCrossRatio.multiple_of_same p q hp hpq
      simp only [H, bracket] at h ⊢; rw [hμ] at h; simp only at h
      have hμ0 : μ ≠ 0 := by intro e; subst e; rcases hq with h' | h' <;> simp [hμ] at h'
      have : μ * (2 * ((p.1 * r.2 - p.2 * r.1) * (p.1 * s.2 - p.2 * s.1))) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e; exact absurd e hμ0; grind
    have Fpq := lines p q hp hq hpq
    apply H_replace (F p) (F p) (F r) (F s) _ _ _ _ (nz p hp) (nz p hp) (nz r hr) (nz s hs)
      (nz p hp) (nz q hq) (nz r hr) (nz s hs) (by simp only [Same]; grind) Fpq
      (by simp only [Same]; grind) (by simp only [Same]; grind)
    rcases Rat.mul_eq_zero.mp e with e | e
    · have := lines p r hp hr e; simp only [H, bracket, Same] at this ⊢; grind
    · have := lines p s hp hs e; simp only [H, bracket, Same] at this ⊢; grind
  · by_cases hpr : bracket p r = 0
    · -- `r ~ p`, so `s ~ p`.
      have hps : bracket p s = 0 := by
        simp only [H] at h; rw [hpr] at h
        have : bracket p s * bracket q r = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with e | e
        · exact e
        · exfalso; apply hpq
          have := ObeliskV6.Forms.PortCrossRatio.same_trans p q r.1 r.2 hr
            (by simp only [bracket] at hpr ⊢; grind) (by simp only [bracket] at e ⊢; grind)
          exact this
      have a := lines p r hp hr hpr
      have b := lines p s hp hs hps
      simp only [H, bracket, Same] at a b ⊢; grind
    · by_cases hrq : bracket r q = 0
      · have hqs : bracket q s = 0 := by
          simp only [H] at h
          have hqr : bracket q r = 0 := by simp only [bracket] at hrq ⊢; grind
          rw [hqr] at h
          have : bracket p r * bracket q s = 0 := by grind
          rcases Rat.mul_eq_zero.mp this with e | e
          · exact absurd e hpr
          · exact e
        have a := lines r q hr hq hrq
        have b := lines q s hq hs hqs
        simp only [H, bracket, Same] at a b ⊢; grind
      · -- Distinct: `s` is the harmonic conjugate.
        have hd : Distinct p q r := ⟨hpq, hpr, hrq⟩
        have s1 := harmonic_unique p q r s (respond p q r) hd hs (respond_nz p q r hd) h
          (by simp only [H]; have := harmonic_response p q r; simp only [bracket] at this ⊢; grind)
        have hdF : Distinct (F p) (F q) (F r) :=
          ⟨ndist p q hp hq hpq, ndist p r hp hr hpr, ndist r q hr hq hrq⟩
        have c1 := lines s (respond p q r) hs (respond_nz p q r hd) s1
        have c2 := conj p q r hp hq hr hd
        have c3 := same_trans _ _ _ (nz _ (respond_nz p q r hd)) c1 c2
        have hh := harmonic_response (F p) (F q) (F r)
        have := H_replace (F p) (F q) (F r) (respond (F p) (F q) (F r)) (F p) (F q) (F r) (F s)
          (nz p hp) (nz q hq) (nz r hr) (respond_nz _ _ _ hdF) (nz p hp) (nz q hq) (nz r hr)
          (nz s hs) (by simp only [Same]; grind) (by simp only [Same]; grind)
          (by simp only [Same]; grind) (same_symm _ _ c3) (by simp only [H]; exact hh)
        exact this

/-- **The majority theorem.** -/
theorem majority_theorem (L L' : Rat × Rat → Rat × Rat → Rat × Rat → Law)
    (hL : BelowOneBit L) (hL' : BelowOneBit L') (F : Rat × Rat → Rat × Rat)
    (nz : ∀ x, NZ x → NZ (F x))
    (lines : ∀ x y, NZ x → NZ y → Same x.1 x.2 y.1 y.2 → Same (F x).1 (F x).2 (F y).1 (F y).2)
    (inj : ∀ x y, NZ x → NZ y → Same (F x).1 (F x).2 (F y).1 (F y).2 → Same x.1 x.2 y.1 y.2)
    (carries : ∀ p q r, NZ p → NZ q → NZ r → Distinct p q r → ∀ u u',
      1 / 2 < (L p q r).w u → 1 / 2 < (L' (F p) (F q) (F r)).w u' →
      Same (F (dirOf p q r u)).1 (F (dirOf p q r u)).2
        (dirOf (F p) (F q) (F r) u').1 (dirOf (F p) (F q) (F r) u').2) :
    ∃ g : M2 Rat, det g ≠ 0 ∧ ∀ x, NZ x → Same (F x).1 (F x).2 (act g x).1 (act g x).2 := by
  apply von_staudt
  refine ⟨nz, lines, inj, ?_⟩
  apply keeps_of_conjugates F nz lines inj
  intro p q r hp hq hr hd
  have ndist : ∀ a b, NZ a → NZ b → bracket a b ≠ 0 → bracket (F a) (F b) ≠ 0 :=
    fun a b ha hb hn e => hn (inj a b ha hb e)
  have hdF : Distinct (F p) (F q) (F r) :=
    ⟨ndist p q hp hq hd.1, ndist p r hp hr hd.2.1, ndist r q hr hq hd.2.2⟩
  obtain ⟨hs, hC, hid⟩ := hL p q r hd
  obtain ⟨hs', hC', hid'⟩ := hL' _ _ _ hdF
  have m := one_bit _ hs hC hid
  have m' := one_bit _ hs' hC' hid'
  have c := carries p q r hp hq hr hd (-1) (-1) m m'
  have a := minus_one_is_respond p q r hd
  have b := minus_one_is_respond _ _ _ hdF
  have nzm : NZ ((-1 : Rat), (1 : Rat)) := by right; show (1 : Rat) ≠ 0; grind
  have hdir : NZ (dirOf p q r (-1)) :=
    ObeliskV6.Forms.VonStaudt.act_nz _ (ObeliskV6.Forms.VonStaudt.frame_det p q r hd.1 hd.2.1 hd.2.2)
      _ nzm
  have hdirF : NZ (dirOf (F p) (F q) (F r) (-1)) :=
    ObeliskV6.Forms.VonStaudt.act_nz _
      (ObeliskV6.Forms.VonStaudt.frame_det _ _ _ hdF.1 hdF.2.1 hdF.2.2) _ nzm
  have l1 := lines (respond p q r) (dirOf p q r (-1)) (respond_nz p q r hd) hdir (same_symm _ _ a)
  have c1 := same_trans _ _ _ (nz _ hdir) l1 c
  exact same_trans _ _ _ hdirF c1 b

end ObeliskV6.Bridges.Majority
