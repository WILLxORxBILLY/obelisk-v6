import Obelisk.Readings.Pairing.PairingIsingScalar

/-!
# Reading: all three A3 endpoint charges

Lean core only. **This file adds one thing the invariants do not give:** the three `A₃` fusion
endpoint charges (`1, σ, ψ`), typed alternating `A₃` charge paths, and local `ℚ[δ]` cup and cap
transition weights. Paths carry their length and both endpoint charges in their type. The cup
and cap coefficients are exact elements of Q[delta]. Their neighboring
products give the two zigzags; summing a closed backtrack gives delta.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Charges

open Scalar

inductive Charge where
  | one
  | sigma
  | psi
  deriving DecidableEq, Repr

inductive Edge : Charge → Charge → Prop where
  | one_sigma : Edge .one .sigma
  | sigma_one : Edge .sigma .one
  | sigma_psi : Edge .sigma .psi
  | psi_sigma : Edge .psi .sigma

theorem Edge.symm {a b : Charge} (h : Edge a b) : Edge b a := by
  cases h
  · exact .sigma_one
  · exact .one_sigma
  · exact .psi_sigma
  · exact .sigma_psi

inductive Path : Nat → Charge → Charge → Type where
  | nil (a : Charge) : Path 0 a a
  | cons {n : Nat} {a b c : Charge} (edge : Edge a b) (tail : Path n b c) :
      Path (n + 1) a c

abbrev Vec (n : Nat) (a b : Charge) := Path n a b → Scalar

def chargeParity : Charge → Nat
  | .one => 0
  | .sigma => 1
  | .psi => 0

theorem path_parity {n : Nat} {a b : Charge} (p : Path n a b) :
    (chargeParity a + n) % 2 = chargeParity b := by
  induction p with
  | nil a => cases a <;> rfl
  | cons h p ih =>
    cases h <;> simp only [chargeParity] at ih ⊢ <;> omega

def cupWeight : Charge → Scalar
  | .one => delta
  | .sigma => 1
  | .psi => delta

def capWeight : Charge → Scalar
  | .one => 1
  | .sigma => invDelta
  | .psi => 1

def neighborSum (a : Charge) (f : (b : Charge) → Edge a b → Scalar) : Scalar :=
  match a with
  | .one => f .sigma .one_sigma
  | .sigma => f .one .sigma_one + f .psi .sigma_psi
  | .psi => f .sigma .psi_sigma

theorem neighborSum_zero (a : Charge) : neighborSum a (fun _ _ => 0) = 0 := by
  cases a <;> simp only [neighborSum] <;> grind

theorem neighborSum_add (a : Charge)
    (f g : (b : Charge) → Edge a b → Scalar) :
    neighborSum a (fun b h => f b h + g b h) =
      neighborSum a f + neighborSum a g := by
  cases a <;> simp only [neighborSum] <;> grind

theorem neighborSum_smul (a : Charge) (z : Scalar)
    (f : (b : Charge) → Edge a b → Scalar) :
    neighborSum a (fun b h => z * f b h) = z * neighborSum a f := by
  cases a <;> simp only [neighborSum] <;> grind

theorem zigzag {a b : Charge} (h : Edge a b) :
    cupWeight a * capWeight b = 1 := by
  cases h <;> simp only [cupWeight, capWeight]
  · exact delta_inv
  · grind
  · grind
  · exact delta_inv

theorem zigzag_rev {a b : Charge} (h : Edge a b) :
    capWeight a * cupWeight b = 1 := by
  have hz := zigzag h.symm
  grind

theorem bubble (a : Charge) :
    neighborSum a (fun _ _ => cupWeight a * capWeight a) = delta := by
  cases a <;> simp only [neighborSum, cupWeight, capWeight]
  · grind
  · have h := twice_invDelta
    grind
  · grind

theorem bubble_factored (a : Charge) :
    capWeight a * neighborSum a (fun _ _ => cupWeight a) = delta := by
  rw [← neighborSum_smul]
  have h : (fun (b : Charge) (_ : Edge a b) => capWeight a * cupWeight a) =
      (fun _ _ => cupWeight a * capWeight a) := by
    funext b h
    grind
  rw [h]
  exact bubble a

def paths : (n : Nat) → (a b : Charge) → List (Path n a b)
  | 0, .one, .one => [.nil .one]
  | 0, .sigma, .sigma => [.nil .sigma]
  | 0, .psi, .psi => [.nil .psi]
  | 0, _, _ => []
  | n + 1, .one, b => (paths n .sigma b).map (Path.cons .one_sigma)
  | n + 1, .sigma, b =>
      (paths n .one b).map (Path.cons .sigma_one) ++
        (paths n .psi b).map (Path.cons .sigma_psi)
  | n + 1, .psi, b => (paths n .sigma b).map (Path.cons .psi_sigma)

theorem Path.cons_injective {n : Nat} {a b c : Charge} (h : Edge a b) :
    Function.Injective (Path.cons (n := n) (c := c) h) := by
  intro p q he
  cases he
  rfl

theorem paths_complete {n : Nat} {a b : Charge} (p : Path n a b) :
    p ∈ paths n a b := by
  induction p with
  | nil a => cases a <;> simp [paths]
  | @cons n a b c h p ih =>
    cases h
    · exact List.mem_map.mpr ⟨p, ih, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, ih, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, ih, rfl⟩)
    · exact List.mem_map.mpr ⟨p, ih, rfl⟩

private theorem cons_map_nodup {n : Nat} {a b c : Charge} (h : Edge a b)
    (xs : List (Path n b c)) (hx : xs.Nodup) :
    (xs.map (Path.cons h)).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    cases hx with
    | cons hh ht =>
      apply List.Pairwise.cons
      · intro q hq he
        obtain ⟨t, ht, hmap⟩ := List.mem_map.mp hq
        rw [← hmap] at he
        exact hh t ht (Path.cons_injective h he)
      · exact ih ht

theorem paths_nodup (n : Nat) (a b : Charge) : (paths n a b).Nodup := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> simp [paths]
  | succ n ih =>
    cases a
    · exact cons_map_nodup .one_sigma _ (ih _ _)
    · apply List.pairwise_append.mpr
      refine ⟨cons_map_nodup .sigma_one _ (ih _ _),
        cons_map_nodup .sigma_psi _ (ih _ _), ?_⟩
      intro p hp q hq heq
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hp
      obtain ⟨s, hs, hf⟩ := List.mem_map.mp hq
      have heq' : Path.cons Edge.sigma_one r = Path.cons Edge.sigma_psi s :=
        he.trans (heq.trans hf.symm)
      cases heq'
    · exact cons_map_nodup .psi_sigma _ (ih _ _)

theorem paths_eq_nil_of_parity {n : Nat} {a b : Charge}
    (h : (chargeParity a + n) % 2 ≠ chargeParity b) : paths n a b = [] := by
  cases paths n a b with
  | nil => rfl
  | cons p ps => exact False.elim (h (path_parity p))

end Obelisk.Readings.Pairing.PairingIsing.Charges
