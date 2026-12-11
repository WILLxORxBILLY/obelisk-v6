import Obelisk.Readings.Pairing.PairingIsingCharges
import Obelisk.Readings.Pairing.PairingIsingBasis

/-!
# Reading: Boolean coordinates for the endpoint-charge sectors

Lean core only. **This file adds one thing the invariants do not give:** explicit two-sided
Boolean-cube coordinate codecs for the typed `A₃` endpoint-charge path spaces of
`PairingIsingCharges`. Every `A₃` path starting at an outer charge alternates through `sigma`. Each
internal outer charge is one Boolean choice. These codecs give explicit
two-sided inverses, including the previously used vacuum Cube n space.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.PathCoordinates

open Charges
open Basis

def outer : Bool → Charge
  | false => .one
  | true => .psi

theorem outerSigma : (a : Bool) → Edge (outer a) .sigma
  | false => .one_sigma
  | true => .psi_sigma

theorem sigmaOuter : (a : Bool) → Edge .sigma (outer a)
  | false => .sigma_one
  | true => .sigma_psi

theorem edge_outer (a : Bool) (b : Charge) (h : Edge (outer a) b) :
    b = .sigma := by
  cases a <;> cases h <;> rfl

def tailOuter {n : Nat} {b : Charge} (a : Bool)
    (p : Path (n + 1) (outer a) b) : Path n .sigma b := by
  cases p with
  | @cons _ _ c _ h p =>
    have he := edge_outer a c h
    subst c
    exact p

def splitSigma {n : Nat} {c : Charge} (p : Path (n + 1) .sigma c) :
    (b : Bool) × Path n (outer b) c := by
  cases p with
  | @cons _ _ b _ h p =>
    cases b
    · exact ⟨false, p⟩
    · exact False.elim (by cases h)
    · exact ⟨true, p⟩

def joinSigma {n : Nat} {c : Charge}
    (q : (b : Bool) × Path n (outer b) c) : Path (n + 1) .sigma c :=
  Path.cons (sigmaOuter q.1) q.2

@[simp] theorem tailOuter_cons {n : Nat} {c : Charge} (a : Bool)
    (p : Path n .sigma c) :
    tailOuter a (Path.cons (outerSigma a) p) = p := by
  cases a <;> rfl

theorem cons_tailOuter {n : Nat} {c : Charge} (a : Bool)
    (p : Path (n + 1) (outer a) c) :
    Path.cons (outerSigma a) (tailOuter a p) = p := by
  cases a <;> cases p with
  | cons h p => cases h <;> rfl

@[simp] theorem splitSigma_cons {n : Nat} {c : Charge} (b : Bool)
    (p : Path n (outer b) c) :
    splitSigma (Path.cons (sigmaOuter b) p) = ⟨b, p⟩ := by
  cases b <;> rfl

@[simp] theorem joinSigma_split {n : Nat} {c : Charge}
    (p : Path (n + 1) .sigma c) : joinSigma (splitSigma p) = p := by
  cases p with
  | cons h p => cases h <;> rfl

def oddFrom : (n : Nat) → (a : Bool) → BitWord n → Path (2 * n + 1) (outer a) .sigma
  | 0, a, _ => Path.cons (outerSigma a) (Path.nil .sigma)
  | n + 1, a, (b, w) =>
      Path.cons (outerSigma a) (Path.cons (sigmaOuter b) (oddFrom n b w))

def oddWord : (n : Nat) → (a : Bool) → Path (2 * n + 1) (outer a) .sigma → BitWord n
  | 0, _, _ => ()
  | n + 1, a, p =>
      let q := splitSigma (tailOuter a p)
      (q.1, oddWord n q.1 q.2)

theorem oddWord_oddFrom (n : Nat) (a : Bool) (w : BitWord n) :
    oddWord n a (oddFrom n a w) = w := by
  induction n generalizing a with
  | zero => cases w; rfl
  | succ n ih =>
    rcases w with ⟨b, w⟩
    change ((fun q : (b : Bool) × Path (2 * n + 1) (outer b) .sigma =>
      (q.1, oddWord n q.1 q.2))
        (splitSigma (tailOuter a
          (Path.cons (outerSigma a) (Path.cons (sigmaOuter b) (oddFrom n b w)))))) =
      (b, w)
    rw [tailOuter_cons, splitSigma_cons]
    change (b, oddWord n b (oddFrom n b w)) = (b, w)
    rw [ih]

theorem oddFrom_oddWord (n : Nat) (a : Bool)
    (p : Path (2 * n + 1) (outer a) .sigma) :
    oddFrom n a (oddWord n a p) = p := by
  induction n generalizing a with
  | zero =>
    cases a <;> cases p with
    | cons h p => cases h <;> cases p <;> rfl
  | succ n ih =>
    let q := splitSigma (tailOuter a p)
    change Path.cons (outerSigma a)
      (Path.cons (sigmaOuter q.1) (oddFrom n q.1 (oddWord n q.1 q.2))) = p
    rw [ih]
    have hq : Path.cons (sigmaOuter q.1) q.2 = tailOuter a p :=
      joinSigma_split (tailOuter a p)
    rw [hq, cons_tailOuter]

def evenFrom : (n : Nat) → (a c : Bool) → BitWord n →
    Path (2 * (n + 1)) (outer a) (outer c)
  | 0, a, c, _ =>
      Path.cons (outerSigma a) (Path.cons (sigmaOuter c) (Path.nil (outer c)))
  | n + 1, a, c, (b, w) =>
      Path.cons (outerSigma a) (Path.cons (sigmaOuter b) (evenFrom n b c w))

def evenWord : (n : Nat) → (a c : Bool) →
    Path (2 * (n + 1)) (outer a) (outer c) → BitWord n
  | 0, _, _, _ => ()
  | n + 1, a, c, p =>
      let q := splitSigma (tailOuter a p)
      (q.1, evenWord n q.1 c q.2)

def evenTail : (n : Nat) → (c : Bool) → BitWord n →
    Path (2 * n + 1) .sigma (outer c)
  | 0, c, _ => Path.cons (sigmaOuter c) (Path.nil (outer c))
  | n + 1, c, (b, w) => Path.cons (sigmaOuter b) (evenFrom n b c w)

theorem evenFrom_eq_cons (n : Nat) (a c : Bool) (w : BitWord n) :
    evenFrom n a c w = Path.cons (outerSigma a) (evenTail n c w) := by
  cases n with
  | zero => rfl
  | succ n => cases w; rfl

theorem tailOuter_evenFrom (n : Nat) (a c : Bool) (w : BitWord n) :
    tailOuter a (evenFrom n a c w) = evenTail n c w := by
  rw [evenFrom_eq_cons, tailOuter_cons]

theorem evenWord_cons (n : Nat) (a b c : Bool)
    (p : Path (2 * (n + 1)) (outer b) (outer c)) :
    evenWord (n + 1) a c
      (Path.cons (outerSigma a) (Path.cons (sigmaOuter b) p)) =
        (b, evenWord n b c p) := by
  change ((fun q : (b : Bool) × Path (2 * (n + 1)) (outer b) (outer c) =>
    (q.1, evenWord n q.1 c q.2))
      (splitSigma (tailOuter a
        (Path.cons (outerSigma a) (Path.cons (sigmaOuter b) p))))) =
    (b, evenWord n b c p)
  rw [tailOuter_cons, splitSigma_cons]

theorem evenWord_evenFrom (n : Nat) (a c : Bool) (w : BitWord n) :
    evenWord n a c (evenFrom n a c w) = w := by
  induction n generalizing a with
  | zero => cases w; rfl
  | succ n ih =>
    rcases w with ⟨b, w⟩
    change ((fun q : (b : Bool) × Path (2 * (n + 1)) (outer b) (outer c) =>
      (q.1, evenWord n q.1 c q.2))
        (splitSigma (tailOuter a
          (Path.cons (outerSigma a) (Path.cons (sigmaOuter b) (evenFrom n b c w)))))) =
      (b, w)
    rw [tailOuter_cons, splitSigma_cons]
    change (b, evenWord n b c (evenFrom n b c w)) = (b, w)
    rw [ih]

theorem evenFrom_evenWord (n : Nat) (a c : Bool)
    (p : Path (2 * (n + 1)) (outer a) (outer c)) :
    evenFrom n a c (evenWord n a c p) = p := by
  induction n generalizing a with
  | zero =>
    cases a <;> cases c <;> cases p with
    | cons h p =>
      cases h <;> cases p with
      | cons k p => cases k <;> cases p <;> rfl
  | succ n ih =>
    let q := splitSigma (tailOuter a p)
    change Path.cons (outerSigma a)
      (Path.cons (sigmaOuter q.1) (evenFrom n q.1 c (evenWord n q.1 c q.2))) = p
    rw [ih]
    have hq : Path.cons (sigmaOuter q.1) q.2 = tailOuter a p :=
      joinSigma_split (tailOuter a p)
    rw [hq, cons_tailOuter]

def vacuumPath (n : Nat) (x : Cube n) : Path (2 * (n + 1)) .one .one :=
  evenFrom n false false (ofCube n x)

def vacuumCube (n : Nat) (p : Path (2 * (n + 1)) .one .one) : Cube n :=
  toCube n (evenWord n false false p)

theorem vacuumCube_vacuumPath (n : Nat) (x : Cube n) :
    vacuumCube n (vacuumPath n x) = x := by
  simp only [vacuumCube, vacuumPath, evenWord_evenFrom, toCube_ofCube]

theorem vacuumPath_vacuumCube (n : Nat) (p : Path (2 * (n + 1)) .one .one) :
    vacuumPath n (vacuumCube n p) = p := by
  simp only [vacuumCube, vacuumPath, ofCube_toCube]
  exact evenFrom_evenWord n false false p

theorem vacuumPath_prepend (n : Nat) (b : Bool) (x : Cube n) :
    vacuumPath (n + 1) (Endpoint.prepend b x) =
      Path.cons Edge.one_sigma
        (Path.cons (sigmaOuter b) (evenFrom n b false (ofCube n x))) := by
  simp only [vacuumPath, ofCube, Endpoint.head_prepend, Endpoint.tail_prepend]
  rfl

theorem vacuumCube_cons (n : Nat) (b : Bool)
    (p : Path (2 * (n + 1)) (outer b) .one) :
    vacuumCube (n + 1) (Path.cons Edge.one_sigma (Path.cons (sigmaOuter b) p)) =
      Endpoint.prepend b (toCube n (evenWord n b false p)) := by
  exact congrArg (toCube (n + 1)) (evenWord_cons n false b false p)

def psiPath (n : Nat) (x : Cube n) : Path (2 * (n + 1)) .one .psi :=
  evenFrom n false true (ofCube n x)

def psiCube (n : Nat) (p : Path (2 * (n + 1)) .one .psi) : Cube n :=
  toCube n (evenWord n false true p)

theorem psiCube_psiPath (n : Nat) (x : Cube n) :
    psiCube n (psiPath n x) = x := by
  simp only [psiCube, psiPath, evenWord_evenFrom, toCube_ofCube]

theorem psiPath_psiCube (n : Nat) (p : Path (2 * (n + 1)) .one .psi) :
    psiPath n (psiCube n p) = p := by
  simp only [psiCube, psiPath, ofCube_toCube]
  exact evenFrom_evenWord n false true p

def sigmaPath (n : Nat) (x : Cube n) : Path (2 * n + 1) .one .sigma :=
  oddFrom n false (ofCube n x)

def sigmaCube (n : Nat) (p : Path (2 * n + 1) .one .sigma) : Cube n :=
  toCube n (oddWord n false p)

theorem sigmaCube_sigmaPath (n : Nat) (x : Cube n) :
    sigmaCube n (sigmaPath n x) = x := by
  simp only [sigmaCube, sigmaPath, oddWord_oddFrom, toCube_ofCube]

theorem sigmaPath_sigmaCube (n : Nat) (p : Path (2 * n + 1) .one .sigma) :
    sigmaPath n (sigmaCube n p) = p := by
  simp only [sigmaCube, sigmaPath, ofCube_toCube]
  exact oddFrom_oddWord n false p

theorem oddFrom_injective (n : Nat) (a : Bool) :
    Function.Injective (oddFrom n a) := by
  intro s t h
  have hc := congrArg (oddWord n a) h
  simpa only [oddWord_oddFrom] using hc

theorem evenFrom_injective (n : Nat) (a c : Bool) :
    Function.Injective (evenFrom n a c) := by
  intro s t h
  have hc := congrArg (evenWord n a c) h
  simpa only [evenWord_evenFrom] using hc

def oddPaths (n : Nat) (a : Bool) : List (Path (2 * n + 1) (outer a) .sigma) :=
  (words n).map (oddFrom n a)

def evenPaths (n : Nat) (a c : Bool) :
    List (Path (2 * (n + 1)) (outer a) (outer c)) :=
  (words n).map (evenFrom n a c)

theorem oddPaths_nodup (n : Nat) (a : Bool) : (oddPaths n a).Nodup := by
  exact List.Pairwise.map (oddFrom n a)
    (fun _ _ hne he => hne (oddFrom_injective n a he)) (words_nodup n)

theorem evenPaths_nodup (n : Nat) (a c : Bool) : (evenPaths n a c).Nodup := by
  exact List.Pairwise.map (evenFrom n a c)
    (fun _ _ hne he => hne (evenFrom_injective n a c he)) (words_nodup n)

theorem oddPaths_complete (n : Nat) (a : Bool)
    (p : Path (2 * n + 1) (outer a) .sigma) : p ∈ oddPaths n a :=
  List.mem_map.mpr ⟨oddWord n a p, words_complete n _, oddFrom_oddWord n a p⟩

theorem evenPaths_complete (n : Nat) (a c : Bool)
    (p : Path (2 * (n + 1)) (outer a) (outer c)) : p ∈ evenPaths n a c :=
  List.mem_map.mpr ⟨evenWord n a c p, words_complete n _, evenFrom_evenWord n a c p⟩

theorem oddPaths_length (n : Nat) (a : Bool) : (oddPaths n a).length = 2 ^ n := by
  simp only [oddPaths, List.length_map, words_length]

theorem evenPaths_length (n : Nat) (a c : Bool) :
    (evenPaths n a c).length = 2 ^ n := by
  simp only [evenPaths, List.length_map, words_length]

theorem paths_odd_outer_sigma_length (n : Nat) (a : Bool) :
    (paths (2 * n + 1) (outer a) .sigma).length = 2 ^ n := by
  have hle := (paths_nodup (2 * n + 1) (outer a) .sigma).length_le_of_subset
    (fun p _ => oddPaths_complete n a p)
  have hge := (oddPaths_nodup n a).length_le_of_subset
    (fun p _ => paths_complete p)
  rw [oddPaths_length] at hle hge
  omega

theorem paths_even_outer_outer_length (n : Nat) (a c : Bool) :
    (paths (2 * (n + 1)) (outer a) (outer c)).length = 2 ^ n := by
  have hle := (paths_nodup (2 * (n + 1)) (outer a) (outer c)).length_le_of_subset
    (fun p _ => evenPaths_complete n a c p)
  have hge := (evenPaths_nodup n a c).length_le_of_subset
    (fun p _ => paths_complete p)
  rw [evenPaths_length] at hle hge
  omega

theorem paths_even_sigma_sigma_length (n : Nat) :
    (paths (2 * n) .sigma .sigma).length = 2 ^ n := by
  cases n with
  | zero => rfl
  | succ n =>
    change ((paths (2 * n + 1) .one .sigma).map (Path.cons Edge.sigma_one) ++
      (paths (2 * n + 1) .psi .sigma).map (Path.cons Edge.sigma_psi)).length = _
    rw [List.length_append, List.length_map, List.length_map]
    have ho := paths_odd_outer_sigma_length n false
    have hp := paths_odd_outer_sigma_length n true
    change (paths (2 * n + 1) .one .sigma).length = 2 ^ n at ho
    change (paths (2 * n + 1) .psi .sigma).length = 2 ^ n at hp
    rw [ho, hp, Nat.pow_succ]
    omega

theorem paths_odd_sigma_outer_length (n : Nat) (c : Bool) :
    (paths (2 * n + 1) .sigma (outer c)).length = 2 ^ n := by
  cases n with
  | zero => cases c <;> rfl
  | succ n =>
    change ((paths (2 * (n + 1)) .one (outer c)).map (Path.cons Edge.sigma_one) ++
      (paths (2 * (n + 1)) .psi (outer c)).map (Path.cons Edge.sigma_psi)).length = _
    rw [List.length_append, List.length_map, List.length_map]
    have ho := paths_even_outer_outer_length n false c
    have hp := paths_even_outer_outer_length n true c
    change (paths (2 * (n + 1)) .one (outer c)).length = 2 ^ n at ho
    change (paths (2 * (n + 1)) .psi (outer c)).length = 2 ^ n at hp
    rw [ho, hp, Nat.pow_succ]
    omega

theorem paths_even_outer_sigma_empty (n : Nat) (a : Bool) :
    paths (2 * n) (outer a) .sigma = [] := by
  apply paths_eq_nil_of_parity
  cases a <;> simp only [outer, chargeParity] <;> omega

theorem paths_even_sigma_outer_empty (n : Nat) (c : Bool) :
    paths (2 * n) .sigma (outer c) = [] := by
  apply paths_eq_nil_of_parity
  cases c <;> simp only [outer, chargeParity] <;> omega

theorem paths_odd_outer_outer_empty (n : Nat) (a c : Bool) :
    paths (2 * n + 1) (outer a) (outer c) = [] := by
  apply paths_eq_nil_of_parity
  cases a <;> cases c <;> simp only [outer, chargeParity] <;> omega

theorem paths_odd_sigma_sigma_empty (n : Nat) :
    paths (2 * n + 1) .sigma .sigma = [] := by
  apply paths_eq_nil_of_parity
  simp only [chargeParity]
  omega

end Obelisk.Readings.Pairing.PairingIsing.PathCoordinates
