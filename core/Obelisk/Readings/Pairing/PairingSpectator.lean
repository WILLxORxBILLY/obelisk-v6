import Obelisk.Readings.Ceiling

/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. The spectator lemma applied to four endpoints with one singlet per cell. -/

/-!
# The spectator lemma, symmetry form, on four endpoint qubits

Model: a qubit at each of 4 endpoints; a cell is a singlet on its two endpoints;
a pairing of the 4 endpoints is the product of its two singlets. Re-pairing = exchange of
endpoints. Operators and states are integer coefficient functions on Pauli labels `X^x Z^z`
(`x z : Fin 16`, bit `q` = qubit `q`); `4|s⟩⟨s|` = `1 − XX + WW − ZZ` (`W = XZ`), `2·SWAP` =
`1 + XX − WW + ZZ`.

A transcript is `Obelisk.Ceiling.Sys.run`: one tick replaces the state `ρ` by `[H, ρ]` (the
commutator, no factor `i`) and adds the drive `u · D`; the reading is the port pairing
`Σ_{(c,a,b)∈O} c · sgn(b·a) · ρ(a,b)` (proportional to `tr(O ρ)`).

* `spectator` : abstract form. A self-map `U` of the state space that commutes with the step,
  fixes the drive, respects addition and leaves the reading unchanged gives identical transcripts
  for `x` and `U x`. This is `intertwined_readings` with both systems equal.
* `relabel_spectator` : the instance. If a qubit relabelling `p` (involution, xor-linear,
  preserving the symplectic sign) maps the Hamiltonian's term list to a permutation of itself,
  fixes the port and the drive, then `ρ` and `ρ ∘ p` give identical transcripts, for every drive
  sequence and every number of steps.
* Consequences and converses on explicit Hamiltonians (§4–5).
-/
namespace ObeliskPairing.PairingSpectator.Spectator
open Obelisk.Ceiling

/-! ## 1. Abstract form -/

/-- **Spectator lemma, symmetry form.** -/
theorem spectator {S U O : Type} (σ : Sys S U O) (V : S → S)
    (hstep : ∀ x, V (σ.step x) = σ.step (V x)) (hinj : ∀ u, V (σ.inj u) = σ.inj u)
    (hadd : ∀ x y, V (σ.add x y) = σ.add (V x) (V y)) (hread : ∀ x, σ.read (V x) = σ.read x) :
    ∀ (us : List U) (x : S), σ.read (σ.run (V x) us) = σ.read (σ.run x us) :=
  intertwined_readings σ σ V hstep hinj hadd hread

/-! ## 2. Four qubits in the `X^x Z^z` basis -/

abbrev L := Fin 16
abbrev State := L → L → Int
/-- A term `c · X^a Z^b`. -/
abbrev Term := Int × L × L

def dot (a b : L) : Bool :=
  let c := a.val &&& b.val
  c.testBit 0 ^^ c.testBit 1 ^^ c.testBit 2 ^^ c.testBit 3

def sgn (b : Bool) : Int := if b then -1 else 1

/-- `[X^a Z^b, X^c Z^d] = kap · X^(a⊕c) Z^(b⊕d)`. -/
def kap (a b c d : L) : Int := sgn (dot b c) - sgn (dot d a)

/-- Coefficients of `[H, ρ]`. -/
def step (H : List Term) (ρ : State) : State := fun x z =>
  (H.map (fun t => t.1 * kap t.2.1 t.2.2 (t.2.1 ^^^ x) (t.2.2 ^^^ z) *
    ρ (t.2.1 ^^^ x) (t.2.2 ^^^ z))).sum

/-- Port reading, proportional to `tr(O ρ)`. -/
def read (O : List Term) (ρ : State) : Int :=
  (O.map (fun t => t.1 * sgn (dot t.2.2 t.2.1) * ρ t.2.1 t.2.2)).sum

def sys (H O : List Term) (D : State) : Sys State Int Int where
  step := step H
  inj u := fun x z => u * D x z
  add f g := fun x z => f x z + g x z
  read := read O

def relabel (p : L → L) (ρ : State) : State := fun x z => ρ (p x) (p z)

def tmap (p : L → L) (t : Term) : Term := (t.1, p t.2.1, p t.2.2)

theorem perm_sum {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## 3. Relabelling symmetry ⇒ identical transcripts -/

section Relabel
variable (p : L → L) (hinv : ∀ a, p (p a) = a) (hxor : ∀ a b, p (a ^^^ b) = p a ^^^ p b)
  (hdot : ∀ a b, dot (p a) (p b) = dot a b)
include hinv hxor hdot

theorem step_relabel (H : List Term) (hH : (H.map (tmap p)).Perm H) (ρ : State) :
    relabel p (step H ρ) = step H (relabel p ρ) := by
  funext x z
  refine Eq.trans ?_ (perm_sum (hH.map _))
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c, a, b⟩ _
  show c * kap a b (a ^^^ p x) (b ^^^ p z) * ρ (a ^^^ p x) (b ^^^ p z) =
    c * kap (p a) (p b) (p a ^^^ x) (p b ^^^ z) * ρ (p (p a ^^^ x)) (p (p b ^^^ z))
  have e1 : p a ^^^ x = p (a ^^^ p x) := by rw [hxor, hinv]
  have e2 : p b ^^^ z = p (b ^^^ p z) := by rw [hxor, hinv]
  rw [e1, e2, hinv, hinv]
  unfold kap
  rw [hdot, hdot]

theorem read_relabel (O : List Term) (hO : (O.map (tmap p)).Perm O) (ρ : State) :
    read O (relabel p ρ) = read O ρ := by
  refine Eq.trans ?_ (perm_sum (hO.map _))
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c, a, b⟩ _
  show c * sgn (dot b a) * ρ (p a) (p b) = c * sgn (dot (p b) (p a)) * ρ (p a) (p b)
  rw [hdot]

/-- **Spectator lemma on the endpoint qubits.** A relabelling symmetry of the Hamiltonian, the
port and the drive makes `ρ` and `ρ ∘ p` indistinguishable by every transcript. -/
theorem relabel_spectator (H O : List Term) (D : State)
    (hH : (H.map (tmap p)).Perm H) (hO : (O.map (tmap p)).Perm O)
    (hD : ∀ x z, D (p x) (p z) = D x z) (us : List Int) (ρ : State) :
    read O ((sys H O D).run (relabel p ρ) us) = read O ((sys H O D).run ρ us) :=
  spectator (sys H O D) (relabel p) (step_relabel p hinv hxor hdot H hH)
    (fun u => by funext x z; show u * D (p x) (p z) = u * D x z; rw [hD])
    (fun _ _ => rfl) (read_relabel p hinv hxor hdot O hO) us ρ

end Relabel

/-! ## 4. Singlet pairings and the exchange of endpoints 1 and 2 -/

/-- Exchange of qubits 1 and 2 on a label. -/
def pi12 (a : L) : L := if a.val.testBit 1 = a.val.testBit 2 then a else a ^^^ 6

theorem pi12_inv : ∀ a, pi12 (pi12 a) = a := by decide +kernel
theorem pi12_xor : ∀ a b, pi12 (a ^^^ b) = pi12 a ^^^ pi12 b := by decide +kernel
theorem pi12_dot : ∀ a b, dot (pi12 a) (pi12 b) = dot a b := by decide +kernel

def ofList (T : List Term) : State := fun x z =>
  (T.map (fun t => if t.2.1 = x ∧ t.2.2 = z then t.1 else 0)).sum

/-- `16 |s₀₁ s₂₃⟩⟨·|`, pairing (01)(23). -/
def LA : List Term := [(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3),
  (1, 3, 12), (-1, 3, 15), (-1, 12, 0), (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0),
  (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
/-- Pairing (02)(13). -/
def LB : List Term := [(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5),
  (1, 5, 10), (-1, 5, 15), (-1, 10, 0), (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0),
  (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
/-- Pairing (03)(12). -/
def LC : List Term := [(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6),
  (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6), (1, 9, 9), (-1, 9, 15), (1, 15, 0),
  (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]

def rA : State := ofList LA
def rB : State := ofList LB
def rC : State := ofList LC

/-- Exchanging endpoints 1 and 2 turns pairing (01)(23) into (02)(13). -/
theorem relabel_A : relabel pi12 rA = rB := by
  have h : ∀ x z : L, rA (pi12 x) (pi12 z) = rB x z := by decide +kernel
  funext x z
  exact h x z

/-- `2·SWAP_ij`. -/
def swap2 (m : L) : List Term := [(1, 0, 0), (1, m, 0), (-1, m, m), (1, 0, m)]
def Zq (m : L) : List Term := [(1, 0, m)]

def portZ0 : List Term := Zq 1
def portX0 : List Term := [(1, 1, 0)]
def portZ0Z1 : List Term := Zq 3

/-- Exchange-symmetric boundary Hamiltonian: `2SWAP₀₁ + 2SWAP₀₂ + Z₁ + Z₂`. -/
def Hsym : List Term := swap2 3 ++ swap2 5 ++ Zq 2 ++ Zq 4
/-- Pure re-pairing of the far endpoints: `2SWAP₁₂`. -/
def Hpure : List Term := swap2 6
/-- One exchange reaching the port plus a field: `2SWAP₀₁ + Z₁`. -/
def Hdep : List Term := swap2 3 ++ Zq 2
/-- No exchange term at all: `X₀X₁ + Z₁`. -/
def Hxx : List Term := [(1, 3, 0)] ++ Zq 2
/-- A separated example: `X₀X₃ + Z₃ + 2SWAP₁₂ + Z₁`. -/
def Hsep : List Term := [(1, 9, 0)] ++ Zq 8 ++ swap2 6 ++ Zq 2

/-- Drive at the port (`Z₀`), additive. -/
def driveZ0 : State := ofList portZ0

theorem Hsym_sym : (Hsym.map (tmap pi12)).Perm Hsym := by decide +kernel
theorem Hpure_sym : (Hpure.map (tmap pi12)).Perm Hpure := by decide +kernel
theorem portZ0_sym : (portZ0.map (tmap pi12)).Perm portZ0 := by decide +kernel
theorem driveZ0_sym : ∀ x z, driveZ0 (pi12 x) (pi12 z) = driveZ0 x z := by decide +kernel

/-- **Blind, for every drive sequence and every number of steps:** under the exchange-symmetric
boundary Hamiltonian, port `Z₀` cannot tell (01)(23) from (02)(13). -/
theorem Hsym_blind_AB (us : List Int) :
    read portZ0 ((sys Hsym portZ0 driveZ0).run rB us) =
      read portZ0 ((sys Hsym portZ0 driveZ0).run rA us) := by
  rw [← relabel_A]
  exact relabel_spectator pi12 pi12_inv pi12_xor pi12_dot Hsym portZ0 driveZ0 Hsym_sym
    portZ0_sym driveZ0_sym us rA

/-- **Pure re-pairing stays blind:** `2SWAP₁₂` alone, same conclusion. -/
theorem Hpure_blind_AB (us : List Int) :
    read portZ0 ((sys Hpure portZ0 driveZ0).run rB us) =
      read portZ0 ((sys Hpure portZ0 driveZ0).run rA us) := by
  rw [← relabel_A]
  exact relabel_spectator pi12 pi12_inv pi12_xor pi12_dot Hpure portZ0 driveZ0 Hpure_sym
    portZ0_sym driveZ0_sym us rA

/-! ## 5. Converses and limits, by kernel computation (undriven, `k` ticks) -/

def zeroD : State := fun _ _ => 0

/-- Reading after `k` undriven ticks. -/
def tr (H O : List Term) (ρ : State) (k : Nat) : Int :=
  read O ((sys H O zeroD).run ρ (List.replicate k 0))

/-- One-endpoint readings see no pairing at `k = 0`; a two-endpoint port does. -/
theorem one_endpoint_blind_0 :
    tr [] portZ0 rA 0 = 0 ∧ tr [] portZ0 rB 0 = 0 ∧ tr [] portZ0 rC 0 = 0 ∧
    tr [] portX0 rA 0 = 0 ∧ tr [] portX0 rB 0 = 0 ∧ tr [] portX0 rC 0 = 0 := by
  decide +kernel
theorem two_endpoint_sees : tr [] portZ0Z1 rA 0 = -1 ∧ tr [] portZ0Z1 rB 0 = 0 := by
  decide +kernel

/-- **Converse:** one exchange touching the port (with a field on its partner) makes the
transcript depend on the pairing at step 2. -/
theorem Hdep_sees : tr Hdep portZ0 rA 2 = -8 ∧ tr Hdep portZ0 rB 2 = 0 := by decide +kernel

/-- Dependence without any exchange term: `X₀X₁ + Z₁`. The criterion is symmetry, not term type. -/
theorem Hxx_sees : tr Hxx portZ0 rA 2 = -4 ∧ tr Hxx portZ0 rB 2 = 0 := by decide +kernel

/-- The symmetric boundary Hamiltonian is blind only inside the orbit of the symmetry: (03)(12) differs. -/
theorem Hsym_sees_C : tr Hsym portZ0 rA 2 = -8 ∧ tr Hsym portZ0 rC 2 = 0 := by decide +kernel

/-- **Not covered by `relabel_spectator`:** `Hsep` has no relabelling symmetry exchanging
(01)(23) and (02)(13), yet port `Z₀` reads them equally for `k ≤ 4` (computed), while (03)(12)
differs at `k = 2`. The mechanism is support (the port's commutators stay on endpoints {0,3});
the support form is not proved here. -/
theorem Hsep_equal_AB_upto4 :
    ∀ k, k ≤ 4 → tr Hsep portZ0 rA k = tr Hsep portZ0 rB k := by decide +kernel
theorem Hsep_sees_C : tr Hsep portZ0 rA 2 = 0 ∧ tr Hsep portZ0 rC 2 = -4 := by decide +kernel

end ObeliskPairing.PairingSpectator.Spectator

