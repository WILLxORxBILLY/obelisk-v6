import ObeliskV6.Bridges.SwapExtension

/-!
# Join: the twist extends over the swap

Lean core only. `Bridges.SwapExtension` builds `Gt = (Q₈ × ⟨nappe⟩) ⋊ ⟨s⟩`, with `s` acting by the
field exchange `σ = (i ↔ j)`, and proves that `σ` preserves `ω = β ∪ a`. This module extends `ω` to
all of `Gt`. So `2Vect^Ω_{Gt}` is a `ℤ/2`-graded extension of `C = 2Vect^ω_{Q₈ × ℤ/2}` by the swap.

**The structure.** `s` fixes the nappe, so `Gt = Γ × ⟨nappe⟩` with `Γ = Q₈ ⋊ ⟨s⟩` of order 16
(`Gt_split`). The nappe character `a` extends to `Gt`. It is enough to extend `β = x ∪ x ∪ y` from
`Q₈` to `Γ`.

**The stated choice:** `c̄` is one chosen `ℤ/2` 3-cochain on `Γ` extending `β = x ∪ x ∪ y` from
`Q₈` (stored as a 4096-bit table; extensions differ by classes pulled back from `ℤ/2`).
* `cbar_cocycle`: it is a cocycle mod 2.
* `cbar_restricts`: on `Q₈`, `c̄ = x ∪ x ∪ y + δη` mod 2, with `η` explicit. So `c̄/2` extends `β`.
* `Omega = c̄ ∪ a` on `Gt`.
  * `Omega_cocycle`: it is a cocycle mod 2, being the cup product of a cocycle with a
    homomorphism.
  * `Omega_restricts`: on `Q₈ × ⟨nappe⟩` it is `ω + δ(η ∪ a)` mod 2.
* `Omega_extends`: in `ℚ/ℤ`, `Ω/2` is a 4-cocycle on `Gt` whose restriction to `Q₈ × ⟨nappe⟩`
  differs from `ω` by a coboundary.

Why it exists: `β` is the element of order 2 in `H³(Q₈; ℚ/ℤ) ≅ ℤ/8`, four times the Euler class
of the 2-dimensional representation. That representation extends to `Γ`, so its Euler class
does, and so does `β`. The obstruction in `H²(ℤ/2; H³(G₊))` therefore vanishes, and `c̄` is a
witness.
-/
namespace ObeliskV6.Bridges.OmegaExtension

open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Bridges.SwapExtension
open ObeliskV6.Cited.PointedMorita

/-- `Γ = Q₈ ⋊ ⟨s⟩` as `Fin 16`: `8ε + q`. -/
abbrev Γ := Fin 16

def sigQ (q : QuaternionClass.Q) : QuaternionClass.Q := ⟨sQ.getD q.val 0 % 8, by omega⟩

def gmG (u v : Γ) : Γ :=
  let q : QuaternionClass.Q := ⟨u.val % 8, by omega⟩
  let r : QuaternionClass.Q := ⟨v.val % 8, by omega⟩
  let r' := if u.val / 8 = 1 then sigQ r else r
  ⟨8 * ((u.val / 8 + v.val / 8) % 2) + (QuaternionClass.mul q r').val, by
    have := (QuaternionClass.mul q r').isLt; omega⟩

/-- The table of `c̄`: bit `256g + 16h + k`. -/
def cbarTable : Nat :=
  507853317114058316101631891832861706086731414245297406637530837288671324650975115955001563035888834657501034424285199758406219248686082987275216561131526118388441306882272676931882881537619778135631221945654007499823078056165655540285718211419872803453964550909768912258171980037404397171936175010041105059271674737331723224838786848997428090878437520702130307746794829499074351368926689089354814229568850067497463849341752645132040731440798359326367491723545369164474425485529453889203217687511782851387591435799319790242528922775955499770865190379763365814256787932411648081601743989613271451806398975571359415254159483855674946315846196910017217278699365972636532942659345402651062906182712896233647771277562200589417559456124179021401781561799375330308946750974651154496654273526378848007067417170408821671343100576112321044827650661097776101610174769281398352208186908747223619505318552247061924140082735724211926553500641675627978549446216808247493511102195016167570772336323172140143821323267002621217811737585708223159356723921886457477283419709317693827883913609756846842033228181637891211214851398397030870915014643308838528769130084220038571260947868466601228881071103928710128328067422616088117861945226877522948441243648

def cbar (g h k : Γ) : Nat := if cbarTable.testBit (256 * g.val + 16 * h.val + k.val) then 1 else 0

/-- `η` on `Q₈`: bit `8p + q`. -/
def etaTable : Nat := 16341933829504671744

def eta (p q : QuaternionClass.Q) : Nat := if etaTable.testBit (8 * p.val + q.val) then 1 else 0

theorem cbar_cocycle : ∀ g h k l : Γ,
    (cbar h k l + cbar (gmG g h) k l + cbar g (gmG h k) l + cbar g h (gmG k l) + cbar g h k) % 2
      = 0 := by
  decide +kernel

def ιQ (q : QuaternionClass.Q) : Γ := ⟨q.val, by omega⟩

theorem cbar_restricts : ∀ p q r : QuaternionClass.Q,
    (cbar (ιQ p) (ιQ q) (ιQ r) + QuaternionClass.c3 p q r + eta q r + eta (QuaternionClass.mul p q) r
      + eta p (QuaternionClass.mul q r) + eta p q) % 2 = 0 := by
  decide +kernel

/-! ## `Gt = Γ × ⟨nappe⟩` -/

/-- `Gt → Γ`: forget the nappe. -/
def toΓ (u : Gt) : Γ := ⟨8 * (u.val / 16) + u.val % 8, by omega⟩

/-- The nappe character on `Gt`. -/
def ta (u : Gt) : Nat := u.val / 8 % 2

theorem Gt_split : (∀ u v : Gt, toΓ (tmul u v) = gmG (toΓ u) (toΓ v) ∧
    ta (tmul u v) = (ta u + ta v) % 2) ∧
    ∀ g : Γ, ∀ e : Fin 2, ∃ u : Gt, toΓ u = g ∧ ta u = e.val := by
  decide +kernel

/-- `Ω = c̄ ∪ a`. -/
def Omega (u v w z : Gt) : Nat := cbar (toΓ u) (toΓ v) (toΓ w) * ta z

theorem cbar_le : ∀ g h k : Γ, cbar g h k ≤ 1 := by decide +kernel

theorem Omega_cocycle (u v w z y : Gt) :
    (Omega v w z y + Omega (tmul u v) w z y + Omega u (tmul v w) z y + Omega u v (tmul w z) y
      + Omega u v w (tmul z y) + Omega u v w z) % 2 = 0 := by
  have hs := Gt_split.1
  have hc := cbar_cocycle (toΓ u) (toΓ v) (toΓ w) (toΓ z)
  simp only [Omega, (hs _ _).1, (hs _ _).2] at *
  have b1 : ta y ≤ 1 := by unfold ta; omega
  have b2 : ta z ≤ 1 := by unfold ta; omega
  have b3 := cbar_le (toΓ u) (toΓ v) (toΓ w)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp b1 with e1 | e1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp b2 with e2 | e2 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp b3 with e3 | e3 <;>
  simp only [e1, e2, e3] <;> omega

/-- `G₊ = Q₈ × ⟨nappe⟩` inside `Gt`. -/
def ι (g : G) : Gt := ⟨g.val, by omega⟩

/-- `η ∪ a` on `G₊`. -/
def etaA (g h k : G) : Nat := eta (pq g) (pq h) * aa k

/-- On `G₊`, `Ω = ω + δ(η ∪ a)` mod 2. -/
def OmegaMinus (g h k l : G) : Nat := Omega (ι g) (ι h) (ι k) (ι l) + om g h k l

theorem Omega_restricts : halfTriv gmul OmegaMinus univ etaA = true := by
  decide +kernel

/-- **The twist extends over the swap**: `Ω/2` restricted to `G₊` is `ω` up to a coboundary. -/
theorem Omega_extends : TrivialOn gmul univ (half4 OmegaMinus) :=
  trivial_of_halfTriv gmul OmegaMinus univ univ _ (fun _ h => h) Omega_restricts

end ObeliskV6.Bridges.OmegaExtension
