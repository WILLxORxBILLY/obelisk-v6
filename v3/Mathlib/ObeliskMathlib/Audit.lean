/-
Axiom audit for the Mathlib library.

Compiling this file walks every constant whose name starts with `ObeliskMathlib.` and fails
the build if any of them depends on an axiom outside `propext`, `Classical.choice` and
`Quot.sound`. A `sorry` shows up as `sorryAx` and fails it. It proves nothing itself.
-/

import Lean
import ObeliskMathlib.Bridge
import ObeliskMathlib.StokesMatrix
import ObeliskMathlib.HalfTurn
import ObeliskMathlib.TotalsAndPairings
import ObeliskMathlib.Landing
import ObeliskMathlib.FortyFive
import ObeliskMathlib.Folds
import ObeliskMathlib.GramChart
import ObeliskMathlib.PolarBridge
import ObeliskMathlib.ReciprocalObserver
import ObeliskMathlib.HilbertStructure
import ObeliskMathlib.TransportAndInstruments
import ObeliskMathlib.CoherentMixture
import ObeliskMathlib.NonGaussianPorts
import ObeliskMathlib.MediatedAcquisition
import ObeliskMathlib.ApexEmbedding
import ObeliskMathlib.ReferentialComputation
import ObeliskMathlib.ConeMirror
import ObeliskMathlib.MirrorMeasure
import ObeliskMathlib.Polarity
import ObeliskMathlib.GapSelection
import ObeliskMathlib.FourChannels
import ObeliskMathlib.ShannonCells
import ObeliskMathlib.HysteresisRegulator
import ObeliskMathlib.ChiralScattering
import ObeliskMathlib.Acquisition

open Lean Elab Command in
/-- Fail unless every constant under `ObeliskMathlib.` uses only the three standard axioms. -/
elab "#obelisk_mathlib_axiom_audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names : Array Name := env.constants.fold (init := #[]) fun acc name _ =>
    if (`ObeliskMathlib).isPrefixOf name then acc.push name else acc
  if names.isEmpty then
    throwError "axiom audit: found no constants under `ObeliskMathlib`"
  let mut theorems : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for name in names do
    if let some (.thmInfo _) := env.find? name then
      unless name.isInternalDetail do theorems := theorems + 1
    let axioms ← collectAxioms name
    let extra := axioms.filter fun a => !allowed.contains a
    unless extra.isEmpty do bad := bad.push (name, extra)
  unless bad.isEmpty do
    let lines := bad.toList.map fun (n, ax) => m!"{n}: {ax.toList}"
    throwError "axiom audit FAILED:\n{MessageData.joinSep lines "\n"}"
  logInfo m!"axiom audit passed: {names.size} constants under `ObeliskMathlib` ({theorems} stated theorems), none uses an axiom outside {allowed}"

#obelisk_mathlib_axiom_audit
