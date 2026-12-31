import Lean
import CombUnipotent

/-!
# Project-wide axiom check

Run `lake env lean blueprint/Audit.lean` from the Lean project after
`lake build`. This uses elaborated module tables, so it also checks
private declarations and declarations outside the printed blueprint.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Std.HashSet Name := {}
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if !(`CombUnipotent).isPrefixOf mod then continue
    modules := modules.insert mod
    for ci in md.constants do
      decls := decls + 1
      if ci.isTheorem then proofs := proofs + 1
      names := names.push ci.name
  if modules.isEmpty || proofs == 0 then
    throwError "The project import did not load the expected proofs"
  -- Building the library alone can leave files outside the root import.
  let mut missing : Array Name := #[]
  let mut sources := 1  -- the root file itself
  for file in ← System.FilePath.walkDir "CombUnipotent" do
    if file.extension != some "lean" then continue
    let name ← moduleNameOfFileName file none
    sources := sources + 1
    unless modules.contains name do
      missing := missing.push name
  unless missing.isEmpty do
    throwError "Files missing from the root import ({missing.size}). First ten {missing.take 10}"
  unless modules.size == sources do
    throwError "Found {sources} sources but imported {modules.size} project modules"
  -- Load private bodies once and share Lean's traversal across the full inventory.
  let results ← CollectAxioms.handleRequest
    { imports := env.header.imports, searchPath := (← searchPathRef.get).toArray, consts := names } {}
  unless names.size == results.size do throwError "Incomplete axiom report"
  let mut extra : Array (Name × Name) := #[]
  for n in names, axs in results do
    for ax in axs do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        extra := extra.push (n, ax)
  unless extra.isEmpty do
    throwError "Nonstandard axioms in {extra.size} dependencies. First ten {extra.take 10}"
  logInfo m!"Checked {decls} declarations, including {proofs} theorems, in all {sources} modules."
