import Lean
import CombUnipotent

/-!
# SHEAF declaration inventory

Run after the root build with SHEAF_INVENTORY set to a private output path.
The companion .imports stream records the direct project imports of every
module, including files that define no constants.
Keep references in types separate from those in values. These are syntactic
references in the elaborated library. A mathematical step may use several
declarations and a declaration may include implicit instances.
-/

open Lean

namespace SheafInventory

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def refs (env : Environment) (e : Expr) : Array String :=
  let names := e.getUsedConstants.filter fun n =>
    match env.getModuleIdxFor? n with
    | some i => (`CombUnipotent).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  (names.map fun n => n.toString).qsort (· < ·)

set_option maxHeartbeats 0 in
run_cmd do
  let some path ← IO.getEnv "SHEAF_INVENTORY" | throwError "Set SHEAF_INVENTORY"
  let env ← getEnv
  let out ← IO.FS.Handle.mk path .write
  let graph ← IO.FS.Handle.mk (path ++ ".imports") .write
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`CombUnipotent).isPrefixOf mod do continue
    let deps := data.imports.filterMap fun i =>
      if (`CombUnipotent).isPrefixOf i.module then some i.module.toString else none
    graph.putStrLn (Json.mkObj [("module", toJson mod.toString), ("imports", toJson deps)]).compress
    -- Scoped instances need not be active in the root namespace.
    let some idx := env.getModuleIdx? mod | throwError "Unknown module {mod}"
    let registered := (Meta.instanceExtension.ext.getModuleEntries env idx).filterMap fun
      | .global entry | .scoped _ entry => entry.globalName?
    for c in data.constants do
      let values := (c.value? (allowOpaque := true)).map (refs env) |>.getD #[]
      let owner := (env.getModuleIdxFor? c.name).map fun i => env.header.moduleNames[i.toNat]!
      let line := (← findDeclarationRanges? c.name).map fun r => r.selectionRange.pos.line
      let row := Json.mkObj [
        ("owner", toJson (owner.map Name.toString)), ("line", toJson line),
        ("module", toJson mod.toString), ("name", toJson c.name.toString),
        ("kind", toJson (kind c)), ("instance", toJson (registered.contains c.name)),
        ("projection", toJson ((env.getProjectionStructureName? c.name).map Name.toString)),
        ("type", toJson (refs env c.type)), ("value", toJson values)]
      out.putStrLn row.compress
      count := count + 1
  graph.flush
  out.flush
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Exported {count} declarations"

end SheafInventory
