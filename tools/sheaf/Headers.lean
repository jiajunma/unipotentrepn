import Lean
import CombUnipotent

/-!
# Read the propositions attached to project declarations

Render the full type, including section parameters and instance hypotheses.
When a binder's type is a proposition, identify it explicitly. Do not drop
dependent hypotheses or replace an indexed family by one of its values.
-/

open Lean Meta Elab Command

namespace SheafHeaders

private def render (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty 220

private def header (e : Expr) : MetaM Json := do
  let formula ← render e
  forallTelescope e fun xs body => do
    let mut binders := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      binders := binders.push (Json.arr #[toJson (← render x), toJson (← render d.type),
        toJson (← isProp d.type), toJson (d.binderInfo == .instImplicit)])
    return Json.mkObj [("formula", toJson formula), ("binders", Json.arr binders),
      ("result", toJson (← render body))]

-- Long section contexts can otherwise turn the entire conclusion into an ellipsis.
set_option pp.deepTerms true in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let some path ← IO.getEnv "SHEAF_HEADERS" | throwError "Set SHEAF_HEADERS"
  let requested := (← IO.FS.lines (path ++ ".names")).foldl
    (init := ({} : Std.HashSet String)) fun s n => s.insert n
  let env ← getEnv
  let out ← IO.FS.Handle.mk path .write
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (Name.mkSimple "CombUnipotent").isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "Unknown module {mod}"
    for c in data.constants do
      unless requested.contains c.name.toString do continue
      unless env.getModuleIdxFor? c.name == some idx do continue
      let h ← liftTermElabM do header c.type
      let doc ← findDocString? env c.name
      out.putStrLn (Json.arr #[toJson mod.toString, toJson c.name.toString, h, toJson doc]).compress
      count := count + 1
  out.flush
  logInfo m!"Extracted {count} headers from {requested.size} requested names"
  unless count == requested.size do throwError "Incomplete extraction"

end SheafHeaders
