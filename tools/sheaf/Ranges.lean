import Lean
import CombUnipotent

/-!
# Source spans for SHEAF reuse

Read the ranges recorded by Lean itself. Lines are one-based, columns are
zero-based Unicode code point offsets and the end position is exclusive.
Selection ranges locate names, including multiple names in one command.
Emit only resolved project owners. Generated constants without a span
remain in the elaborated declaration index.
-/

open Lean

namespace SheafRanges

set_option maxHeartbeats 0 in
run_cmd do
  let some path ← IO.getEnv "SHEAF_RANGES" | throwError "Set SHEAF_RANGES"
  let env ← getEnv
  let out ← IO.FS.Handle.mk path .write
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`CombUnipotent).isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "Unknown module {mod}"
    for c in data.constants do
      unless env.getModuleIdxFor? c.name == some idx do continue
      let some ranges ← findDeclarationRanges? c.name | continue
      let r := ranges.range
      let s := ranges.selectionRange
      let pos := #[r.pos.line, r.pos.column, r.endPos.line, r.endPos.column,
                   s.pos.line, s.pos.column, s.endPos.line, s.endPos.column]
      out.putStrLn (Json.arr #[toJson mod.toString, toJson c.name.toString, toJson pos]).compress
      count := count + 1
  out.flush
  if count == 0 then throwError "No source ranges found"
  logInfo m!"Exported {count} declaration ranges"

end SheafRanges
