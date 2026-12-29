import Lean

/-!
Record completed lean4hpc inspections and remove unchanged targets from a proposed
batch. A source review determines which batches and modules are reusable. See
VERIFICATION.md. This file is a bookkeeping tool and imports no project theorem.
-/

namespace Papers.Replay

open Lean

structure Target where
  owner : String
  name : String
  requested : String
  spec : String
  projection : String
  deriving Repr

structure Record where
  batch : String
  target : Target
  kind : String
  specOwner : String

/-- A statement check also covers a plain request of the same kind. An instance
check and a check of the underlying kernel declaration have separate meanings. -/
def covers (active affected : List String) (r : Record) (t : Target) : Bool :=
  active.contains r.batch && !affected.contains t.owner &&
  (t.projection == "-" || r.target.projection == t.projection) &&
  r.target.owner == t.owner && r.target.name == t.name && r.target.requested == t.requested &&
    (t.spec == "-" || (r.target.spec == t.spec && !affected.contains r.specOwner))

def pending (active affected : List String) (done : List Record) (ts : List Target) :=
  ts.filter fun t ↦ !(done.any fun r ↦ covers active affected r t)

theorem mem_pending (active affected : List String) (done : List Record)
    (ts : List Target) (t : Target) :
    t ∈ pending active affected done ts ↔
      t ∈ ts ∧ ∀ r ∈ done, covers active affected r t = false := by
  simp [pending]

theorem affected_kept {active affected : List String} {done : List Record}
    {ts : List Target} {t : Target} (ht : t ∈ ts) (hm : t.owner ∈ affected) :
    t ∈ pending active affected done ts := by
  rw [mem_pending]
  exact ⟨ht,fun r _ ↦ by simp [covers,hm]⟩

theorem unchanged_skipped {active affected : List String} {done : List Record} {r : Record}
    {ts : List Target} {t : Target} (hr : r ∈ done) (hc : covers active affected r t = true) :
    t ∉ pending active affected done ts := by
  intro ht
  have := ((mem_pending _ _ _ _ _).mp ht).2 r hr
  simp [hc] at this

private def ensure (b : Bool) (msg : String) : Except String Unit :=
  unless b do throw msg

private def field (j : Json) (k : String) := j.getObjVal? k
private def str (j : Json) (k : String) := j.getObjValAs? String k

private def clean (s : String) : Bool :=
  !s.isEmpty && !(s.toList.any fun c ↦ c == '\t' || c == '\n' || c == '\r')

private def row (fields : List String) : Except String String := do
  ensure (fields.all clean) "empty or multiline field"
  return String.intercalate "\t" fields

private def parseTarget (j : Json) : Except String Target := do
  let fields := (← j.getObj?).toList.map Prod.fst
  ensure (fields.all (["module","theorem","kind","statement","projection_of"].contains ·))
    "unrecognized target field, review manually"
  let get (k d : String) := if fields.contains k then str j k else .ok d
  return ⟨← str j "module", ← str j "theorem", ← get "kind" "theorem", ← get "statement" "-",
    ← get "projection_of" "-"⟩

private def inspect (batch : String) (replayed : List String) (i : Json) :
    Except String String := do
  let t ← parseTarget (← field i "target")
  let e ← field i "evidence"
  let kind ← str e "kind"
  ensure ((← field e "ok") == .bool true && (← field e "forbidden") == .arr #[] &&
    (← str e "module") == t.owner && (← str e "declaration") == t.name &&
    replayed.contains t.owner) ("unconfirmed declaration " ++ t.name)
  ensure (kind == t.requested || t.requested == "instance") ("wrong kind for " ++ t.name)
  let specOwner ← if t.spec == "-" then pure "-" else do
    ensure ((← field e "target_matches") == .bool true) ("unmatched specification " ++ t.spec)
    str e "statement_module"
  let projection := (str e "projection_of").toOption.getD "-"
  ensure (t.projection == "-" || t.projection == projection) ("wrong projection for " ++ t.name)
  let axioms ← e.getObjValAs? (Array String) "axioms"
  ensure (axioms.all (["propext","Classical.choice","Quot.sound"].contains ·))
    ("review nonstandard axioms for " ++ t.name)
  row [batch,t.owner,t.name,t.requested,kind,t.spec,specOwner,projection,← str e "type_sha256",
    if axioms.isEmpty then "-" else String.intercalate "," axioms.toList]

def header := "batch\tmodule\tdeclaration\trequested\tkind\tstatement\tstatement_module\tprojection_of\ttype_sha256\taxioms"

private def receipt (batch : String) (j : Json) : Except String (List String) := do
  let s ← field j "slurm"
  ensure ((← str j "status") == "passed" && (← str s "state") == "COMPLETED" &&
    (← str s "code") == "0:0" && (← field s "complete") == .bool true &&
    (← field s "logged") == .bool true) ("incomplete receipt " ++ batch)
  let c ← field j "comparison"
  ensure ((← field j "source_changes") == Json.mkObj []) ("source mismatch " ++ batch)
  if c != .null then
    ensure ((← field c "changes") == Json.mkObj []) ("snapshot mismatch " ++ batch)
  let ms ← (← (← field j "replay").getArr?).toList.mapM fun r ↦ do
    ensure ((← field r "cache_hit") == .bool false) ("cached replay for " ++ batch)
    str r "module"
  let xs := (← (← field j "inspections").getArr?).toList
  ensure (!xs.isEmpty) ("empty receipt " ++ batch)
  xs.mapM (inspect batch ms)

private def readRecords (content : String) : Except String (List Record) := do
  let lines := (content.splitOn "\n").filter (!·.isEmpty)
  ensure (lines.head? == some header) "wrong replay header"
  lines.tail.mapM fun l ↦ do
    let [b,m,n,k,w,s,u,p,_,_] := l.splitOn "\t" | throw "bad replay row"
    return ⟨b,⟨m,n,k,s,p⟩,w,u⟩

private def names (s : String) := if s == "-" then [] else s.splitOn ","

private def select (done : List Record) (active affected : List String)
    (input : Json) : Except String Json := do
  let xs ← input.getArr?
  let mut out := #[]
  for j in xs do
    let t ← parseTarget j
    if !(pending active affected done [t]).isEmpty then out := out.push j
  return .arr out

def run (args : List String) : IO Unit := do
  match args with
  | ["record",batch,file] =>
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let rs ← IO.ofExcept (receipt batch j)
    IO.println (String.intercalate "\n" rs)
  | ["header"] => IO.println header
  | ["pending",ledger,batches,affected,plan] =>
    let rs ← IO.ofExcept (readRecords (← IO.FS.readFile ledger))
    let js ← IO.ofExcept (Json.parse (← IO.FS.readFile plan))
    IO.println (← IO.ofExcept (select rs (names batches) (names affected) js)).pretty
  | _ => throw (IO.userError "expected header, record BATCH RESULT or pending LEDGER BATCHES AFFECTED PLAN")

end Papers.Replay

def main := Papers.Replay.run
