import Lean
import CombUnipotent

/-!
A static reader for the labelled statements in this project's TeX chapters.
Run `lake env lean blueprint/Reader.lean` from the Lean directory after `lake build`.
The labels are the permanent tags. Source links and axiom checks come from
the imported Lean environment, so an unresolved reference stops generation.
-/

open Lean Elab Command
namespace Blueprint

structure Item where
  kind : String := ""
  title : String := ""
  tag : String := ""
  decls : List String := []
  uses : List String := []
  leanok : Bool := false
  body : String := ""
  file : String := ""
  line : Nat := 0
  deriving Inhabited

def trim (s : String) := s.trimAscii.toString

def inside (s : String) := trim (((s.dropWhile (· != '{')).drop 1).dropEnd 1).toString

def entries (s : String) := ((inside s).splitOn ",").map trim |>.filter (· != "")

def kinds := ["definition","theorem","proposition","lemma","corollary","remark","proof"]

def parseChapter (file src : String) : Array Item := Id.run do
  let mut out := #[]
  let mut i : Item := {}
  let mut line := 0
  for row in src.splitOn "\n" do
    line := line + 1
    let s := trim row
    if s.startsWith "%" then continue
    let beginKind := kinds.find? fun k => s.startsWith ("\\begin{" ++ k ++ "}")
    if s.startsWith "\\chapter{" || s.startsWith "\\section{" || beginKind.isSome then
      if i.kind != "" then out := out.push i
      if let some k := beginKind then
        let title := ((s.dropWhile (· != '[')).drop 1).dropEnd 1
        i := {kind := k, title := title.toString, file, line}
      else
        i := {kind := if s.startsWith "\\chapter" then "chapter" else "section", title := inside s, file, line}
    else if s.startsWith "\\label{" then i := {i with tag := inside s}
    else if s.startsWith "\\lean{" then i := {i with decls := i.decls ++ entries s}
    else if s.startsWith "\\uses{" then i := {i with uses := i.uses ++ entries s}
    else if s == "\\leanok" then i := {i with leanok := true}
    else if kinds.any (fun k => s == "\\end{" ++ k ++ "}") then
      out := out.push i
      i := {kind := "text", file, line}
    else i := {i with body := i.body ++ s ++ "\n"}
  if i.kind != "" then out := out.push i
  return out.filter fun j => j.kind != "text" || trim j.body != ""

/-- A proof has no tag of its own. Its dependencies belong to the preceding
statement, both in the directed graph and in the reverse links. -/
def withProof (i : Item) (p : Option Item) : Item :=
  match p with
  | some proof =>
    if proof.kind == "proof" then
      {i with uses := (i.uses ++ proof.uses).eraseDups}
    else i
  | none => i

theorem mem_withProof (i p : Item) (hp : p.kind = "proof") (t : String) :
    t ∈ (withProof i (some p)).uses ↔ t ∈ i.uses ∨ t ∈ p.uses := by
  simp [withProof,hp]

/-- Match the ordered inputs against the chapter directory before checking
the statements. A skipped file otherwise leaves no declarations to check. -/
def chapterFiles (src : String) (available : Array String) : Except String (Array String) := do
  let mut files := #[]
  let mut seen : Std.HashSet String := {}
  for row in src.splitOn "\n" do
    let l := trim row
    if !l.startsWith "\\input{" then continue
    let file := inside l ++ ".tex"
    if seen.contains file then throw s!"Repeated blueprint input {file}"
    seen := seen.insert file
    files := files.push file
  for name in available do
    if name.endsWith ".tex" && !seen.contains ("chapters/" ++ name) then
      throw s!"Missing blueprint input for chapters/{name} in content.tex"
  return files

def readItems : IO (Array Item) := do
  let mut all := #[]
  let src ← IO.FS.readFile "blueprint/src/content.tex"
  let dir : System.FilePath := "blueprint/src/chapters"
  let names := (← dir.readDir).map (·.fileName)
  for input in ← IO.ofExcept (chapterFiles src names) do
    let file := "blueprint/src/" ++ input
    all := all ++ parseChapter file (← IO.FS.readFile file)
  return all.mapIdx fun j i => withProof i all[j+1]?

def html (s : String) :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

def repo := "https://github.com/jiajunma/unipotentrepn/blob/main/lean/"

def mathlibRevision : IO String := do
  let manifest ← IO.ofExcept <| Json.parse (← IO.FS.readFile "lake-manifest.json")
  let packages ← IO.ofExcept <| manifest.getObjValAs? (Array Json) "packages"
  for pkg in packages do
    if (pkg.getObjValAs? String "name").toOption == some "mathlib" then
      return ← IO.ofExcept <| pkg.getObjValAs? String "rev"
  throw <| IO.userError "Missing mathlib in lake-manifest.json"

private def sourceWithAxioms (rev s : String) (axs : Array Name) : CommandElabM (String × Json) := do
  let env ← getEnv
  let n := s.toName
  let some idx := env.getModuleIdxFor? n | throwError "Unknown Lean declaration {s}"
  let some range ← findDeclarationRanges? n | throwError "Missing source for {s}"
  let path := env.header.moduleNames[idx.toNat]!.toString.replace "." "/"
  let base := if path.startsWith "Mathlib/" then
    s!"https://github.com/leanprover-community/mathlib4/blob/{rev}/" else repo
  for ax in axs do
    unless ["propext", "Quot.sound", "Classical.choice"].contains ax.toString do
      throwError "{s} depends on {ax}"
  let line := range.selectionRange.pos.line
  let url := s!"{base}{path}.lean#L{line}"
  let file := if path.startsWith "Mathlib/" then
    s!"lean/.lake/packages/mathlib/{path}.lean" else s!"lean/{path}.lean"
  let row := Json.mkObj [("name", toJson s), ("file", toJson file), ("line", toJson line)]
  let row := if base == repo then row else row.setObjVal! "url" (toJson url)
  return (s!"<a href=\"{url}\">{html s}</a>", row)

def checkedSource (rev s : String) : CommandElabM (String × Json) := do
  sourceWithAxioms rev s (← collectAxioms s.toName)

def checkedLink (rev s : String) : CommandElabM String := do
  return (← checkedSource rev s).1

def link (tag : String) := s!"<a class=\"tag\" href=\"#{tag}\">{tag}</a>"

def substArg (s cmd : String) (f : String → String) : String := Id.run do
  let xs := s.splitOn ("\\" ++ cmd ++ "{")
  let mut res := xs.headD ""
  for x in xs.tail do
    let a := (x.takeWhile (· != '}')).toString
    res := res ++ f a ++ (x.drop (a.length + 1)).toString
  return res

def refs (s : String) := ((s.splitOn "\\ref{").tail.map fun x => (x.takeWhile (· != '}')).toString)

def formatProse (s : String) := Id.run do
  let mut t := html (trim s)
  t := substArg t "ref" link
  for (cmd, tag) in [("emph","em"), ("textbf","strong"), ("texttt","code")] do
    t := substArg t cmd fun x => s!"<{tag}>{x.replace "\\_" "_"}</{tag}>"
  for (k,v) in [("\\begin{itemize}","<ul>"), ("\\end{itemize}","</ul>"),
    ("\\begin{enumerate}","<ol>"), ("\\end{enumerate}","</ol>"),
    ("\\item","<li>"), ("~"," "), ("\n\n","<br><br>"),
    ("\\PBP","\\mathrm{PBP}"), ("\\MYD","\\mathbf{MYD}"), ("\\SYD","\\mathbf{SYD}"),
    ("\\Sign","\\mathrm{Sign}"), ("\\Ltau","\\mathcal{L}_\\tau"),
    ("\\epsilon","\\varepsilon"), ("\\eps","\\varepsilon")] do
    t := t.replace k v
  let mut res := ""
  for (x,j) in (t.splitOn "$").zipIdx do
    let sep := if j == 0 then "" else if j % 2 == 1 then "\\(" else "\\)"
    res := res ++ sep ++ x
  return res

/-- Validate the stated proof dependencies, allowing references to later chapters. -/
def checkDependencies (all : Array Item) : CommandElabM Unit := do
  let mut waiting := all.filter (·.tag != "")
  let mut done : Std.HashSet String := {}
  let mut previous := ""
  for i in all do
    if previous != "" && i.kind != "proof" then
      throwError "Missing proof for {previous}"
    if i.kind == "proof" && previous == "" then
      throwError "{i.file}:{i.line} proof without a statement"
    if kinds.contains i.kind && i.kind != "remark" && !i.leanok then
      throwError "{i.file}:{i.line} missing Lean completion marker"
    previous := if ["theorem", "lemma", "proposition", "corollary"].contains i.kind
      then i.tag else ""
  unless previous == "" do throwError "Missing proof for {previous}"
  for _ in [:waiting.size] do
    if waiting.isEmpty then break
    let ready := waiting.filter fun i => i.uses.all done.contains
    if ready.isEmpty then
      let unresolved := waiting.toList.take 8 |>.map fun i =>
        i.tag ++ " depends on " ++ String.intercalate ", " (i.uses.filter (!done.contains ·))
      throwError "Cyclic or unresolved dependencies\n{String.intercalate "\n" unresolved}"
    for i in ready do done := done.insert i.tag
    waiting := waiting.filter (!done.contains ·.tag)

def reader (all : Array Item) : CommandElabM Unit := do
  let rev ← mathlibRevision
  let tags := all.toList.map (·.tag) |>.filter (· != "")
  unless tags.eraseDups.length == tags.length do throwError "Duplicate tag"
  checkDependencies all
  -- Share Lean's axiom traversal while retaining private proofs and checking every link.
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for i in all do
    for s in i.decls do
      let n := s.toName
      unless (env.getModuleIdxFor? n).isSome do throwError "Unknown Lean declaration {s}"
      names := names.insert n
  let consts := names.toArray
  let results ← CollectAxioms.handleRequest
    { imports := env.header.imports, searchPath := (← searchPathRef.get).toArray, consts } {}
  unless consts.size == results.size do throwError "Incomplete axiom report"
  let mut entries : Std.HashMap Name (Array Name) := {}
  for n in consts, axs in results do
    entries := entries.insert n axs
  let mut links : Std.HashMap String String := {}
  let mut sources : List (String × Json) := []
  let mut toc := ""
  let mut body := ""
  let mut ch : Nat := 0
  let mut no : Nat := 0
  for i in all do
    let check := fun (msg : String) => s!"{i.file}:{i.line} {msg}"
    for dep in i.uses ++ refs i.body ++ refs i.title do
      unless tags.contains dep do logError (check s!"unresolved tag {dep}")
    let mut source := ""
    for s in i.decls do
      if !links.contains s then
        try
          let some axs := entries[s.toName]? | throwError "Missing axiom report for {s}"
          let (anchor, row) ← sourceWithAxioms rev s axs
          links := links.insert s anchor
          sources := (s, row) :: sources
        catch e => logError (check (← e.toMessageData.toString))
      source := source ++ links.getD s ""
    let title := formatProse i.title
    let prose := formatProse i.body
    let loc := s!"{repo}{i.file}#L{i.line}"
    let anc := if i.tag.isEmpty then "" else s!" id=\"{i.tag}\""
    match i.kind with
    | "chapter" =>
      ch := ch + 1
      toc := toc ++ s!"<a href=\"#{i.tag}\"><b>{ch}</b>{title}</a>\n"
      body := body ++ s!"<h2{anc}><small>Chapter {ch}</small>{title}</h2>\n"
    | "section" => body := body ++ s!"<h3{anc}>{title}</h3>\n"
    | "text" => pure ()
    | "proof" =>
      body := body ++ s!"<details class=\"proof\"><summary>Proof</summary>{prose} &#x25A1;</details>\n"
      continue
    | "remark" =>
      body := body ++ s!"<aside{anc}><strong>Remark.</strong> {prose}</aside>\n"
      continue
    | k =>
      if i.tag.isEmpty || i.decls.isEmpty then logError (check "missing tag or Lean reference")
      no := no + 1
      let mut metadata := s!"<div class=\"metadata\"><a href=\"{loc}\">TeX</a>"
      if !i.uses.isEmpty then metadata := metadata ++ " · Uses " ++ String.intercalate " " (i.uses.map link)
      let back := all.toList.filter fun x => x.tag != "" && x.uses.contains i.tag
      if !back.isEmpty then
        metadata := metadata ++ " · Used in " ++ String.intercalate " " (back.map fun x => link x.tag)
      let proofLinks := s!"<details><summary>Lean · {i.decls.length}</summary><div class=\"links\">{source}</div></details>"
      body := body ++ s!"<article{anc}><header>{link i.tag}<strong>{k.capitalize} {no}</strong> {title}</header><div>{prose}</div>{metadata}</div>{proofLinks}</article>\n"
      continue
    if !prose.isEmpty then body := body ++ s!"<div class=\"text\">{prose}</div>\n"
  if (← get).messages.hasErrors then return
  let template ← IO.FS.readFile "blueprint/reader.html"
  let page := ((template.replace "@TOC@" toc).replace "@COUNT@" (toString no)).replace "@BODY@" body
  IO.FS.writeFile "../docs/reader.html" page
  IO.FS.writeFile "blueprint/lean_decls" (String.intercalate "\n" links.keys.mergeSort ++ "\n")
  let index := Json.mkObj [("generated_by", toJson "lean/blueprint/Reader.lean"),
    ("count", toJson links.size), ("decls", Json.mkObj sources)]
  IO.FS.createDirAll "../docs/blueprint/find"
  IO.FS.writeFile "../docs/blueprint/find/lean_decls.json" (index.compress ++ "\n")
  logInfo m!"Checked {links.size} distinct Lean declarations and {tags.length} tags in {ch} chapters ({no} statements)."

set_option maxHeartbeats 0 in
run_cmd reader (← readItems)

end Blueprint
