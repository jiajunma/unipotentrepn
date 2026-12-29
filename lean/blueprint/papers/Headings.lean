import Lean

/-!
Rebuild the list of printed headings from independent layout and reading-order text.
See README.md in this directory. The output records the first page of the statement.
-/

namespace Papers

structure Heading where
  paper : String
  number : String
  kind : String
  page : Nat
  deriving Repr, BEq, DecidableEq

def Heading.key (h : Heading) := h.paper ++ "-" ++ h.number

def Heading.isResult (h : Heading) : Bool :=
  ["Theorem", "Proposition", "Lemma", "Corollary"].contains h.kind

def Heading.tsv (h : Heading) :=
  String.intercalate "\t" [h.key, h.kind, toString h.page]

def construction : List (String × Nat) :=
  [("2", 6), ("3", 16), ("4", 13), ("5", 3), ("6", 16), ("7", 12), ("8", 24),
   ("9", 5), ("10", 10), ("11", 22), ("12", 5), ("A", 7)]

def counting : List (String × Nat) :=
  [("2", 28), ("3", 38), ("4", 24), ("5", 5), ("6", 16), ("7", 8), ("8", 7),
   ("9", 5), ("10", 15)]

def sequence (chapters : List (String × Nat)) : List String :=
  chapters.flatMap fun (s, n) ↦ (List.range n).map fun i ↦ s ++ "." ++ toString (i+1)

theorem sequence_length (c : List (String × Nat)) :
    (sequence c).length = (c.map Prod.snd).sum := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rcases a with ⟨s, n⟩
    unfold sequence at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.map_cons, List.sum_cons, ih]

theorem sizes : (sequence construction).length = 139 ∧ (sequence counting).length = 146 := by
  rw [sequence_length, sequence_length]
  decide

def parse? (paper : String) (page : Nat) (line : String) : Option Heading := do
  let tokens := ((line.replace "ﬁ" "fi").splitOn " ").filter (· != "")
  let k :: n :: rest := tokens | none
  guard <| ["Lemma", "Theorem", "Proposition", "Corollary", "Definition", "Example",
    "Conjecture", "Hypothesis", "Remark", "Remarks"].contains k
  let number ← if n.endsWith "." then some (n.dropEnd 1).toString
    else if (rest.headD "").startsWith "(" then some n else none
  let [s, i] := number.splitOn "." | none
  guard <| (s == "A" || s.toNat?.isSome) && i.toNat?.isSome
  return ⟨paper, number, k, page⟩

#guard parse? "A" 19 "Deﬁnition 3.14. The descent" ==
  some ⟨"A", "3.14", "Definition", 19⟩
#guard (parse? "C" 5 "Theorem 2.1 has the following consequence.").isNone

/-- Cross references at a line break and the last words of a proof can resemble headings.
Check every distinct candidate against the reviewed sequence, with the two cross-page
proof endings in A and the references in C recorded explicitly. -/
def scan (paper src : String) : List Heading := Id.run do
  let mut found : Array Heading := #[]
  for (page, j) in (src.splitOn "\x0c").zipIdx do
    for line in page.splitOn "\n" do
      let some h := parse? paper (j + 1) line.trimAscii.toString | continue
      if found.contains h then continue
      if [("A-6.16", 38), ("A-7.10", 46), ("C-3.26", 26), ("C-10.9", 72)].contains
          (h.key, h.page) then continue
      found := found.push h
  return found.toList

def extract (p : String) (chapters : List (String × Nat)) (src : String) :
    Except String (List Heading) :=
  let actual := (scan p src).map Heading.number
  let expected := sequence chapters
  if actual = expected then .ok (scan p src)
  else
    let missing := expected.filter (!actual.contains ·)
    let extra := actual.filter (!expected.contains ·)
    .error s!"{p} has {actual.length} headings, missing {missing}, unexpected {extra}"

theorem extract_order {p src : String} {c : List (String × Nat)} {hs : List Heading}
    (h : extract p c src = .ok hs) : hs.map Heading.number = sequence c := by
  unfold extract at h
  dsimp only at h
  split at h
  · cases h
    assumption
  · contradiction

def compareFiles (paper : String) (chapters : List (String × Nat)) (layout raw : String) :
    IO (List Heading) := do
  let lhs ← IO.ofExcept (extract paper chapters (← IO.FS.readFile layout))
  let rhs ← IO.ofExcept (extract paper chapters (← IO.FS.readFile raw))
  unless lhs == rhs do
    let diff := (lhs.zip rhs).find? fun (x, y) ↦ x != y
    throw <| IO.userError s!"Disagreement in {paper} at {reprStr diff}"
  IO.println s!"{paper} · {lhs.length} headings · {(lhs.filter Heading.isResult).length} results"
  return lhs

end Papers

open Papers in
def main (args : List String) : IO Unit := do
  let [a, a', c, c', output] := args |
    throw <| IO.userError "Expected A.txt A.raw C.txt C.raw output.tsv"
  let rows := (← compareFiles "A" construction a a') ++ (← compareFiles "C" counting c c')
  unless (rows.filter Heading.isResult).length == 203 do
    throw <| IO.userError "Check the classification of the numbered headings"
  IO.FS.writeFile output (String.intercalate "\n" ("id\tkind\tpage" :: rows.map Heading.tsv) ++ "\n")
