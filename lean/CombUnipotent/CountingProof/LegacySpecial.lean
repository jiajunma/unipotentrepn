import CombUnipotent.CountingProof.LegacyShapesEnumeration
import CombUnipotent.CountingProof.LegacyEnumeration

/-!
# The direct special shape in standalone.py

The four branches of `dpart_to_bipartition` use a different loop and
different padding from the selection dictionary. We compare the actual
positive column lists after sorting. The only partial read is the first
entry of the even-length list in type D.
-/

namespace BMSZ.Counting.LegacySpecial
open DualPart LegacyShapes

abbrev Columns := DualPart × DualPart

/-- Append one zero unless the length already has the required parity. -/
def pad (r : ℕ) (xs : DualPart) : DualPart :=
  if xs.length % 2 = r then xs else xs ++ [0]

theorem pad_two (r x y : ℕ) (xs : DualPart) :
    pad r (x :: y :: xs) = x :: y :: pad r xs := by
  have he : (xs.length + 1 + 1) % 2 = xs.length % 2 := by omega
  simp only [pad,List.length_cons,he]
  split <;> rfl

theorem pad_head (x : ℕ) (xs : DualPart) : pad 0 (x :: xs) = x :: pad 1 xs := by
  have he : (xs.length + 1) % 2 = 0 ↔ xs.length % 2 = 1 := by omega
  simp only [pad,List.length_cons,he]
  split <;> rfl

/-- After reserving the B head, stop at the first vacant pair. -/
def scanB : DualPart → List (ℕ × ℕ)
  | [] => []
  | [x] => if x = 0 then [] else [(x / 2, 0)]
  | x :: y :: xs =>
    if x = 0 ∧ y = 0 then [] else (x / 2, y / 2) :: scanB xs

/-- In M the loop runs over the complete pairs after padding. -/
def scanM : DualPart → List (ℕ × ℕ)
  | x :: y :: xs => (x / 2, y / 2) :: scanM xs
  | _ => []

/-- C writes a left zero for a lone row. D omits that write.
In both cases the final read past the input uses zero. -/
def scanOdd (keep : Bool) : DualPart → Columns
  | [] => ([], [])
  | [x] =>
    if x = 0 then ([], []) else (if keep then [0] else [], [(x - 1) / 2])
  | x :: y :: xs =>
    let t := scanOdd keep xs
    if x = 0 ∧ y = 0 then t
    else if y = 0 then (if keep then 0 :: t.1 else t.1, (x - 1) / 2 :: t.2)
    else ((y + 1) / 2 :: t.1, (x - 1) / 2 :: t.2)

private theorem shift : PPSet.descendCM ∅ = ∅ := by
  ext
  simp [PPSet.mem_descendCM]

theorem scanB_eq (xs : DualPart) (hp : ∀ x ∈ xs, 0 < x) :
    scanB xs = paired false xs ∅ := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x =>
    have hx := (hp x (by simp)).ne'
    simp [scanB,hx,paired,pairHeights]
  | cons_cons x y xs ih =>
    have hx := (hp x (by simp)).ne'
    have ht := ih fun a ha ↦ hp a (by simp [ha])
    simp [scanB,hx,ht,paired,pairHeights,shift]

theorem scanM_eq (xs : DualPart) : scanM (pad 0 xs) = paired false xs ∅ := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp [scanM,pad,paired,pairHeights]
  | cons_cons x y xs ih => simp [pad_two,scanM,ih,paired,pairHeights,shift]

/-- Only filtering, without sorting, is needed to compare the left sequences. -/
theorem scanOdd_eq (keep : Bool) (xs : DualPart) (hp : ∀ x ∈ xs, 0 < x) :
    (scanOdd keep (pad 1 xs)).1.filter (0 < ·) =
        ((paired true xs ∅).map Prod.fst).filter (0 < ·) ∧
    (scanOdd keep (pad 1 xs)).2 = (paired true xs ∅).map Prod.snd := by
  induction xs using List.twoStepInduction with
  | nil => simp [scanOdd,pad,paired]
  | singleton x =>
    have hx := (hp x (by simp)).ne'
    cases keep <;> simp [pad,scanOdd,hx,paired,pairHeights]
  | cons_cons x y xs ih =>
    have hy := (hp y (by simp)).ne'
    obtain ⟨hl,hr⟩ := ih fun a ha ↦ hp a (by simp [ha])
    simp [pad_two,scanOdd,hy,paired,pairHeights,shift,hl,hr,List.filter_cons]

def clean (t : Columns) : Columns := (regular t.1, regular t.2)

/-- The return before filtering and sorting, with `none` for an invalid subscript. -/
def specialRaw (xs : DualPart) : RootType → Option Columns
  | .Bplus | .Bminus =>
    let t := scanB xs.tail
    some (t.map Prod.fst, xs.headD 0 / 2 :: t.map Prod.snd)
  | .M =>
    let t := scanM (pad 0 xs)
    some (t.map Prod.fst, t.map Prod.snd)
  | .C => some (scanOdd true (pad 1 xs))
  | .D =>
    match pad 0 xs with
    | [] => none
    | x :: ys =>
      let t := scanOdd false ys
      some (if 0 < x then (x + 1) / 2 :: t.1 else t.1, t.2)

/-- The direct entry point, distinguishing a failed read from an empty answer. -/
def direct (dp : DualPart) (γ : RootType) : Option Columns :=
  (specialRaw (regular dp) γ).map clean

theorem compare_raw (xs : DualPart) (hp : ∀ x ∈ xs, 0 < x) (γ : RootType) :
    (specialRaw xs γ).map clean =
      if γ = .D ∧ xs = [] then none else some (clean (rawColumns xs γ ∅)) := by
  have ht : ∀ x ∈ xs.tail, 0 < x := fun x hx ↦ hp x (List.mem_of_mem_tail hx)
  cases γ with
  | Bplus | Bminus =>
    simp [specialRaw,scanB_eq xs.tail ht,rawColumns,oddRows,RootType.pairStart]
  | M => simp [specialRaw,scanM_eq,rawColumns,oddRows,RootType.pairStart]
  | C =>
    obtain ⟨hl,hr⟩ := scanOdd_eq true xs hp
    simp [specialRaw,rawColumns,oddRows,RootType.pairStart,clean,regular,hl,hr]
  | D =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hx := hp x (by simp)
      obtain ⟨hl,hr⟩ := scanOdd_eq false xs ht
      simp [specialRaw,pad_head,hx,rawColumns,oddRows,RootType.pairStart,clean,regular,
        List.filter_cons,hl,hr]

theorem direct_eq (dp : DualPart) (γ : RootType) :
    direct dp γ = if γ = .D ∧ regular dp = [] then none else some (key dp γ ∅) := by
  rw [direct,compare_raw _ (regular_pos dp),key_eq]
  rfl

theorem failure (dp : DualPart) (γ : RootType) :
    direct dp γ = none ↔ γ = .D ∧ regular dp = [] := by
  rw [direct_eq]
  split <;> simp_all

theorem canonical {dp : DualPart} {γ : RootType} (h : OrbitInput dp γ) :
    direct dp γ = none ↔ γ = .D ∧ dp = [] := by
  rw [failure,h.regular]

end BMSZ.Counting.LegacySpecial
