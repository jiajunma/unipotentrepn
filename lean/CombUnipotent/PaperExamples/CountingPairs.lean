import CombUnipotent.PaperExamples.Rows
import CombUnipotent.CountingProof.FixedCount

/-! # Primitive pairs and their paintings in Counting 2.23, 2.26 and 2.28 -/

namespace BMSZ.PaperExamples
open DualPart BMSZ.Counting BMSZ.Orbit DRCSymbol

/-- The paper numbers the two rows of a primitive pair from one. -/
def numbered (xs : DualPart) (γ : RootType) : Finset (ℕ × ℕ) :=
  (primitivePairs xs γ).image fun k ↦ (γ.pairStart k,γ.pairStart k + 1)

theorem mem_numbered {xs : DualPart} {γ : RootType} {a : ℕ × ℕ} :
    a ∈ numbered xs γ ↔ ∃ k, (γ.pairStart k,γ.pairStart k + 1) = a ∧
      row xs (γ.pairStart k + 1) < row xs (γ.pairStart k) ∧
      (row xs (γ.pairStart k) - row xs (γ.pairStart k + 1)) % 2 = 0 := by
  simp only [numbered,Finset.mem_image,mem_primitivePairs]
  exact exists_congr fun _ ↦ and_comm

abbrev C9 : DualPart := [5,3,3,3,3,1,1]
abbrev B9 : DualPart := [6,6,2,2,2]
abbrev C2 : DualPart := [3,1,1]

theorem inputs : OrbitInput C9 .C ∧ OrbitInput B9 .Bplus ∧ OrbitInput C2 .C := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;>
    first | decide | simp [GoodParity,C9,B9,C2,oddRows]

theorem counting_2_23 :
    numbered C9 .C = {(1,2),(5,6)} ∧
      shapes C9 .C ∅ =
        (YoungDiagram.ofRowLens [3,2] (by decide),YoungDiagram.ofRowLens [3,1] (by decide)) := by
  refine ⟨?_,Prod.ext (YoungDiagram.ext ?_) (YoungDiagram.ext ?_)⟩
  · simp only [numbered,primitivePairs,row,regular,List.mergeSort_eq_insertionSort]
    decide +kernel
  all_goals
    simp only [shapes,regular,List.mergeSort_eq_insertionSort]
    decide +kernel

def bNine : PBP :=
  PBP.ofLegal .Bplus (draw [[dot,dot],[dot],[c]]) (draw [[dot,dot,d],[dot],[d]])
    (by decide +kernel)

theorem counting_2_26 :
    bNine ∈ atSelection B9 .Bplus ∅ ∧ bNine.signature = (10,9) := by
  rw [mem_atSelection]
  refine ⟨⟨rfl,YoungDiagram.ext ?_,YoungDiagram.ext ?_⟩,by decide +kernel⟩
  all_goals
    simp only [shapes,regular,List.mergeSort_eq_insertionSort]
    decide +kernel

theorem sp4_shapes :
    numbered C2 .C = {(1,2)} ∧ selections C2 .C = {∅,{0}} ∧
    columnLists C2 .C ∅ = ([1],[1]) ∧ columnLists C2 .C {0} = ([2],[]) := by
  simp only [numbered,selections,primitivePairs,row,columnLists,regular,List.mergeSort_eq_insertionSort]
  decide +kernel

/-- The four paintings drawn on page 15, ordered by the left entry. -/
def sp4Base : List PBP :=
  [PBP.ofLegal .C (draw [[dot]]) (draw [[dot]]) (by decide +kernel),
   PBP.ofLegal .C (draw [[r]]) (draw [[s]]) (by decide +kernel),
   PBP.ofLegal .C (draw [[c]]) (draw [[s]]) (by decide +kernel),
   PBP.ofLegal .C (draw [[d]]) (draw [[s]]) (by decide +kernel)]

/-- Selecting (1,2) moves both cells to the first column on the left. -/
def sp4Other : List PBP :=
  [PBP.ofLegal .C (draw [[r],[r]]) (draw []) (by decide +kernel),
   PBP.ofLegal .C (draw [[r],[c]]) (draw []) (by decide +kernel),
   PBP.ofLegal .C (draw [[r],[d]]) (draw []) (by decide +kernel),
   PBP.ofLegal .C (draw [[c],[d]]) (draw []) (by decide +kernel)]

abbrev Same (P Q : PaintedYoungDiagram) :=
  P.shape.cells = Q.shape.cells ∧ ∀ a ∈ P.shape.cells, P.paint a.1 a.2 = Q.paint a.1 a.2

theorem same_iff (P Q : PaintedYoungDiagram) : Same P Q ↔ P = Q := by
  constructor
  · rintro ⟨he,hp⟩
    have h := YoungDiagram.ext he
    apply PaintedYoungDiagram.ext' h
    funext i j
    by_cases hm : (i,j) ∈ P.shape
    · exact hp _ hm
    · rw [P.paint_outside _ _ hm,Q.paint_outside _ _ (h ▸ hm)]
  · rintro rfl
    exact ⟨rfl,fun _ _ ↦ rfl⟩

theorem equal_iff (t u : PBP) :
    t.γ = u.γ ∧ Same t.P u.P ∧ Same t.Q u.Q ↔ t = u := by
  rw [same_iff,same_iff]
  exact ⟨fun ⟨a,b,e⟩ ↦ PBP.ext'' a b e,fun e ↦ by rw [e]; simp⟩

abbrev comparePaintings : DecidableEq PBP := fun t u ↦ by
  refine decidable_of_iff _ (equal_iff t u)

attribute [local instance] comparePaintings

theorem sp4Base_eq : atSelection C2 .C ∅ = sp4Base := by
  simp only [atSelection,shapes,regular,List.mergeSort_eq_insertionSort]
  decide +kernel

theorem sp4Other_eq : atSelection C2 .C {0} = sp4Other := by
  simp only [atSelection,shapes,regular,List.mergeSort_eq_insertionSort]
  decide +kernel

theorem sp4Count :
    Nat.card (SpecialAt C2 .C (2,2)) = 4 ∧ decorations C2 .C = 2 ∧
      Nat.card (FamilyAt C2 .C (2,2)) = 8 := by
  rw [card_special (s := .C) inputs.2.2,card_family (s := .C) inputs.2.2,goodCount]
  simp only [specialCount,decorations,primitivePairs,signatureTerms,root,sp4Base_eq,row,regular,
    List.mergeSort_eq_insertionSort]
  decide +kernel

theorem counting_2_28 :
    (atSelection C2 .C ∅ ++ atSelection C2 .C {0}).map PBP.signature =
      List.replicate 8 (2,2) ∧ Nat.card (FamilyAt C2 .C (2,2)) = 8 := by
  rw [sp4Base_eq,sp4Other_eq]
  exact ⟨by decide +kernel,sp4Count.2.2⟩

end BMSZ.PaperExamples
