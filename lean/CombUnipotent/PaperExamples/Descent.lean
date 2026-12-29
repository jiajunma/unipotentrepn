import CombUnipotent.PaperExamples.CountingPairs
import CombUnipotent.MYD.DescentTotal

/-! # The three descent calculations in JAMS §3 and Counting §10 -/

namespace BMSZ.PaperExamples
open DRCSymbol DualPart

abbrev M18 : DualPart := [8,6,6,6,4,4,2]
abbrev B7 : DualPart := [4,4,4,2]
abbrev D12 : DualPart := [7,7,7,3]

def mSource : PBP :=
  PBP.ofLegal .M (draw [[dot,dot,dot,c],[dot,s,c],[s,c],[c]])
    (draw [[dot,dot,dot],[dot,r,d],[d,d]]) (by decide +kernel)

def mTarget : PBP :=
  PBP.ofLegal .Bminus (draw [[dot,dot,c],[dot,c],[c]])
    (draw [[dot,dot,s],[dot,r,d],[d,d]]) (by decide +kernel)

def bSource : PBP :=
  PBP.ofLegal .Bplus (draw [[dot,c],[c]]) (draw [[dot,r],[r,d]]) (by decide +kernel)

def bNaive : PBP :=
  PBP.ofLegal .M (draw [[s,c],[c]]) (draw [[r],[d]]) (by decide +kernel)

def bTarget : PBP :=
  PBP.ofLegal .M (draw [[s,c],[s]]) (draw [[r],[d]]) (by decide +kernel)

def dSource : PBP :=
  PBP.ofLegal .D (draw [[dot,dot],[dot,s],[dot,s],[r,c]])
    (draw [[dot,dot],[dot],[dot]]) (by decide +kernel)

def dNaive : PBP :=
  PBP.ofLegal .C (draw [[dot],[dot],[dot],[c]]) (draw [[dot,s],[dot],[dot]]) (by decide +kernel)

def dTarget : PBP :=
  PBP.ofLegal .C (draw [[dot],[dot],[dot],[r]]) (draw [[dot,s],[dot],[dot]]) (by decide +kernel)

theorem descent_inputs :
    OrbitInput M18 .M ∧ OrbitInput B7 .Bplus ∧ OrbitInput D12 .D := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;>
    first | decide | simp [GoodParity,M18,B7,D12,oddRows]

theorem descent_special :
    mSource ∈ atSelection M18 .M ∅ ∧ mTarget ∈ atSelection (orbitDescent M18 .M) .Bminus ∅ ∧
    bSource ∈ atSelection B7 .Bplus ∅ ∧
    bNaive ∈ atSelection (orbitDescent B7 .Bplus) .M ∅ ∧
    bTarget ∈ atSelection (orbitDescent B7 .Bplus) .M ∅ ∧
    dSource ∈ atSelection D12 .D ∅ ∧
    dNaive ∈ atSelection (orbitDescent D12 .D) .C ∅ ∧
    dTarget ∈ atSelection (orbitDescent D12 .D) .C ∅ := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [mem_atSelection]
    refine ⟨rfl,YoungDiagram.ext ?_,YoungDiagram.ext ?_⟩
    all_goals
      simp only [shapes,regular,List.mergeSort_eq_insertionSort]
      decide +kernel

theorem descent_signatures :
    mSource.signature = (18,18) ∧ mTarget.signature = (14,15) ∧
    bSource.signature = (10,5) ∧ bNaive.signature = (5,5) ∧ bTarget.signature = (5,5) ∧
    dSource.signature = (11,13) ∧ dNaive.signature = (8,8) ∧ dTarget.signature = (8,8) := by
  decide +kernel

theorem naive_examples :
    mSource.naive = mTarget ∧ bSource.naive = bNaive ∧ dSource.naive = dNaive := by
  simp only [← equal_iff]
  decide +kernel

theorem b_corner : bSource.correctB ∧ bSource.P.shape.colLen 0 = 2 := by
  simp only [PBP.correctB,YoungDiagram.colLen_eq_card,YoungDiagram.col]
  decide +kernel

theorem d_corner : dSource.correctD ∧ dSource.P.shape.colLen 1 = 4 ∧
    dSource.P.shape.colLen 0 = 4 ∧ dSource.Q.shape.colLen 0 = 3 := by
  simp only [PBP.correctD,YoungDiagram.colLen_eq_card,YoungDiagram.col]
  decide +kernel

/-- Both papers give the same two drawings. The negative extension fixes
the order of the two integers in the orthogonal signature. -/
theorem jams_3_9_counting_10_6 :
    mSource.naive = mTarget ∧ mSource.descend? = some mTarget ∧
    mSource.descended = mTarget ∧ mTarget.γ = .Bminus := by
  have h : mSource.IsDescent mTarget := naive_examples.1 ▸
    PBP.naive_descent (τ := mSource) (by decide) (by decide)
  exact ⟨naive_examples.1,(PBP.descend?_eq_some _ _).mpr h,
    mSource.isDescent_descended.unique h,rfl⟩

theorem jams_3_11 :
    bSource.naive = bNaive ∧ bSource.descend? = some bTarget ∧
    bSource.descended = bTarget ∧ bNaive.P.paint 1 0 = .c ∧ bTarget.P.paint 1 0 = .s ∧
    bNaive.Q = bTarget.Q := by
  have h : bSource.IsDescent bTarget := by
    have hu := PBP.lemma_3_10 (τ := bSource) rfl b_corner.1
    have he : (PBP.correctB_recolor (τ := bSource) rfl b_corner.1).result = bTarget := by
      simp only [← equal_iff,Same,PBP.Recolor.result,PBP.Recolor.left,
        b_corner.2,naive_examples.2.1]
      decide +kernel
    exact he ▸ hu
  exact ⟨naive_examples.2.1,(PBP.descend?_eq_some _ _).mpr h,
    bSource.isDescent_descended.unique h,rfl,rfl,rfl⟩

theorem jams_3_13_counting_10_7 :
    dSource.naive = dNaive ∧ dSource.descend? = some dTarget ∧
    dSource.descended = dTarget ∧ dNaive.P.paint 3 0 = .c ∧ dTarget.P.paint 3 0 = .r ∧
    dNaive.Q = dTarget.Q := by
  have h : dSource.IsDescent dTarget := by
    have hu := PBP.lemma_3_12 (τ := dSource) rfl d_corner.1
    have he : (PBP.correctD_recolor (τ := dSource) rfl d_corner.1).result = dTarget := by
      simp only [← equal_iff,Same,PBP.Recolor.result,PBP.Recolor.left,
        d_corner.2.1,naive_examples.2.2]
      decide +kernel
    exact he ▸ hu
  exact ⟨naive_examples.2.2,(PBP.descend?_eq_some _ _).mpr h,
    dSource.isDescent_descended.unique h,rfl,rfl,rfl⟩

/-- Positions where the letters differ, including cells on only one side. -/
def changes (P Q : PaintedYoungDiagram) : Finset (ℕ × ℕ) :=
  (P.shape.cells ∪ Q.shape.cells).filter fun a ↦ P.paint a.1 a.2 ≠ Q.paint a.1 a.2

theorem mem_changes {P Q : PaintedYoungDiagram} {i j : ℕ} :
    (i,j) ∈ changes P Q ↔ P.paint i j ≠ Q.paint i j := by
  rw [changes,Finset.mem_filter,Finset.mem_union]
  refine ⟨And.right,fun h ↦ ⟨?_,h⟩⟩
  by_contra! he
  exact h ((P.paint_outside _ _ he.1).trans (Q.paint_outside _ _ he.2).symm)

theorem single_changes (i j : ℕ) :
    (bSource.naive.P.paint i j ≠ bSource.descended.P.paint i j ↔ i = 1 ∧ j = 0) ∧
    (dSource.naive.P.paint i j ≠ dSource.descended.P.paint i j ↔ i = 3 ∧ j = 0) := by
  have hb : changes bNaive.P bTarget.P = {(1,0)} := by decide +kernel
  have hd : changes dNaive.P dTarget.P = {(3,0)} := by decide +kernel
  rw [jams_3_11.1,jams_3_11.2.2.1,jams_3_13_counting_10_7.1,jams_3_13_counting_10_7.2.2.1]
  simp only [← mem_changes,hb,hd,Finset.mem_singleton,Prod.mk.injEq,and_self]

end BMSZ.PaperExamples
