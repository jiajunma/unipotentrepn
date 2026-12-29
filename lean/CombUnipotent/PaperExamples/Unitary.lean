import CombUnipotent.PaperExamples.Rows
import CombUnipotent.CountingProof.ATower

/-! # Unitary paintings and their signed diagrams in JAMS 12.4 and Counting 2.14 -/

namespace BMSZ.PaperExamples
open TypeA Orbit PaintedYoungDiagram DRCSymbol

/-- Tests of the unitary conditions on the cells of the diagram. -/
abbrev AChecks (D : PaintedYoungDiagram) : Prop :=
  D.Layers ∧ Row D .s ∧ Row D .r ∧
  (∀ a ∈ D.shape.cells, D.paint a.1 a.2 = .dot ∨ D.paint a.1 a.2 = .s ∨ D.paint a.1 a.2 = .r) ∧
  ∀ i ∈ D.shape.cells.image Prod.fst, rowCount D .dot i % 2 = 0

set_option synthInstance.maxSize 1024 in
instance decidableAChecks (D : PaintedYoungDiagram) : Decidable (AChecks D) := by
  unfold AChecks Layers Row
  infer_instance

theorem unitary_iff (D : PaintedYoungDiagram) : AChecks D ↔ UnitaryOK D := by
  rw [AChecks,layers_iff,row_iff _ .s (by decide),row_iff _ .r (by decide)]
  constructor
  · rintro ⟨hm,hs,hr,hc,he⟩
    refine ⟨hm,fun i j ↦ ?_,hs,hr,fun i ↦ ?_⟩
    · by_cases h : (i,j) ∈ D.shape
      · exact hc (i,j) h
      · exact Or.inl (D.paint_outside _ _ h)
    · by_cases h : i ∈ D.shape.cells.image Prod.fst
      · exact he i h
      · have hz : rowCount D .dot i = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨ha,hj,_⟩ := Finset.mem_filter.mp ha
          exact h (Finset.mem_image.mpr ⟨a,ha,hj⟩)
        rw [hz]
  · intro h
    exact ⟨h.mono,h.s,h.r,fun _ _ ↦ h.colors _ _,fun _ _ ↦ h.even _⟩

abbrev U9 : DualPart := [5,3,1]
abbrev U11 : DualPart := [5,3,1,1,1]

def aSource := draw [[dot,dot,s],[dot,dot],[s,r],[s],[r]]
def aNext := draw [[dot,dot],[s],[r]]
def cPainting := draw [[dot,dot,dot,dot,r],[dot,dot],[s,r],[s],[r]]

theorem unitary_examples :
    UnitaryOK aSource ∧ UnitaryOK aNext ∧ UnitaryOK cPainting ∧
    signature aSource = (4,5) ∧ signature aNext = (2,2) ∧ signature cPainting = (6,5) := by
  simp only [← unitary_iff]
  decide +kernel

def aUnit : UA (diagram U9 (by decide)) :=
  ⟨aSource,YoungDiagram.ext (by decide +kernel),unitary_examples.1⟩

def aStep : UA (diagram U9 (by decide)).shiftLeft :=
  ⟨aNext,YoungDiagram.ext (by decide +kernel),unitary_examples.2.1⟩

def countingUnit : UnitFixed (diagram U11 (by decide)) (6,5) :=
  ⟨⟨cPainting,YoungDiagram.ext (by decide +kernel),unitary_examples.2.2.1⟩,
    unitary_examples.2.2.2.2.2⟩

theorem signed_of_cells {μ : YoungDiagram} (u : UA μ) (e : Signed μ)
    (h : ∀ a ∈ μ.cells, u.val.paint a.1 a.2 = .r ↔ kept e.val a.2 ≤ a.1) :
    unitaryEquiv μ u = e := by
  apply (unitaryEquiv μ).symm.injective
  rw [Equiv.symm_apply_apply]
  apply UA.ext_r
  intro i j hm
  rw [UA.paint_r ((unitaryEquiv μ).symm e),Equiv.apply_symm_apply,and_iff_left (YoungDiagram.mem_iff_lt_colLen.mp hm)]
  exact h (i,j) hm

theorem source_columns : (diagram U9 (by decide)).colLens = U9 :=
  YoungDiagram.colLens_ofColLens (by decide)

theorem counting_columns : (diagram U11 (by decide)).colLens = U11 :=
  YoungDiagram.colLens_ofColLens (by decide)

def aPUP : PUP where
  shape := diagram U9 (by decide)
  cover := false
  u := aUnit
  good := by rw [source_columns]; unfold TypeA.Good; decide

theorem a_signed : aPUP.signData = [(1,1),(1,1),(0,1)] := by
  let e : Signed (diagram U9 (by decide)) :=
    ⟨[(1,1),(1,1),(0,1)],by rw [source_columns]; decide +kernel⟩
  exact congrArg Subtype.val (signed_of_cells aUnit e (by decide +kernel))

theorem a_descent : aUnit.descend = aStep := by
  have h : ∀ a ∈ (diagram U9 (by decide)).shiftLeft.cells,
      aUnit.val.paint a.1 (a.2+1) = .r ↔ aStep.val.paint a.1 a.2 = .r := by decide +kernel
  apply UA.ext_r
  intro i j hm
  rw [UA.descend_r]
  exact h (i,j) hm

theorem jams_12_4 :
    aPUP.group = (false,(4,5)) ∧ aPUP.descend.u.val = aNext ∧
    aPUP.descend.group = (true,(2,2)) ∧
    aPUP.tower = [(false,(4,5)),(true,(2,2)),(false,(0,1)),(true,(0,0))] := by
  have hd : aPUP.descend.u.val = aNext := congrArg Subtype.val a_descent
  refine ⟨Prod.ext rfl unitary_examples.2.2.2.1,hd,?_,?_⟩
  · rw [PUP.group,hd,unitary_examples.2.2.2.2.1]
    change (TypeA.next false (diagram U9 _).colLens,(2,2)) = _
    rw [source_columns]
    rfl
  · rw [PUP.tower,a_signed]
    exact example_12_4

theorem c_signed :
    (unitaryEquiv _ countingUnit.val).val = [(1,1),(1,1),(0,0),(0,0),(1,0)] := by
  let e : Signed (diagram U11 (by decide)) :=
    ⟨[(1,1),(1,1),(0,0),(0,0),(1,0)],by rw [counting_columns]; decide +kernel⟩
  exact congrArg Subtype.val (signed_of_cells countingUnit.val e (by decide +kernel))

theorem counting_2_14 :
    countingUnit.val.val = cPainting ∧ signature cPainting = (6,5) ∧
    (unitaryEquiv _ countingUnit.val).val ∈ unitaryList false U11 (6,5) ∧
    Nat.card (UnitFixed (diagram U11 (by decide)) (6,5)) = 6 := by
  refine ⟨rfl,countingUnit.property,?_,?_⟩
  · rw [c_signed]
    decide +kernel
  · exact (thm_12_5_indices (cv := false) (xs := U11) (by decide) (by decide)
      (by unfold TypeA.Good; decide) (6,5)).2.trans example_2_14

end BMSZ.PaperExamples
