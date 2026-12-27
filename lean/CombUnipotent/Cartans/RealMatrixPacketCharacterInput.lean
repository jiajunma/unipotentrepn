import CombUnipotent.Cartans.RealMatrixPacketCharacterRows
import CombUnipotent.Cartans.RealMatrixPacketRegularInput

/-! # One continuation space for the regular character formula and the wall comparison -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

/-- A joint realization. The same coefficient system, weight action, and
whole continuation representation appear in the two comparison arguments. -/
def CharacterInput : Prop := ∃ D : P.Rows, Nonempty D.RegularInput ∧
  (∀ z, Nonempty (P.DualCell z)) ∧
  Nonempty (P.matrixTable.Restrictions P.chambers D.chart P.simple)

namespace CharacterInput

variable {P}

theorem fullCellTheory (h : P.CharacterInput) : P.FullCellTheory := by
  obtain ⟨D,e,u,_⟩ := h
  exact ⟨D,e,u⟩

theorem standard (h : P.CharacterInput) : P.matrixCartans.Standard := by
  obtain ⟨D,_,_,⟨f⟩⟩ := h
  exact f.standard D.highest.comparison.walls.generates

theorem count (h : P.CharacterInput) (ho : P.FamilyOrder) (hg : P.GeometricCut) :
    Nat.card P.U = Counting.count P.xs P.s P.z P.i := by
  have e := h.fullCellTheory.cellTheory
  exact reduce_with_matrices e.translation e.filtration ho e.weakDuals hg h.standard

end CharacterInput

end BMSZ.Theory.Packet
