import CombUnipotent.Cartans.RealMatrixPacketRegularFormula

/-! # Reducing the common packet input to regular character restrictions and wall theory -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

def RegularCharacters : Prop := ∃ D : P.Rows, Nonempty D.RegularInput ∧
  (∀ z, Nonempty (P.DualCell z)) ∧ Nonempty D.Formula

namespace RegularCharacters
variable {P}

theorem characterInput (h : P.RegularCharacters) : P.CharacterInput := by
  obtain ⟨D,e,v,⟨f⟩⟩ := h
  exact ⟨D,e,v,⟨f.restrictions⟩⟩

theorem standard (h : P.RegularCharacters) : P.matrixCartans.Standard :=
  h.characterInput.standard

theorem count (h : P.RegularCharacters) (ho : P.FamilyOrder) (hg : P.GeometricCut) :
    Nat.card P.U = Counting.count P.xs P.s P.z P.i :=
  h.characterInput.count ho hg

end RegularCharacters

end BMSZ.Theory.Packet
