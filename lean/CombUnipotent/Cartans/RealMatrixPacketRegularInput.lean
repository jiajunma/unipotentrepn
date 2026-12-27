import CombUnipotent.Cartans.RealMatrixPacketFullBlock

/-! # The singular input from translation of highest weight modules -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

namespace Rows
variable {P} (D : P.Rows)

/-- The Schmid--Zuckerman, finite-dimensional weight and translation
data on the full space. Vanishing by simple descents is used only on
the highest weight side. -/
structure RegularInput where
  indexEquiv : D.index ≃ P.basis
  block : D.Block
  extremal : Wall.Extremal D.chart P.φ block.ν
  stabilizer : Wall.Stabilizer D.highest.A P.φ P.simple block.ν
  X : (Σ z, (D.data z).I) → Wall.Fibre D.highest.R
  Y : (Σ z, D.highest.K z) → Wall.Fibre D.highest.R
  value (i : Σ z, (D.data z).I) :
    D.chart.value block.ν (D.b i) = 0 → Subsingleton (X i).V
  regular (i : Σ z, (D.data z).I) :
    (X i).ann = (Y (D.highest.a i)).ann
  descent (k : Σ z, D.highest.K z) : Subsingleton (Y k).V →
    ∃ j, P.simple j ∈ Set.range P.φ ∧
      Subsingleton ((D.highest.comparison.walls.walls j).Y k).V

namespace RegularInput
variable {D} (E : D.RegularInput)

theorem zero (i : D.index) (h : D.chart.value E.block.ν (D.b (D.toFull i)) = 0) :
    ∃ j, P.simple j ∈ Set.range P.φ ∧
      Subsingleton ((D.highest.comparison.walls.walls j).X (D.toFull i)).V := by
  have hy : Subsingleton (E.Y (D.highest.a (D.toFull i))).V :=
    not_nontrivial_iff_subsingleton.mp fun hn ↦
      not_nontrivial_iff_subsingleton.mpr (E.value _ h)
        (Wall.nonzero_of_ann (E.regular _).symm hn)
  obtain ⟨j,hj,hs⟩ := E.descent _ hy
  exact ⟨j,hj,not_nontrivial_iff_subsingleton.mp fun hn ↦
    not_nontrivial_iff_subsingleton.mpr hs
      (Wall.nonzero_of_ann ((D.highest.comparison.walls.walls j).translated _) hn)⟩

def singular : D.Singular where
  indexEquiv := E.indexEquiv
  ν := E.block.ν
  stabilizer := E.stabilizer
  regular := E.extremal.exists_return.some
  embed := (D.chart.equations.block E.block.ν).subtype ∘ₗ E.block.inc
  inj := Subtype.val_injective.comp E.block.inj
  square x := congrArg Subtype.val (E.block.square x)
  onto := E.block.onto
  zero := E.zero
  irreducible := E.block.simple

end RegularInput
end Rows

/-- A realization using only the full infinitesimal-character block. -/
def FullCellTheory : Prop := ∃ D : P.Rows, Nonempty D.RegularInput ∧ ∀ z, Nonempty (P.DualCell z)

theorem FullCellTheory.cellTheory {P : Packet} (h : P.FullCellTheory) : P.CellTheory := by
  obtain ⟨D,⟨E⟩,u⟩ := h
  exact ⟨D,⟨E.singular⟩,u⟩

end BMSZ.Theory.Packet
