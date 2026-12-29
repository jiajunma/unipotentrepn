import CombUnipotent.Theory.JAMSRootLaws

/-! # The complete positive system in the matrix Borel -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module
open BMSZ.Counting.Continuation.AV

/-- The complete positive system in the original Borel. The finite set comes
from the nonzero entries and the coroot from the normalized opposite pair. -/
def matrixRoots (f : Family) (n : ℕ) : (matrixFlag f n).Roots where
  positive := matrixPositive f n
  complete α := mem_matrixPositive (f := f) (n := n) α
  coroot := matrixCoroot f n
  pair α ha :=
    (matrix_coroot_properties (f := f) (n := n) (α := α)
      ((mem_matrixPositive (f := f) (n := n) α).mp ha)).1
  root_pair α ha :=
    (matrix_coroot_properties (f := f) (n := n) (α := α)
      ((mem_matrixPositive (f := f) (n := n) α).mp ha)).2

end BMSZ.Theory.Paper.JAMS.Family
