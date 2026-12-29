import CombUnipotent.Theory.JAMSFiniteSystem
import CombUnipotent.Theory.JAMSRootPair

/-! # The positive weights and the normalized coroot function of the matrix flag -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module
open BMSZ.Counting.Continuation.AV

/-- The positive weights of the actual upper triangular Lie subalgebra. -/
def matrixPositive (f : Family) (n : ℕ) : Finset (matrixFlag f n).Weight :=
  (matrix_root_finite f n).toFinset

/-- Choose the normalized bracket on the positive system. The value elsewhere
is immaterial for the root datum. -/
def matrixCoroot (f : Family) (n : ℕ) (α : (matrixFlag f n).Weight) :
    (matrixFlag f n).h := by
  classical
  exact if ha : (matrixFlag f n).Positive α then
    (matrix_root_pair (f := f) (n := n) (α := α) ha).choose else 0

end BMSZ.Theory.Paper.JAMS.Family
