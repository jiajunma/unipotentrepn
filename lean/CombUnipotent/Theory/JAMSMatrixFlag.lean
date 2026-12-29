import CombUnipotent.Theory.JAMSMatrixRadical
import CombUnipotent.Theory.JAMSUpperMaximal
import CombUnipotent.Theory.JAMSProjectionLaws
import CombUnipotent.Annihilator.HighestWeight

/-! # The classical flag and its highest weight relations on matrix generators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Continuation.AV

/-- Lie data of the actual form-preserving matrices, with their given generators. -/
def matrixData (f : Family) (n : ℕ) : LieData where
  L := f.Lie n

/-- The flag in the original column order, including empty and abelian cases. -/
def matrixFlag (f : Family) (n : ℕ) : Flag (matrixData f n) where
  reductive := matrix_reductive f n
  b := matrixUpper f n
  solvable := upper_solvable f n
  maximal := upper_maximal f n
  h := matrixDiagonal f n
  cartan := diagonal_cartan f n
  le := diagonal_le_upper f n
  pr := upperProjection f n
  fixes := upperProjection_fixes
  bracket := upperProjection_bracket

/-- The relation for a chosen weight on the diagonal before taking its span. -/
def upperRelation {f : Family} {n : ℕ} (μ : (matrixFlag f n).Weight)
    (x : matrixUpper f n) : f.U n :=
  ι ℂ x.val - algebraMap ℂ (f.U n) (μ (upperProjection f n x))

end BMSZ.Theory.Paper.JAMS.Family
