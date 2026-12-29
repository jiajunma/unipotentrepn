import CombUnipotent.Theory.JAMSUpperMatrices
import CombUnipotent.Theory.JAMSLinearColumns
import CombUnipotent.Symmetric.MarkedBorelClassification
import CombUnipotent.Annihilator.AmbientTrace

/-! # The defining Lie representation of the three matrix families -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Continuation.AV

/-- The infinitesimal action in the fixed order of the defining columns. -/
def definingColumns (f : Family) (n : ℕ) : f.Lie n →ₗ⁅ℂ⁆ Module.End ℂ (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin n))).toLieEquiv.toLieHom.comp
    (skewAdjointMatricesLieSubalgebra (f.gram n)).incl

end BMSZ.Theory.Paper.JAMS.Family
