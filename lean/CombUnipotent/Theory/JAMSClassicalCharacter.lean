import CombUnipotent.Theory.JAMSMatrixRoots
import CombUnipotent.Theory.JAMSNeutralFunctional
import CombUnipotent.Theory.JAMSCyclicDescent
import CombUnipotent.Annihilator.CentreReduction

/-! # The central character of the matrix flag at the half-neutral parameter -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module BMSZ.Counting.Continuation.AV
open scoped Classical
open BMSZ BMSZ.Theory

/-- The Harish-Chandra character of the matrix flag at the functional of the
leading entries. We use it on the symmetric and alternating forms at the
actual length of the doubled parameter. -/
def classicalChar (f : Family) (n : ℕ) (l : List ℤ) :
    Subalgebra.center ℂ (f.U n) →ₐ[ℂ] ℂ :=
  (matrixRoots f n).centre_theorem.system.χ (neutralFunctional f n l)

end BMSZ.Theory.Paper.JAMS.Family
