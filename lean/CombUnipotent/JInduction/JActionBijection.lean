import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionEquiv
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Every algebra element comes from a unique coherent family. -/
theorem verma_element_bijective (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] :
    Function.Bijective (vermaElement Z P c lam) := by
  rw [verma_element_equiv Z P c lam]
  exact LinearEquiv.bijective _

end BMSZ.Counting.Continuation.AV.Standards
