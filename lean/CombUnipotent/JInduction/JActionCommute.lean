import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionBoth
import CombUnipotent.JInduction.JActionLeft
import CombUnipotent.JInduction.JActionRight
import CombUnipotent.JInduction.JActionBijection
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The left and right actions commute on the given coherent families. -/
theorem verma_actions_commute (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (g : R.integralGroup lam) (z : Coh (P.system c.χ lam)) : (Z.basis P c lam).action u (rightAction P c lam g z) = rightAction P c lam g ((Z.basis P c lam).action u z) := by
  apply (verma_element_bijective Z P c lam).injective
  rw [verma_element_actions Z P c lam u g z,
    verma_element_right Z P c lam g,
    verma_element_left Z P c lam u z]

end BMSZ.Counting.Continuation.AV.Standards
