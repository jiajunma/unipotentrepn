import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionLeft
import CombUnipotent.JInduction.JActionRight
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The simultaneous action gives the two group algebra multipliers. -/
theorem verma_element_actions (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (g : R.integralGroup lam) (z : Coh (P.system c.χ lam))  : vermaElement Z P c lam ((Z.basis P c lam).action u (rightAction P c lam g z)) = MonoidAlgebra.single u (1 : ℂ) * vermaElement Z P c lam z * MonoidAlgebra.single g.val⁻¹ (1 : ℂ) := by
  rw [verma_element_left Z P c lam u (rightAction P c lam g z),
    verma_element_right Z P c lam g z, mul_assoc]

end BMSZ.Counting.Continuation.AV.Standards
