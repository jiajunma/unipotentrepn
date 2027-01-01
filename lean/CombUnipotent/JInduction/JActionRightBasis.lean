import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Integral right translation uses the inverse index. -/
theorem verma_action_right_basis (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (g : R.integralGroup lam) (w : R.weyl)  : rightAction P c lam g ((Z.basis P c lam).b w) = (Z.basis P c lam).b (w * g.val⁻¹) := by
  exact (Z.basis P c lam).right (P.invariant c lam A.centre.2 T.invariantCharacters) (Q.integralIn lam g) w

end BMSZ.Counting.Continuation.AV.Standards
