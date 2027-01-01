import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Left translation moves the index by left multiplication. -/
theorem verma_action_left_basis (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (w : R.weyl) : (Z.basis P c lam).action u ((Z.basis P c lam).b w) = (Z.basis P c lam).b (u * w) := by
  simp only [StandardBasis.action, left_apply]

end BMSZ.Counting.Continuation.AV.Standards
