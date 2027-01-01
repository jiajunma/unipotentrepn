import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionTest
import CombUnipotent.JInduction.JVermaRead
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- On a simple family the two translated arguments evaluate its numerator. -/
theorem verma_test_simple_actions (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (g : R.integralGroup lam) (w : R.weyl) (d : ℕ) (ν : B.Weight) (x : B.h) : powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.basis P c lam).action u (rightAction P c lam g (Z.irreducible P c lam w))))) ν x = Z.numerator P c lam w d ((g.val⁻¹).val ν) (R.transpose u x) := by
  exact (verma_test_actions Z P c lam u g (Z.irreducible P c lam w) d ν x).trans
    (verma_action_read Z P c lam w d ((g.val⁻¹).val ν) (R.transpose u x))

end BMSZ.Counting.Continuation.AV.Standards
