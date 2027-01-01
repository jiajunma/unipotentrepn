import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionPoint
import CombUnipotent.JInduction.JActionWeight
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The two actions give precisely the point and weight substitutions. -/
theorem verma_test_actions (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (g : R.integralGroup lam) (z : Coh (P.system c.χ lam)) (d : ℕ) (ν : B.Weight) (x : B.h) : powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.basis P c lam).action u (rightAction P c lam g z)))) ν x = powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z)) ((g.val⁻¹).val ν) (R.transpose u x) := by
  rw [verma_test_left Z P c lam u (rightAction P c lam g z) d ν x]
  exact verma_test_right Z P c lam g z d ν (R.transpose u x)

end BMSZ.Counting.Continuation.AV.Standards
