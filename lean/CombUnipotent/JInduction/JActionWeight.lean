import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionValue
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- A right translate moves the weight by the inverse integral action. -/
theorem verma_test_right (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (g : R.integralGroup lam) (z : Coh (P.system c.χ lam)) (d : ℕ) (ν : B.Weight) (x : B.h) :
    powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam (rightAction P c lam g z))) ν x = powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z)) ((g.val⁻¹).val ν) x := by
  rw [verma_test_value Z P c lam, verma_test_value Z P c lam, Z.matrix_right P c lam, mul_apply_eq_comp, R.on_power g.val⁻¹ ν d]

end BMSZ.Counting.Continuation.AV.Standards
