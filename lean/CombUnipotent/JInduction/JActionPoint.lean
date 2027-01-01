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

/-- A left translate moves the point by the transpose at the left element. -/
theorem verma_test_left
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
    [A : AV.RootAndCentre R] [AV.HighestCharacters Z]
    (u : R.weyl) (z : Coh (P.system c.χ lam)) (d : ℕ) (ν : B.Weight) (x : B.h) :
    powerRead d ((R.symmetric d).asAlgebraHom
      (vermaElement Z P c lam ((Z.basis P c lam).action u z))) ν x =
    powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z)) ν
      (R.transpose u x) := by
  rw [verma_test_value, verma_test_value, Z.matrix_left P c lam] <;>
    (try simp only [mul_apply_eq_comp, Function.comp_apply]) <;> rfl

end BMSZ.Counting.Continuation.AV.Standards
