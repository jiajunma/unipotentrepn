import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JVermaPower
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The polynomial test on any family is computed by the original matrix. -/
theorem verma_test_value (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (z : Coh (P.system c.χ lam)) (d : ℕ) (ν : B.Weight) (x : B.h) : powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z)) ν x = Z.matrix P c lam z ((⇑ν : B.h → ℂ)^d) x := by
  exact congrFun (verma_action_power Z P c lam z d ν) x

end BMSZ.Counting.Continuation.AV.Standards
