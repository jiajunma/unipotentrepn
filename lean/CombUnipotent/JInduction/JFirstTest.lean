import CombUnipotent.JInduction.JFirstFunctions
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Vanishing of the bivariate test is uniform numerator vanishing. -/
theorem verma_degree_test_zero (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) :
  powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u))) = 0 ↔ (∀ ν, Z.numerator P c lam u d ν = 0) := by
  constructor
  · intro h ν
    simpa only [verma_degree_function, Pi.zero_apply] using congrFun h ν
  · intro h
    funext ν
    simpa only [verma_degree_function, Pi.zero_apply] using h ν

end BMSZ.Counting.Continuation.AV.Standards
