import CombUnipotent.JInduction.JVermaNumerator
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open BMSZ.Counting.JInduction Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Evaluation at a Cartan element is the bivariate numerator. -/
theorem verma_action_read (Z : Standards R Y) (P : Products T Y.obj) (c : Central R)
    (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ)
    (ν : B.Weight) (x : B.h) :
    powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u))) ν x =
      Z.numerator P c lam u d ν x := by
  exact congrFun (verma_action_numerator Z P c lam u d ν) x

end BMSZ.Counting.Continuation.AV.Standards
