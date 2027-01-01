import CombUnipotent.JInduction.JVermaRead
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- At each weight the evaluated test equals the existing numerator function. -/
theorem verma_degree_function (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) (ν : B.Weight) : powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u))) ν = Z.numerator P c lam u d ν := by
  funext x
  exact verma_action_read Z P c lam u d ν x

end BMSZ.Counting.Continuation.AV.Standards
