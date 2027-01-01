import CombUnipotent.JInduction.JVermaPower
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open BMSZ.Counting.JInduction Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- On the specified simple coherent family the homogeneous test equals its numerator. -/
theorem verma_action_numerator (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) (ν : B.Weight) : ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u)) (homogeneousInput d ν)).val = Z.numerator P c lam u d ν := by
  exact verma_action_power Z P c lam (Z.irreducible P c lam u) d ν

end BMSZ.Counting.Continuation.AV.Standards
