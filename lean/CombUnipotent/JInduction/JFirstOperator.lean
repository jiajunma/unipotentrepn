import CombUnipotent.JInduction.JFirstTest
import CombUnipotent.JInduction.JPowerIff
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Vanishing on the full Cartan family detects the zero homogeneous operator. -/
theorem verma_degree_operator_zero (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ)  : (R.symmetric d).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u)) = 0 ↔ (∀ ν, Z.numerator P c lam u d ν = 0) := by
  exact (power_read_zero_iff d _).symm.trans (verma_degree_test_zero Z P c lam u d)

end BMSZ.Counting.Continuation.AV.Standards
