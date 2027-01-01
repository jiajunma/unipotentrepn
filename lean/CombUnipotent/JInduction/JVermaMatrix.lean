import CombUnipotent.JInduction.JVermaBasis
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The whole group algebra action is the existing matrix on all Cartan functions. -/
theorem verma_element_matrix (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z]  : R.onCartan.asAlgebraHom.toLinearMap.comp (vermaElement Z P c lam) = Z.matrix P c lam := by
  apply (Z.basis P c lam).b.ext
  intro w
  exact verma_element_matrix_basis Z P c lam w

end BMSZ.Counting.Continuation.AV.Standards
