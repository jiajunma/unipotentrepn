import CombUnipotent.JInduction.JVermaSingleton
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- On a Verma class the full polynomial action agrees with its matrix. -/
theorem verma_element_matrix_basis (Z : Standards R Y) (P : Products T Y.obj) (c : Central R)
    (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (w : R.weyl) :
    R.onCartan.asAlgebraHom (vermaElement Z P c lam ((Z.basis P c lam).b w)) =
      Z.matrix P c lam ((Z.basis P c lam).b w) := by
  rw [verma_element_basis, Representation.asAlgebraHom_single_one]
  exact (Z.matrix_verma P c lam w).symm

end BMSZ.Counting.Continuation.AV.Standards
