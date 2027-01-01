import CombUnipotent.JInduction.JVermaMatrix
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The matrix identity holds for every coherent family and input function. -/
theorem verma_element_matrix_apply (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (z : Coh (P.system c.χ lam)) (h : B.h → ℂ) :
    R.onCartan.asAlgebraHom (vermaElement Z P c lam z) h = Z.matrix P c lam z h := by
  exact LinearMap.congr_fun (LinearMap.congr_fun (verma_element_matrix Z P c lam) z) h

end BMSZ.Counting.Continuation.AV.Standards
