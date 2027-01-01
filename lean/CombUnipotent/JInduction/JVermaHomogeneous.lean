import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JVermaRestrict
import CombUnipotent.JInduction.JVermaMatrixValue
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The symmetric action of the Verma element computes the matrix on every homogeneous vector. -/
theorem verma_action_homogeneous (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (z : Coh (P.system c.χ lam)) (d : ℕ) (v : (Powers.space (E := B.h) ⊤ d)) : ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z) v).val = Z.matrix P c lam z v.val := by
  let j : (R.symmetric d).IntertwiningMap R.onCartan :=
    { toLinearMap := (Powers.space (E := B.h) ⊤ d).subtype
      isIntertwining' := fun w => rfl }
  calc
    ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z) v).val =
        R.onCartan.asAlgebraHom (vermaElement Z P c lam z) v.val := by
      exact map_smul
        (Representation.IntertwiningMap.equivLinearMapAsModule
          (R.symmetric d) R.onCartan j)
        (vermaElement Z P c lam z)
        ((R.symmetric d).asModuleEquiv.symm v)
    _ = Z.matrix P c lam z v.val :=
      verma_element_matrix_apply Z P c lam z v.val

end BMSZ.Counting.Continuation.AV.Standards
