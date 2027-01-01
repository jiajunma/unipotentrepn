import CombUnipotent.JInduction.JVermaRestrict
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The unit singleton respects the homogeneous inclusion. -/
theorem verma_restricted_single (R : B.Roots) (d : ℕ) (w : R.weyl) (v : (Powers.space (E := B.h) ⊤ d)) : ((R.symmetric d).asAlgebraHom (MonoidAlgebra.single w (1 : ℂ)) v).val = R.onCartan.asAlgebraHom (MonoidAlgebra.single w (1 : ℂ)) v.val := by
  simp only [Representation.asAlgebraHom_single_one]
  exact verma_restricted_action R d w v

end BMSZ.Counting.Continuation.AV.Standards
