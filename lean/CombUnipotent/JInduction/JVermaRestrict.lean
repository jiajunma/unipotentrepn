import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The given symmetric power is the restriction of the ambient Cartan action. -/
theorem verma_restricted_action (R : B.Roots) (d : ℕ) (w : R.weyl) (v : (Powers.space (E := B.h) ⊤ d)) :
    (R.symmetric d w v).val = R.onCartan w v.val := by
  rfl

end BMSZ.Counting.Continuation.AV.Standards
