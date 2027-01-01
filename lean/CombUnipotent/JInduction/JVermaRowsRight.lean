import CombUnipotent.JInduction.JVermaRowsLeft
import CombUnipotent.JInduction.JActionRight
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {U W ι : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The right membership test suffices for both translates. -/
theorem verma_supported_both (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (s : ι → MonoidAlgebra ℂ R.weyl) (u : R.weyl) (g : R.integralGroup lam) (z : Coh (P.system c.χ lam)) (hr : vermaElement Z P c lam z * MonoidAlgebra.single g.val⁻¹ (1 : ℂ) ∈ supportedSpan s) : vermaElement Z P c lam ((Z.basis P c lam).action u (rightAction P c lam g z)) ∈ supportedSpan s := by
  apply verma_supported_left Z P c lam s u (rightAction P c lam g z)
  rw [verma_element_right Z P c lam g z]
  exact hr

end BMSZ.Counting.Continuation.AV.Standards
