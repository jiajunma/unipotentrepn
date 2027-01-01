import CombUnipotent.JInduction.JActionLeft
import CombUnipotent.JInduction.JFibreLeft
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {U W ι : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- Left multiplication preserves membership in the original supported span. -/
theorem verma_supported_left (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (s : ι → MonoidAlgebra ℂ R.weyl) (u : R.weyl) (z : Coh (P.system c.χ lam)) (hz : vermaElement Z P c lam z ∈ supportedSpan s) : vermaElement Z P c lam ((Z.basis P c lam).action u z) ∈ supportedSpan s := by
  rw [verma_element_left Z P c lam u z]
  exact supported_span_mul s (MonoidAlgebra.single u (1 : ℂ)) ⟨vermaElement Z P c lam z, hz⟩

end BMSZ.Counting.Continuation.AV.Standards
