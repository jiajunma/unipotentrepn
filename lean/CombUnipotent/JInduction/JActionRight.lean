import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionRightBasis
import CombUnipotent.JInduction.JVermaSingleton
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The right integral action becomes right multiplication by the inverse. -/
theorem verma_element_right (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (g : R.integralGroup lam) (z : Coh (P.system c.χ lam))  : vermaElement Z P c lam (rightAction P c lam g z) = vermaElement Z P c lam z * MonoidAlgebra.single g.val⁻¹ (1 : ℂ) := by
  have hmap :
      (vermaElement Z P c lam).comp (rightAction P c lam g) =
        (LinearMap.mulRight ℂ (MonoidAlgebra.single g.val⁻¹ (1 : ℂ))).comp
          (vermaElement Z P c lam) := by
    apply (Z.basis P c lam).b.ext
    intro w
    simp only [LinearMap.comp_apply]
    rw [verma_action_right_basis, verma_element_basis, verma_element_basis]
    change MonoidAlgebra.single (w * g.val⁻¹) (1 : ℂ) =
      MonoidAlgebra.single w (1 : ℂ) *
        MonoidAlgebra.single g.val⁻¹ (1 : ℂ)
    rw [MonoidAlgebra.single_mul_single, one_mul]
  exact LinearMap.congr_fun hmap z

end BMSZ.Counting.Continuation.AV.Standards
