import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionLeftBasis
import CombUnipotent.JInduction.JVermaSingleton
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The full Verma element transforms by left multiplication. -/
theorem verma_element_left (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (z : Coh (P.system c.χ lam))  : vermaElement Z P c lam ((Z.basis P c lam).action u z) = MonoidAlgebra.single u (1 : ℂ) * vermaElement Z P c lam z := by
  have h :
      (vermaElement Z P c lam).comp ((Z.basis P c lam).action u) =
        (LinearMap.mulLeft ℂ (MonoidAlgebra.single u (1 : ℂ))).comp
          (vermaElement Z P c lam) := by
    apply (Z.basis P c lam).b.ext
    intro w
    simp only [LinearMap.comp_apply, verma_action_left_basis, verma_element_basis,
      LinearMap.mulLeft_apply, MonoidAlgebra.single_mul_single, one_mul]
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using
    LinearMap.congr_fun h z

end BMSZ.Counting.Continuation.AV.Standards
