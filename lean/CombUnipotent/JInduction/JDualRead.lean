import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.JActionBijection
import CombUnipotent.JInduction.JDualSingleton
import CombUnipotent.JInduction.JDualDetected
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Nonzero right projection gives a nonzero contragredient operator on the exact Verma element. -/
theorem verma_right_dual_read (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (hG : R.integralGroup lam = ⊤) (U : Representation ℂ R.weyl X) (q : (rightAction P c lam).IntertwiningMap (U.comp (R.integralGroup lam).subtype)) (z : Coh (P.system c.χ lam)) (hz : q z ≠ 0) : U.dual.asAlgebraHom (vermaElement Z P c lam z) ≠ 0 := by
  let e := LinearEquiv.ofBijective (vermaElement Z P c lam)
    (verma_element_bijective Z P c lam)
  have he : ∀ y, e y = vermaElement Z P c lam y := by
    intro y
    rfl
  let F := q.toLinearMap.comp e.symm.toLinearMap
  refine right_dual_detected U F
    (verma_right_dual_singleton Z P c lam hG e he U q)
    (vermaElement Z P c lam z) ?_
  change q (e.symm (e z)) ≠ 0
  rw [e.symm_apply_apply]
  exact hz

end BMSZ.Counting.Continuation.AV.Standards
