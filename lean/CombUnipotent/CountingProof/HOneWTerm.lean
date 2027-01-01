import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneWChange
import CombUnipotent.CountingProof.HOneWPermute
import CombUnipotent.CountingProof.HOneWDual
import CombUnipotent.CountingProof.HOneWScale

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- One signed summand after translation. -/
theorem signed_entry_term [Fintype W] {b : W} (hb : cs.IsLongest b) (p : W × W) (i j x : W) :
    complexColumn cs j x * regularOperator p (complexDual cs b i) x =
      (complexSign cs i * complexSign cs j * complexSign cs p.1 * complexSign cs p.2) *
        (complexDual cs b (b * j) (b * x) *
          regularOperator (changeLeft b p) (complexColumn cs (b * i)) (b * x)) := by
  rw [regularOperator_apply, regularOperator_apply]
  rw [changeLeft_inv cs hb]
  rw [complexDual_translate cs hb]
  rw [complexDual_apply]
  rw [entry_sign_product cs p i j x]
  ring

end BMSZ.Counting.Hecke
