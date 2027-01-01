import CombUnipotent.JInduction.JBlockRestrict
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Each term in the composite is a scaled conjugate. -/
theorem blockEvaluate_term (S : Representation ℂ G Z) (d : C → G) (a : U →ₗ[ℂ] Z)
    (q : Z →ₗ[ℂ] U) (s : ℂ) (T : U →ₗ[ℂ] Z) (c : C) (x : U) :
    S (d c) (a (blockRestrict S d q s T c x)) =
      s • (linHom S S (d c) (a.comp q)) (T x) := by
  rw [blockRestrict_apply, map_smul, map_smul]
  rfl

end BMSZ.Counting.JInduction
