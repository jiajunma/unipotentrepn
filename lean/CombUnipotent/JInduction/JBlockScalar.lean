import CombUnipotent.JInduction.JBlockTotal
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- A normalized scalar conjugation sum gives a right inverse. -/
theorem blockEvaluate_scalar [Fintype C] (S : Representation ℂ G Z) (d : C → G) (a : U →ₗ[ℂ] Z) (q : Z →ₗ[ℂ] U) (s : ℂ) (T : U →ₗ[ℂ] Z) (t : ℂ) (h : (∑ c : C, linHom S S (d c) (a.comp q)) = t • (LinearMap.id : Module.End ℂ Z)) (hst : s * t = 1) : blockEvaluate S d a (blockRestrict S d q s T) = T := by
  apply LinearMap.ext
  intro x
  rw [blockEvaluate_restrict S d a q s T x, h, LinearMap.smul_apply,
    LinearMap.id_apply, ← mul_smul, hst, one_smul]

end BMSZ.Counting.JInduction
