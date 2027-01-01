import CombUnipotent.JInduction.JBlockEvaluate
import CombUnipotent.JInduction.JBlockTerm
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The composite on a vector is the coset sum acting on its image. -/
theorem blockEvaluate_restrict [Fintype C] (S : Representation ℂ G Z) (d : C → G) (a : U →ₗ[ℂ] Z) (q : Z →ₗ[ℂ] U) (s : ℂ) (T : U →ₗ[ℂ] Z) (x : U) : blockEvaluate S d a (blockRestrict S d q s T) x = s • (∑ c : C, linHom S S (d c) (a.comp q)) (T x) := by
  rw [blockEvaluate_apply]
  simp_rw [blockEvaluate_term]
  simp only [LinearMap.sum_apply, Finset.smul_sum]

end BMSZ.Counting.JInduction
