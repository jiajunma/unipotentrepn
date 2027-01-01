import CombUnipotent.JInduction.JProjectMain
import CombUnipotent.JInduction.JBlockScalar
import CombUnipotent.JInduction.JBlockInverse
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The explicit right inverse on a simple ambient representation. -/
theorem block_right_inverse [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (hS : S.IsIrreducible) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (q : Representation.IntertwiningMap (S.comp φ) A) (ha : q.toLinearMap.comp a.toLinearMap = LinearMap.id) (hu : 0 < finrank ℂ U) (T : U →ₗ[ℂ] Z) : blockEvaluate S (fun c => e (c,1)) a.toLinearMap (blockRestrict S (fun c => e (c,1)) q.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) = T := by
  refine blockEvaluate_scalar S (fun c => e (c, 1)) a.toLinearMap q.toLinearMap
    ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T
    ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ) / (finrank ℂ Z : ℂ)) ?_ ?_
  · exact coset_projection_sum φ e he S hS A a q ha
  · exact block_normalization e a.toLinearMap q.toLinearMap ha hu

end BMSZ.Counting.JInduction
