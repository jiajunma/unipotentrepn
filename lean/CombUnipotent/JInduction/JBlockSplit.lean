import CombUnipotent.JInduction.JBlockRight
import CombUnipotent.JInduction.JBlockMaps
import CombUnipotent.JInduction.JBlockComplement
import CombUnipotent.JInduction.JBlockKernel
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The induced matrix operator has the specified split kernel. -/
theorem block_split [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (hS : S.IsIrreducible) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (q : Representation.IntertwiningMap (S.comp φ) A) (ha : q.toLinearMap.comp a.toLinearMap = LinearMap.id) (hu : 0 < finrank ℂ U) : Function.Surjective (blockEvaluate S (fun c => e (c,1)) a.toLinearMap) ∧ Function.Injective (blockRestrict S (fun c => e (c,1)) q.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ)))) ∧ IsCompl (LinearMap.range (blockRestrict S (fun c => e (c,1)) q.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))))) (LinearMap.ker (blockEvaluate S (fun c => e (c,1)) a.toLinearMap)) ∧ finrank ℂ (LinearMap.ker (blockEvaluate S (fun c => e (c,1)) a.toLinearMap)) = Fintype.card C * finrank ℂ U ^ 2 - finrank ℂ U * finrank ℂ Z := by
  have h : ∀ T : U →ₗ[ℂ] Z,
      blockEvaluate S (fun c => e (c, 1)) a.toLinearMap
        (blockRestrict S (fun c => e (c, 1)) q.toLinearMap
          ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) = T :=
    fun T => block_right_inverse φ e he S hS A a q ha hu T
  have hm := block_split_maps _ _ h
  have hc := block_split_complement _ _ h
  have hd := block_kernel_dimension _ hm.1
  exact ⟨hm.1, hm.2, hc, hd⟩

end BMSZ.Counting.JInduction
