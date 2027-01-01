import CombUnipotent.JInduction.JMatrixPost
import CombUnipotent.JInduction.JMatrixIntertwiner
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The range of the sum lies in the given multiplicity-one copy. -/
theorem rectangularSum_projection [Fintype H] (S : Representation ℂ H U) (P : Representation ℂ H V) (f : S.IntertwiningMap P) (q : P.IntertwiningMap S) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (hm : ∀ F : S.IntertwiningMap P, ∃ c : ℂ, c • f = F) (B : U →ₗ[ℂ] V) : rectangularSum S P B = f.toLinearMap.comp (rectangularSum S S (q.toLinearMap.comp B)) := by
  obtain ⟨F, hF⟩ := rectangularSum_intertwiner S P B
  obtain ⟨c, hc⟩ := hm F
  have hq_apply (x : U) : q.toLinearMap (f.toLinearMap x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun hq x
  rw [← rectangularSum_post S P q B, ← hF, ← hc]
  ext x
  simp only [LinearMap.comp_apply]
  change c • f.toLinearMap x =
    f.toLinearMap (q.toLinearMap (c • f.toLinearMap x))
  rw [map_smul, map_smul, hq_apply]

end BMSZ.Counting.JInduction
