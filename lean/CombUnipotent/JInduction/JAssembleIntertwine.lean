import CombUnipotent.JInduction.JAssembleInverse
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Move the inverse subgroup action through the retraction. -/
theorem coset_retracted_action (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (b : Representation.IntertwiningMap (S.comp φ) A) (T : U →ₗ[ℂ] Z) (c : C) (h : H) : (A h⁻¹).comp ((b.toLinearMap.comp (S (e (c,1))⁻¹)).comp T) = (b.toLinearMap.comp (S (e (c,h))⁻¹)).comp T := by
  apply LinearMap.ext
  intro x
  rw [coset_inverse_action φ e he S c h]
  exact (Representation.IntertwiningMap.isIntertwining (S.comp φ) A b h⁻¹ (S (e (c, 1))⁻¹ (T x))).symm

end BMSZ.Counting.JInduction
