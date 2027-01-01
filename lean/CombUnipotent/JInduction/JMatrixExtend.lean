import CombUnipotent.CountingProof.WeylFibre

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A linear map from a subspace extends to an endomorphism. -/
theorem linear_extension_to_matrix (a : U →ₗ[ℂ] Z) (ha : Function.Injective a) (T : U →ₗ[ℂ] Z) : ∃ X : Module.End ℂ Z, X.comp a = T := by
  obtain ⟨b, hb⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  refine ⟨T.comp b, ?_⟩
  rw [LinearMap.comp_assoc, hb, LinearMap.comp_id]

end BMSZ.Counting.JInduction
