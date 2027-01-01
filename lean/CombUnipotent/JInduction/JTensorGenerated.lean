import CombUnipotent.JInduction.JTensorRetract
import CombUnipotent.JInduction.JTensorMonic
import CombUnipotent.JInduction.JTensorSpan
import CombUnipotent.JInduction.JMatrixSpan
import CombUnipotent.JInduction.JTensorBoth
import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The extended action matrices on the actual generated constituent give a copy of the full tensor product. -/
theorem generated_tensor_image [Finite G] [Finite H] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) (h : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) : ∃ q : Representation.IntertwiningMap (P.comp φ) A, q.toLinearMap.comp f.toLinearMap = LinearMap.id ∧ Function.Injective (biExtension (generated φ A P f).toRepresentation A q.toLinearMap) ∧ Submodule.span ℂ (Set.range fun g => (((generated φ A P f).toRepresentation g).comp (f.toLinearMap.codRestrict (generated φ A P f).toSubmodule (generated_mem φ A P f))).comp q.toLinearMap) = LinearMap.range (biExtension (generated φ A P f).toRepresentation A q.toLinearMap) := by
  obtain ⟨q, hq⟩ := restriction_retraction_exists φ A P f hf hA
  refine ⟨q, hq, ?_, ?_⟩
  · exact biExtension_injective (generated φ A P f).toRepresentation A q.toLinearMap f.toLinearMap hq
  · exact biExtension_span (generated φ A P f).toRepresentation A q.toLinearMap
      (f.toLinearMap.codRestrict (generated φ A P f).toSubmodule (generated_mem φ A P f))
      (generated_matrix_span φ A P f hf hA h)

end BMSZ.Counting.JInduction
