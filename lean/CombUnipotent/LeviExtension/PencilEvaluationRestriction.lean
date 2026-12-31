import CombUnipotent.LeviExtension.PencilEvaluationProduct
import CombUnipotent.LeviExtension.CharacterTensorFinite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Tensor-product lifting gives the required character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

variable {A C : Type} [CommRing A] [CommRing C] [Algebra ℂ A] [Algebra ℂ C]

/-- Tensor-product lifting gives the required character. -/
theorem pencil_evaluation_restriction (f : A →ₐ[ℂ] ℂ) (g : C →ₐ[ℂ] ℂ) :
    ∃ w : (A ⊗[ℂ] C) →ₐ[ℂ] ℂ,
      w.comp (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] (A ⊗[ℂ] C)) = f ∧
      w.comp (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] (A ⊗[ℂ] C)) = g := by
  refine ⟨Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _), ?_, ?_⟩
  · ext a
    simp [Algebra.TensorProduct.lift_tmul]
  · ext c
    simp [Algebra.TensorProduct.lift_tmul]

end BMSZ.Theory.LeviExtension.CompactBase
