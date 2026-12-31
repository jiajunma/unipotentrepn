import CombUnipotent.LeviExtension.PencilEvaluationProduct
import CombUnipotent.LeviExtension.CharacterTensorFinite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Combine evaluation at t with u by the tensor-product lift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

variable {A C : Type} [CommRing A] [CommRing C] [Algebra ℂ A] [Algebra ℂ C]

/-- Combine evaluation at t with u by the tensor-product lift. -/
theorem pencil_evaluation_time (t : ℂ) (u : C →ₐ[ℂ] ℂ) : ∃ w : (Polynomial ℂ ⊗[ℂ] C) →ₐ[ℂ] ℂ, w ((Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] (1 : C)) = t ∧ w.comp (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] (Polynomial ℂ ⊗[ℂ] C)) = u := by
  refine ⟨Algebra.TensorProduct.lift (Polynomial.aeval t) u (fun _ _ ↦ Commute.all _ _), ?_, ?_⟩
  · rw [Algebra.TensorProduct.lift_tmul]
    simp
  · apply AlgHom.ext
    intro c
    simp [Algebra.TensorProduct.lift_tmul]

end BMSZ.Theory.LeviExtension.CompactBase
