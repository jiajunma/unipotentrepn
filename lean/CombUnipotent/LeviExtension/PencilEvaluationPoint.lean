import CombUnipotent.LeviExtension.PencilEvaluationTime
import CombUnipotent.LeviExtension.PencilEvaluationRestriction
import CombUnipotent.LeviExtension.CharacterTensorFinite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Extend the two characters to the polynomial tensor product and evaluate the polynomial parameter at t -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

variable {A C : Type} [CommRing A] [CommRing C] [Algebra ℂ A] [Algebra ℂ C]

/-- Extend the two characters to the polynomial tensor product and evaluate the polynomial parameter at t. -/
theorem pencil_evaluation_point (f : A →ₐ[ℂ] ℂ) (g : C →ₐ[ℂ] ℂ) (t : ℂ) :
    ∃ w : (Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C)) →ₐ[ℂ] ℂ,
      w ((Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] (1 : A ⊗[ℂ] C)) = t ∧
        w.comp
            ((Algebra.TensorProduct.includeRight :
                (A ⊗[ℂ] C) →ₐ[ℂ] (Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C))).comp
              (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] (A ⊗[ℂ] C))) =
          f ∧
        w.comp
            ((Algebra.TensorProduct.includeRight :
                (A ⊗[ℂ] C) →ₐ[ℂ] (Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C))).comp
              (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] (A ⊗[ℂ] C))) =
          g := by
  obtain ⟨u, hu_i, hu_j⟩ := pencil_evaluation_restriction f g
  obtain ⟨w, hwt, hwu⟩ := pencil_evaluation_time t u
  refine ⟨w, hwt, ?_, ?_⟩
  · change
      (w.comp (Algebra.TensorProduct.includeRight :
        (A ⊗[ℂ] C) →ₐ[ℂ] (Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C)))).comp
        (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] (A ⊗[ℂ] C)) = f
    rw [hwu, hu_i]
  · change
      (w.comp (Algebra.TensorProduct.includeRight :
        (A ⊗[ℂ] C) →ₐ[ℂ] (Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C)))).comp
        (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] (A ⊗[ℂ] C)) = g
    rw [hwu, hu_j]

end BMSZ.Theory.LeviExtension.CompactBase
