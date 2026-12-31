import CombUnipotent.LeviExtension.CharacterTensorFinite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Construct the tensor-product character by the universal lift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

variable {A C : Type} [CommRing A] [CommRing C] [Algebra ℂ A] [Algebra ℂ C]

/-- Construct the tensor-product character by the universal lift. -/
theorem pencil_evaluation_product (f : A →ₐ[ℂ] ℂ) (g : C →ₐ[ℂ] ℂ) :
    ∃ w : A ⊗[ℂ] C →ₐ[ℂ] ℂ, ∀ a : A, ∀ c : C, w (a ⊗ₜ[ℂ] c) = f a * g c := by
  refine ⟨Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _), ?_⟩
  intro a c
  exact Algebra.TensorProduct.lift_tmul f g (fun _ _ ↦ Commute.all _ _) a c

end BMSZ.Theory.LeviExtension.CompactBase
