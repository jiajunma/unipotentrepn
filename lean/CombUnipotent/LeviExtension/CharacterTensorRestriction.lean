import Mathlib.RingTheory.TensorProduct.Basic
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Compose the restricted character with the right tensor inclusion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]

/-- Compose the restricted character with the right tensor inclusion. -/
theorem character_tensor_restriction [Algebra A B] [Algebra A Ω] (ψ : (Ω ⊗[A] B) →ₐ[Ω] Ω) : Nonempty (B →ₐ[A] Ω) := by
  exact ⟨(ψ.restrictScalars A).comp Algebra.TensorProduct.includeRight⟩

end BMSZ.Theory.LeviExtension.Effective
