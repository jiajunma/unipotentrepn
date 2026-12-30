import CombUnipotent.LeviExtension.FibreRationalPoint
import CombUnipotent.LeviExtension.CharacterTensorNontrivial
import CombUnipotent.LeviExtension.CharacterTensorFinite
import CombUnipotent.LeviExtension.CharacterTensorRestriction
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # A normalized A-linear functional yields an A-algebra point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]

/-- A normalized A-linear functional yields an A-algebra point. -/
theorem character_tensor_extend [IsAlgClosed Ω] [Algebra A B] [Algebra A Ω] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ B] (r : B →ₗ[A] Ω) (hr : r 1 = 1) : Nonempty (B →ₐ[A] Ω) := by
  letI : Nontrivial (Ω ⊗[A] B) := character_tensor_nontrivial r hr
  letI : Algebra.FiniteType Ω (Ω ⊗[A] B) := character_tensor_finite
  obtain ⟨ψ⟩ := fibre_rational_point (Ω := Ω) (B := Ω ⊗[A] B)
  exact character_tensor_restriction ψ

end BMSZ.Theory.LeviExtension.Effective
