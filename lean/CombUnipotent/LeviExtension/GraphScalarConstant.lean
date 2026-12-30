import CombUnipotent.LeviExtension.GraphScalarRestriction
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Specialize the tensor restriction formula at the two complex images of z -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R A B C F Ω ι : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Field F] [Field Ω] [Algebra R B] [Algebra R F] [Algebra A B] [Algebra A C]
    [Algebra F Ω]
    [Algebra ℂ R] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [Algebra ℂ F] [Algebra ℂ Ω]
    [IsScalarTower ℂ A B] [IsScalarTower ℂ R B] [IsScalarTower ℂ A C]
    [IsScalarTower ℂ R F] [IsScalarTower ℂ F Ω]

/-- Specialize the tensor restriction formula at the two complex images of z. -/
theorem graph_scalar_constant (e : F ⊗[R] B ≃ₐ[F] (ι → F)) (i : ι) (ψ : C →+* F)
    (hψ : ∀ a : A, ψ (algebraMap A C a) = e (1 ⊗ₜ[R] algebraMap A B a) i) :
    ∀ z : ℂ, ψ (algebraMap ℂ C z) = algebraMap ℂ F z := by
  intro z
  have h_z : algebraMap A B (algebraMap ℂ A z) = algebraMap R B (algebraMap ℂ R z) := by
    rw [← IsScalarTower.algebraMap_apply ℂ A B,
      ← IsScalarTower.algebraMap_apply ℂ R B]
  have h' := graph_scalar_restriction e i ψ hψ
    (algebraMap ℂ A z) (algebraMap ℂ R z) h_z
  rw [← IsScalarTower.algebraMap_apply ℂ A C,
    ← IsScalarTower.algebraMap_apply ℂ R F] at h'
  exact h'

end BMSZ.Theory.LeviExtension.Effective
