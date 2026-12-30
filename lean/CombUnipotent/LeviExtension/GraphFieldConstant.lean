import CombUnipotent.LeviExtension.GraphScalarConstant
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # The graph field is constant on complex scalars -/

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

/-- The graph field is constant on complex scalars. -/
theorem graph_field_constant
    (e : F ⊗[R] B ≃ₐ[F] (ι → F)) (i : ι) (ψ : C →+* F)
    (hψ : ∀ a : A, ψ (algebraMap A C a) = e (1 ⊗ₜ[R] algebraMap A B a) i) :
    ∀ z : ℂ, algebraMap F Ω (ψ (algebraMap ℂ C z)) = algebraMap ℂ Ω z := by
  intro z
  rw [graph_scalar_constant e i ψ hψ z, ← IsScalarTower.algebraMap_apply ℂ F Ω]

end BMSZ.Theory.LeviExtension.Effective
