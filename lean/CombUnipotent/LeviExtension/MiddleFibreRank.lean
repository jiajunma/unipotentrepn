import CombUnipotent.LeviExtension.MiddleTensorRank
import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittMiddle

/-! # Rank is transported from the entry quotient to the fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W : Type} (Ω : Type) [AddCommGroup W] [Module ℂ W] [Field Ω] [Algebra ℂ Ω]
    (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]


/-- Rank is transported from the entry quotient to the fibre. -/
theorem middle_fibre_rank (e : End ℂ W) :
    finrank Ω ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N ((1 : Ω) ⊗ₜ[ℂ] e)) = finrank ℂ (Fibre N e) := by
  classical
  letI : Algebra (Poly W) Ω :=
    (MvPolynomial.aeval (fun b : Coordinate W ↦ read b ((1 : Ω) ⊗ₜ[ℂ] e))).toRingHom.toAlgebra
  have h₁ : finrank Ω ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N ((1 : Ω) ⊗ₜ[ℂ] e)) =
      finrank Ω (Ω ⊗[Poly W] N) := by
    obtain ⟨E, hE⟩ := middle_tensor_fibre N ((1 : Ω) ⊗ₜ[ℂ] e)
    first
    | exact LinearEquiv.finrank_eq E
    | exact (LinearEquiv.finrank_eq E).symm
  have h₂ : finrank Ω (Ω ⊗[Poly W] N) = finrank ℂ (Fibre N e) := by
    first
    | exact middle_tensor_rank Ω N e
    | exact MiddleTensorRank.middle_tensor_rank Ω N e
  exact h₁.trans h₂

end BMSZ.Theory.LeviExtension.Effective
