import CombUnipotent.LeviExtension.MiddlePointScalar
import CombUnipotent.LeviExtension.MiddlePointEvaluation
import CombUnipotent.LeviExtension.FibreTensorEquivalence
import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittMiddle

/-! # Tensor comparison along point evaluation gives the complex fibre formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W : Type} (Ω : Type) [AddCommGroup W] [Module ℂ W] [Field Ω] [Algebra ℂ Ω]
    (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]


/-- Tensor comparison along point evaluation gives the complex fibre formula. -/
theorem middle_complex_fibre (e : End ℂ W) :
    letI : Algebra (Poly W) Ω := (MvPolynomial.aeval (fun b : Coordinate W ↦ read b ((1:Ω) ⊗ₜ[ℂ] e))).toRingHom.toAlgebra;
    ∃ f : (Ω ⊗[Poly W] N) ≃ₗ[Ω] (Ω ⊗[ℂ] Fibre N e), ∀ (z : Ω) (n : N),
      f (z ⊗ₜ[Poly W] n) = z ⊗ₜ[ℂ] ((multiple N (point e).asIdeal).mkQ n) := by
  letI : Algebra (Poly W) Ω :=
    (MvPolynomial.aeval (fun b : Coordinate W ↦ read b ((1:Ω) ⊗ₜ[ℂ] e))).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Poly W) Ω :=
    entry_polynomial_tower Ω
      (fun b : Coordinate W ↦ read b ((1:Ω) ⊗ₜ[ℂ] e))
  have hcomp := fibre_tensor_equivalence Ω (Poly W) N
    (MvPolynomial.aeval (R := ℂ)
      (fun b : Coordinate W ↦ b e) : Poly W →ₐ[ℂ] ℂ)
    (fun p ↦ middle_point_scalar Ω e p)
  rw [middle_point_evaluation e] at hcomp
  exact hcomp

end BMSZ.Theory.LeviExtension.Effective
