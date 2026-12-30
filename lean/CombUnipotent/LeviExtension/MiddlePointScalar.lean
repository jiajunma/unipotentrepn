import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittMiddle

/-! # Point evaluation agrees after scalar extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W : Type} (Ω : Type) [AddCommGroup W] [Module ℂ W] [Field Ω] [Algebra ℂ Ω]
    (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]


/-- Point evaluation agrees after scalar extension. -/
theorem middle_point_scalar (e : End ℂ W) (p : Poly W) :
    letI : Algebra (Poly W) Ω :=
      (MvPolynomial.aeval (fun b : Coordinate W ↦ read b ((1:Ω) ⊗ₜ[ℂ] e))).toRingHom.toAlgebra;
    algebraMap (Poly W) Ω p =
      algebraMap ℂ Ω ((MvPolynomial.aeval (R := ℂ) (fun b : Coordinate W ↦ b e) : Poly W →ₐ[ℂ] ℂ) p) := by
  letI : Algebra (Poly W) Ω :=
    (MvPolynomial.aeval (fun b : Coordinate W ↦
      read b ((1 : Ω) ⊗ₜ[ℂ] e))).toRingHom.toAlgebra
  have hf :
      (fun b : Coordinate W ↦ read b ((1 : Ω) ⊗ₜ[ℂ] e)) =
        algebraMap ℂ Ω ∘ (fun b : Coordinate W ↦ b e) := by
    funext b
    change read b ((1 : Ω) ⊗ₜ[ℂ] e) = algebraMap ℂ Ω (b e)
    rw [read_pure b (1 : Ω) e, Algebra.smul_def, mul_one]
  calc
    algebraMap (Poly W) Ω p =
        (MvPolynomial.aeval (fun b : Coordinate W ↦
          read b ((1 : Ω) ⊗ₜ[ℂ] e))) p := rfl
    _ = (MvPolynomial.aeval (algebraMap ℂ Ω ∘
          (fun b : Coordinate W ↦ b e))) p := by rw [hf]
    _ = algebraMap ℂ Ω
          (MvPolynomial.aeval (fun b : Coordinate W ↦ b e) p) :=
      MvPolynomial.aeval_algebraMap_apply Ω (fun b : Coordinate W ↦ b e) p
    _ = algebraMap ℂ Ω
          ((MvPolynomial.aeval (R := ℂ)
            (fun b : Coordinate W ↦ b e) : Poly W →ₐ[ℂ] ℂ) p) := by
      rfl

end BMSZ.Theory.LeviExtension.Effective
