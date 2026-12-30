import CombUnipotent.LeviExtension.MiddleComplexFibre
import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittMiddle

/-! # The middle tensor and the complex fibre have equal finrank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W : Type} (Ω : Type) [AddCommGroup W] [Module ℂ W] [Field Ω] [Algebra ℂ Ω]
    (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]


/-- The middle tensor and the complex fibre have equal finrank. -/
theorem middle_tensor_rank (e : End ℂ W) :
    letI : Algebra (Poly W) Ω :=
      (MvPolynomial.aeval (fun b : Coordinate W ↦ read b ((1 : Ω) ⊗ₜ[ℂ] e))).toRingHom.toAlgebra
    finrank Ω (Ω ⊗[Poly W] N) = finrank ℂ (Fibre N e) := by
  letI : Algebra (Poly W) Ω :=
    (MvPolynomial.aeval (fun b : Coordinate W ↦ read b ((1 : Ω) ⊗ₜ[ℂ] e))).toRingHom.toAlgebra
  obtain ⟨f, hf⟩ := middle_complex_fibre Ω N e
  calc
    finrank Ω (Ω ⊗[Poly W] N) = finrank Ω (Ω ⊗[ℂ] Fibre N e) := f.finrank_eq
    _ = finrank ℂ (Fibre N e) := by rw [Module.finrank_baseChange]

end BMSZ.Theory.LeviExtension.Effective
