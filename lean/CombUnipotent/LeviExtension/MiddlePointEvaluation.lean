import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittMiddle

/-! # The point ideal is the evaluation kernel at e -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

/-- The point ideal is the evaluation kernel at e. -/
theorem middle_point_evaluation {W : Type} [AddCommGroup W] [Module ℂ W] (e : End ℂ W) :
    RingHom.ker ((MvPolynomial.aeval (R := ℂ) (fun b : Coordinate W ↦ b e) : Poly W →ₐ[ℂ] ℂ)).toRingHom =
      (point e).asIdeal := by
  have hp (p : Poly W) :
      ((MvPolynomial.aeval (R := ℂ) (fun b : Coordinate W ↦ b e) :
          Poly W →ₐ[ℂ] ℂ)).toRingHom p =
        MvPolynomial.eval (fun b : Coordinate W ↦ b e) p := by
    simp [MvPolynomial.aeval_eq_eval]
  apply Ideal.ext
  intro p
  change
      p ∈ RingHom.ker
          ((MvPolynomial.aeval (R := ℂ) (fun b : Coordinate W ↦ b e) :
              Poly W →ₐ[ℂ] ℂ)).toRingHom ↔
        p ∈ RingHom.ker (MvPolynomial.eval (fun b : Coordinate W ↦ b e))
  simp only [RingHom.mem_ker]
  rw [hp p]

end BMSZ.Theory.LeviExtension.Effective
