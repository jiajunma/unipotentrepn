import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # Commutation with C.S persists after Ring.inverse -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- Commutation with C.S persists after Ring.inverse. -/
theorem orbit_chart_commutation (h : C.S * A = A * C.S) :
    C.S * Ring.inverse A = Ring.inverse A * C.S := by
  by_cases hA : IsUnit A
  · have h₁ : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hA
    have h₂ : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hA
    calc
      C.S * Ring.inverse A = (Ring.inverse A * A) * C.S * Ring.inverse A := by
        rw [h₁, one_mul]
      _ = Ring.inverse A * (A * C.S) * Ring.inverse A := by
        simp only [mul_assoc]
      _ = Ring.inverse A * (C.S * A) * Ring.inverse A := by
        rw [h.symm]
      _ = Ring.inverse A * C.S * (A * Ring.inverse A) := by
        simp only [mul_assoc]
      _ = Ring.inverse A * C.S := by
        rw [h₂, mul_one]
  · rw [Ring.inverse_non_unit A hA, mul_zero, zero_mul]

end BMSZ.Theory.LeviExtension.Effective
