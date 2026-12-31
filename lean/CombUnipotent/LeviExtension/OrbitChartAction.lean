import CombUnipotent.LeviExtension.OrbitChartCommutation
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # S commutes with the Cayley transform of A -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- S commutes with the Cayley transform of A. -/
theorem orbit_chart_action (h : C.S * A = A * C.S) : C.S * cayley A = cayley A * C.S := by
  have hadd : C.S * (1 + A) = (1 + A) * C.S := by
    simp only [mul_add, add_mul, mul_one, one_mul, h]
  have hsub : C.S * (1 - A) = (1 - A) * C.S := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, h]
  have hinv : C.S * Ring.inverse (1 - A) =
      Ring.inverse (1 - A) * C.S := by
    by_cases hunit : IsUnit (1 - A)
    · have hBr : (1 - A) * Ring.inverse (1 - A) = 1 :=
        Ring.mul_inverse_cancel (1 - A) hunit
      have hrB : Ring.inverse (1 - A) * (1 - A) = 1 :=
        Ring.inverse_mul_cancel (1 - A) hunit
      have hleft : (Ring.inverse (1 - A) * C.S) * (1 - A) = C.S := by
        calc
          (Ring.inverse (1 - A) * C.S) * (1 - A) =
              Ring.inverse (1 - A) * (C.S * (1 - A)) := mul_assoc _ _ _
          _ = Ring.inverse (1 - A) * ((1 - A) * C.S) := by rw [hsub]
          _ = (Ring.inverse (1 - A) * (1 - A)) * C.S :=
            (mul_assoc _ _ _).symm
          _ = 1 * C.S := by rw [hrB]
          _ = C.S := one_mul _
      have hcomm : Ring.inverse (1 - A) * C.S =
          C.S * Ring.inverse (1 - A) := by
        calc
          Ring.inverse (1 - A) * C.S =
              (Ring.inverse (1 - A) * C.S) * 1 := (mul_one _).symm
          _ = (Ring.inverse (1 - A) * C.S) *
              ((1 - A) * Ring.inverse (1 - A)) := by
            simp only [hBr, mul_one]
          _ = ((Ring.inverse (1 - A) * C.S) * (1 - A)) *
              Ring.inverse (1 - A) := (mul_assoc _ _ _).symm
          _ = C.S * Ring.inverse (1 - A) := by rw [hleft]
      exact hcomm.symm
    · simp only [Ring.inverse_non_unit (1 - A) hunit, mul_zero, zero_mul]
  change C.S * ((1 + A) * Ring.inverse (1 - A)) =
    ((1 + A) * Ring.inverse (1 - A)) * C.S
  calc
    C.S * ((1 + A) * Ring.inverse (1 - A)) =
        (C.S * (1 + A)) * Ring.inverse (1 - A) := (mul_assoc _ _ _).symm
    _ = ((1 + A) * C.S) * Ring.inverse (1 - A) := by rw [hadd]
    _ = (1 + A) * (C.S * Ring.inverse (1 - A)) := mul_assoc _ _ _
    _ = (1 + A) * (Ring.inverse (1 - A) * C.S) := by rw [hinv]
    _ = ((1 + A) * Ring.inverse (1 - A)) * C.S := (mul_assoc _ _ _).symm

end BMSZ.Theory.LeviExtension.Effective
