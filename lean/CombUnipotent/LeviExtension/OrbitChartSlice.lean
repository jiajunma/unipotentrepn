import CombUnipotent.LeviExtension.OrbitChartInvariant
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # Transport C.g and preserve the C.S anticommutation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- Transport C.g and preserve the C.S anticommutation. -/
theorem orbit_chart_slice {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (C : ClassicalSpace V) (A L : End ℂ V) (h : C.S * A = A * C.S) (hA : IsUnit A) (hi : ∀ v w, C.B (A v) (A w) = C.B v w) (hL : L ∈ C.p) : conjugated A L ∈ C.p := by
  change L ∈ C.g ∧ ∀ x, C.S (L x) = - L (C.S x) at hL
  have hDg : conjugated A L ∈ C.g := by
    rw [conjugated_equiv hA L]
    exact skew_transport (D := C) (f := unit_equiv hA) hL.1 hi
  have hAB : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hA
  have hBA : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hA
  have hBS : Ring.inverse A * C.S = C.S * Ring.inverse A := by
    calc
      Ring.inverse A * C.S =
          (Ring.inverse A * C.S) * (A * Ring.inverse A) := by
            rw [hAB, mul_one]
      _ = Ring.inverse A * (C.S * A) * Ring.inverse A := by
            simp only [mul_assoc]
      _ = Ring.inverse A * (A * C.S) * Ring.inverse A := by
            rw [h]
      _ = (Ring.inverse A * A) * C.S * Ring.inverse A := by
            simp only [mul_assoc]
      _ = C.S * Ring.inverse A := by
            rw [hBA, one_mul]
  have hSB : C.S * Ring.inverse A = Ring.inverse A * C.S := hBS.symm
  have hAcomm (z : V) : C.S (A z) = A (C.S z) := by
    have hz := congrArg (fun T : End ℂ V => T z) h
    change C.S (A z) = A (C.S z) at hz
    exact hz
  have hBcomm (z : V) :
      C.S (Ring.inverse A z) = Ring.inverse A (C.S z) := by
    have hz := congrArg (fun T : End ℂ V => T z) hSB
    change C.S (Ring.inverse A z) = Ring.inverse A (C.S z) at hz
    exact hz
  change conjugated A L ∈ C.g ∧
    ∀ x, C.S (conjugated A L x) = - (conjugated A L) (C.S x)
  refine ⟨hDg, fun x => ?_⟩
  change C.S (A (L (Ring.inverse A x))) =
    -(A (L (Ring.inverse A (C.S x))))
  calc
    C.S (A (L (Ring.inverse A x))) =
        A (C.S (L (Ring.inverse A x))) := hAcomm _
    _ = A (-(L (C.S (Ring.inverse A x)))) := by rw [hL.2]
    _ = -(A (L (C.S (Ring.inverse A x)))) := by rw [map_neg]
    _ = -(A (L (Ring.inverse A (C.S x)))) := by rw [hBcomm]

end BMSZ.Theory.LeviExtension.Effective
