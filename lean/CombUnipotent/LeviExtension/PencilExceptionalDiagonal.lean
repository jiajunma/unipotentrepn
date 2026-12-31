import CombUnipotent.LeviExtension.PencilExceptionalLeft
import CombUnipotent.LeviExtension.PencilExceptionalRight
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The chain vector is an eigenvector for the expanded pencil -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T A R : End ℂ V) (u : V) (a z : ℂ)

/-- The chain vector is an eigenvector for the expanded pencil. -/
theorem pencil_exceptional_diagonal (hu : T (T u) = 0) (hA : A u = (a / 2) • u) (hB : A (T u) = (a / 2) • T u) (hR : R u = 0) (hD : R (T u) = (1 / 4 : ℂ) • u) (ha : a ^ 2 = 1) : (T + z • A + z ^ 2 • R) (T u + (a * z / 2) • u) = (a * z) • (T u + (a * z / 2) • u) := by
  have h₁ : a * z / 2 + z * (a / 2) = a * z := by ring
  have h₂ : z * ((a * z / 2) * (a / 2)) + z ^ 2 * (1 / 4 : ℂ) = z ^ 2 / 2 := by
    linear_combination (z ^ 2 / 4) * ha
  have h₃ : (a * z) * (a * z / 2) = z ^ 2 / 2 := by
    linear_combination (z ^ 2 / 2) * ha
  have hTv : T (T u + (a * z / 2) • u) = (a * z / 2) • T u := by
    rw [map_add, map_smul, hu, zero_add]
  have hAv : A (T u + (a * z / 2) • u) =
      (a / 2) • T u + ((a * z / 2) * (a / 2)) • u := by
    rw [map_add, map_smul, hB, hA, smul_smul]
  have hRv : R (T u + (a * z / 2) • u) = (1 / 4 : ℂ) • u := by
    rw [map_add, map_smul, hD, hR, smul_zero, add_zero]
  have hmain : (T + z • A + z ^ 2 • R) (T u + (a * z / 2) • u) =
      (a * z) • T u + (z ^ 2 / 2) • u := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    rw [hTv, hAv, hRv]
    calc
      _ = (a * z / 2 + z * (a / 2)) • T u +
          (z * ((a * z / 2) * (a / 2)) + z ^ 2 * (1 / 4 : ℂ)) • u := by
            module
      _ = (a * z) • T u + (z ^ 2 / 2) • u := by rw [h₁, h₂]
  calc
    (T + z • A + z ^ 2 • R) (T u + (a * z / 2) • u) =
        (a * z) • T u + (z ^ 2 / 2) • u := hmain
    _ = (a * z) • (T u + (a * z / 2) • u) := by
      rw [smul_add, smul_smul, h₃]

end BMSZ.Theory.LeviExtension.Effective
