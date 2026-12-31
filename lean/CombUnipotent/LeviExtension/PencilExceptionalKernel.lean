import CombUnipotent.LeviExtension.PencilExceptionalLeft
import CombUnipotent.LeviExtension.PencilExceptionalRight
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The exceptional pencil vector lies in the kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T A R : End ℂ V) (u : V) (a z : ℂ)

/-- The exceptional pencil vector lies in the kernel. -/
theorem pencil_exceptional_kernel (hu : T (T u) = 0) (hA : A u = (a / 2) • u) (hB : A (T u) = (a / 2) • T u) (hR : R u = 0) (hD : R (T u) = (1 / 4 : ℂ) • u) (ha : a ^ 2 = 1) : (T + z • A + z ^ 2 • R) (T u - (a * z / 2) • u) = 0 := by
  have hXu : (T + z • A + z ^ 2 • R) u =
      T u + (z * (a / 2)) • u := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hA, hR, smul_zero, add_zero]
    module
  have hXTu : (T + z • A + z ^ 2 • R) (T u) =
      (z * (a / 2)) • T u + (z ^ 2 * (1 / 4 : ℂ)) • u := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hu, hB, hD, smul_zero, zero_add]
    module
  have hc : z ^ 2 * (1 / 4 : ℂ) - (a * z / 2) * (z * (a / 2)) = 0 := by
    have hp : (a * z / 2) * (z * (a / 2)) =
        (a ^ 2 * z ^ 2) * (1 / 4 : ℂ) := by ring
    rw [hp, ha]
    ring
  have ht : z * (a / 2) - a * z / 2 = 0 := by ring
  rw [map_sub, map_smul, hXTu, hXu]
  calc
    _ = (z * (a / 2) - a * z / 2) • T u +
          (z ^ 2 * (1 / 4 : ℂ) - (a * z / 2) * (z * (a / 2))) • u := by
      module
    _ = 0 := by
      rw [ht, hc, zero_smul, zero_smul, add_zero]

end BMSZ.Theory.LeviExtension.Effective
