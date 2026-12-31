import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Expanding the pencil at T u gives the desired exceptional coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T A R : End ℂ V) (u : V) (a z : ℂ)

/-- Expanding the pencil at T u gives the desired exceptional coefficients. -/
theorem pencil_exceptional_right (hu : T (T u) = 0) (hB : A (T u) = (a / 2) • T u) (hD : R (T u) = (1 / 4 : ℂ) • u) : (T + z • A + z ^ 2 • R) (T u) = (a * z / 2) • T u + (z ^ 2 / 4) • u := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hu, hB, hD, zero_add, smul_smul]
  rw [show z * (a / 2) = a * z / 2 by ring,
    show z ^ 2 * (1 / 4 : ℂ) = z ^ 2 / 4 by ring]

end BMSZ.Theory.LeviExtension.Effective
