import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Pointwise substitution proves the exceptional left identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T A R : End ℂ V) (u : V) (a z : ℂ)

/-- Pointwise substitution proves the exceptional left identity. -/
theorem pencil_exceptional_left (T A R : End ℂ V) (u : V) (a z : ℂ) (hA : A u = (a / 2) • u) (hR : R u = 0) : (T + z • A + z ^ 2 • R) u = T u + (a * z / 2) • u := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hA, hR, smul_zero, add_zero]
  rw [← mul_smul, show z * (a / 2) = a * z / 2 by ring]

end BMSZ.Theory.LeviExtension.Effective
