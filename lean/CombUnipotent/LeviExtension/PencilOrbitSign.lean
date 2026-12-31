import CombUnipotent.Analysis.IntegralMarkOrbitClassify
import CombUnipotent.Analysis.IntegralMarkWitness
import CombUnipotent.Orbit.DoubleLevel

/-! # An odd power of minus one is minus one -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {X Y : End ℂ V}
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (N : End ℂ W)

/-- An odd power of minus one is minus one. -/
theorem pencil_orbit_sign (n : ℕ) : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
  rw [pow_succ, pow_mul]
  norm_num

end BMSZ.Theory.LeviExtension.Effective
