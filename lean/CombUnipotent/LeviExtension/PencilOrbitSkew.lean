import CombUnipotent.Analysis.IntegralMarkOrbitClassify
import CombUnipotent.LeviExtension.PencilOrbitSign
import CombUnipotent.Analysis.IntegralMarkWitness
import CombUnipotent.Orbit.DoubleLevel

/-! # Odd powers of an element of Q.p remain in Q.p -/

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

/-- Odd powers of an element of Q.p remain in Q.p. -/
theorem pencil_orbit_skew (hx : X ∈ Q.p) (n : ℕ) : X ^ (2 * n + 1) ∈ Q.p := by
  have hs : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  refine ⟨?_, ?_⟩
  · intro x y
    rw [skew_pow hx.1 (2 * n + 1) x y, hs]
    ring
  · intro x
    rw [grade_pow hx (2 * n + 1) x, hs]
    simp

end BMSZ.Theory.LeviExtension.Effective
