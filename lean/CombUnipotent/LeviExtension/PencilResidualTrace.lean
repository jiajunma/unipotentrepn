import CombUnipotent.Analysis.IntegralMarkOrbitFrame
import CombUnipotent.LeviExtension.PencilShortSeparation

/-! # The residual linear functional vanishes on the commutator applied to x -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (T L : End ℂ V) (p : V →ₗ[ℂ] W) (x : V)

/-- The residual linear functional vanishes on the commutator applied to x. -/
theorem pencil_residual_trace (T : End ℂ V) (p : V →ₗ[ℂ] W) (x : V) (ht : T x = 0)
    (hp : ∀ v, p (T v) = 0) (Z : End ℂ V) : p (⁅Z, T⁆ x) = 0 := by
  simp [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, map_sub, ht, hp]

end BMSZ.Theory.LeviExtension.Effective
