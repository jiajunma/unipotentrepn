import CombUnipotent.Analysis.IntegralMarkOrbitFrame
import CombUnipotent.LeviExtension.PencilResidualSeparation
import CombUnipotent.LeviExtension.PencilShortSeparation

/-! # Residual separation excludes the required pencil difference from the commutators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (T L : End ℂ V) (p : V →ₗ[ℂ] W) (x : V)

/-- Residual separation excludes the required pencil difference from the commutators. -/
theorem pencil_residual_tangent (ht : T x = 0) (hp : ∀ v, p (T v) = 0) (hl : p (L x) ≠ 0) :
    ∀ Z : End ℂ V, (-L) - L ≠ ⁅Z, T⁆ := by
  have hl' : p ((-L) x) ≠ 0 := by
    rw [LinearMap.neg_apply, map_neg]
    exact neg_ne_zero.mpr hl
  simpa only [neg_neg] using pencil_residual_separation T (-L) p x ht hp hl'

end BMSZ.Theory.LeviExtension.Effective
