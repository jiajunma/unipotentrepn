import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # The map ratio Q Q l commutes with Q.S -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {X Y : End ℂ V} (l : V ≃ₗ[ℂ] V)

/-- The map ratio Q Q l commutes with Q.S. -/
theorem pencil_orbit_grading (hs : ∀ v, Q.S (l v) = l (Q.S v)) :
    ∀ v : V, Q.S (ratio Q Q l v) = ratio Q Q l (Q.S v) := by
  intro v
  apply sub_eq_zero.mp
  apply Q.nondegenerate.1
  intro w
  rw [map_sub, LinearMap.sub_apply, Q.S_move, ratio_apply, ratio_apply, ← hs, ← hs,
    Q.S_move, sub_self]

end BMSZ.Theory.LeviExtension.Effective
