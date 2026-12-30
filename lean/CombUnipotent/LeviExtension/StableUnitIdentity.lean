import CombUnipotent.LeviExtension.EffectiveUnit
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # At the identity the conjugated scalar coordinate and composed linear form simplify -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule

/-- At the identity the conjugated scalar coordinate and composed linear form simplify. -/
theorem stable_unit_identity (l : Coordinate V) :
    l ((s.rep 1).conj (grading hE)) = l (grading hE) ∧
      (l.comp (s.rep 1).conj.toLinearMap).comp (middleLift hE) =
        l.comp (middleLift hE) := by
  have hs : s.rep 1 = 1 := map_one s.rep
  have hc : ∀ v, (s.rep 1).conj v = v := by
    intro v
    rw [hs]
    ext z
    rfl
  constructor
  · exact congrArg l (hc (grading hE))
  · apply LinearMap.ext
    intro z
    exact congrArg l (hc (middleLift hE z))

end BMSZ.Theory.LeviExtension.Effective
