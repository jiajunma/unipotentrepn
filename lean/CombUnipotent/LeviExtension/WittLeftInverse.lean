import CombUnipotent.LeviExtension.EffectiveWitt
import CombUnipotent.LeviExtension.FibreReindexLinear

/-! # Every middle linear coordinate is the restriction of an ambient coordinate -/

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

/-- Every middle linear coordinate is the restriction of an ambient coordinate. -/
theorem witt_left_inverse :
    Function.Surjective (fun l : Coordinate V ↦ l.comp (middleLift hE)) := by
  exact fibre_reindex_linear (Ω := ℂ) (middleLift hE) (middle_injective hE)

end BMSZ.Theory.LeviExtension.Effective
