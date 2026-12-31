import CombUnipotent.Analysis.IntegralPolarCover
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # The two middle evaluation formulas reduce the pointwise value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {Z : Module.End ℂ V} {a : ℂ}
    {y : Module.End ℂ (middle Q E)}

/-- The two middle evaluation formulas reduce the pointwise value. -/
theorem incidence_path_lift (a : ℂ) (y : Module.End ℂ (middle Q E)) :
    ∀ x : middle Q E, (a • grading hE + middleLift hE y) x = (y x : V) := by
  intro x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, grading_middle hE x.prop, smul_zero, zero_add, middle_apply hE y x]

end BMSZ.Theory.LeviExtension.CompactBase
