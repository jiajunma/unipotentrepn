import CombUnipotent.Analysis.IntegralPolarCover
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # Grading fixes E and the middle lift vanishes on E -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {Z : Module.End ℂ V} {a : ℂ}
    {y : Module.End ℂ (middle Q E)}

/-- Grading fixes E and the middle lift vanishes on E. -/
theorem incidence_path_time (a : ℂ) (y : Module.End ℂ (middle Q E)) : ∀ x ∈ E, (a • grading hE + middleLift hE y) x = a • x := by
  intro x hx
  simp [grading_left hE, middle_left hE y, hx]

end BMSZ.Theory.LeviExtension.CompactBase
