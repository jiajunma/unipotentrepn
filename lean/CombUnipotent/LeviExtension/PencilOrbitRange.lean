import CombUnipotent.LeviExtension.PencilOrbitKernel
import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # The range of Y lies in the middle space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    (Y : End ℂ V)

/-- The range of Y lies in the middle space. -/
theorem pencil_orbit_range (h : grading hE * Y = 0) : ∀ x : V, Y x ∈ middle Q E := by
  intro x
  apply (pencil_orbit_kernel hE (Y x)).mp
  have hx := LinearMap.congr_fun h x
  simpa [Module.End.mul_apply] using hx

end BMSZ.Theory.LeviExtension.Effective
