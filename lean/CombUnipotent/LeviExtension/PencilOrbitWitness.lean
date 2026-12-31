import CombUnipotent.LeviExtension.PencilOrbitRestrict
import CombUnipotent.LeviExtension.PencilOrbitLift
import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # Restrict to the middle and lift back -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    (Y : End ℂ V)

/-- Restrict to the middle and lift back. -/
theorem pencil_orbit_witness (hy : Y ∈ Q.p) (h : grading hE * Y = 0) (k : Y * grading hE = 0) :
    ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ middleLift hE y = Y := by
  obtain ⟨y, hy_mem, hy_restrict⟩ := pencil_orbit_restrict hE Y hy h
  exact ⟨y, hy_mem, pencil_orbit_lift hE Y y hy_restrict k⟩

end BMSZ.Theory.LeviExtension.Effective
