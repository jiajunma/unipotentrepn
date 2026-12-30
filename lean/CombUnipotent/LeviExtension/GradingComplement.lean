import CombUnipotent.LeviExtension.PairedWittPower
import CombUnipotent.LeviExtension.MiddleLiftCompression
import CombUnipotent.LeviExtension.WittSeparation

/-! # One minus the square of the grading is the middle lift of one -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- One minus the square of the grading is the middle lift of one. -/
theorem grading_complement : (middleLift hE 1 : End ℂ V) = 1 - grading hE ^ 2 := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := hE.coordinates.surjective v
  have hleft : middleLift hE 1 (hE.coordinates x) =
      hE.coordinates (0, x.2.1, 0) := by
    simpa using middle_blocks hE 1 x
  have hsq : (grading hE ^ 2) (hE.coordinates x) =
      hE.coordinates (x.1, 0, x.2.2) := by
    rw [pow_two]
    change grading hE (grading hE (hE.coordinates x)) = _
    rw [grading_blocks hE x]
    rw [grading_blocks hE (x.1, 0, -x.2.2)]
    simp
  change middleLift hE 1 (hE.coordinates x) =
    hE.coordinates x - (grading hE ^ 2) (hE.coordinates x)
  rw [hleft, hsq]
  rw [coordinates_apply hE (0, x.2.1, 0),
    coordinates_apply hE x,
    coordinates_apply hE (x.1, 0, x.2.2)]
  simp only [Submodule.coe_zero, zero_add, add_zero]
  abel

end BMSZ.Theory.LeviExtension.CompactBase
