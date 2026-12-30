import CombUnipotent.LeviExtension.PairedWittPower
import CombUnipotent.LeviExtension.MiddleLiftCompression
import CombUnipotent.LeviExtension.WittSeparation

/-! # Middle-lift compression is a projection sandwich -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- Middle-lift compression is a projection sandwich. -/
theorem middle_lift_corner (T : End ℂ V) : middleLift hE (middleLiftCompression hE T) = middleLift hE 1 * T * middleLift hE 1 := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := hE.coordinates.surjective v
  let z : Blocks Q E := hE.coordinates.symm (T x.2.1.val)
  have hz : hE.coordinates z = T x.2.1.val := by
    simp [z]
  have hcomp : (middleLiftCompression hE T) x.2.1 = z.2.1 := by
    rfl
  have hmid : middleLift hE 1 (hE.coordinates x) = x.2.1.val := by
    rw [middle_blocks hE 1 x, coordinates_apply hE]
    simp
  have hleft :
      middleLift hE (middleLiftCompression hE T) (hE.coordinates x) =
        hE.coordinates (0, z.2.1, 0) := by
    rw [middle_blocks hE (middleLiftCompression hE T) x, hcomp]
  have hright :
      middleLift hE 1 (T (middleLift hE 1 (hE.coordinates x))) =
        hE.coordinates (0, z.2.1, 0) := by
    rw [hmid, ← hz]
    simpa using (middle_blocks hE 1 z)
  change middleLift hE (middleLiftCompression hE T) (hE.coordinates x) =
    middleLift hE 1 (T (middleLift hE 1 (hE.coordinates x)))
  exact hleft.trans hright.symm

end BMSZ.Theory.LeviExtension.CompactBase
