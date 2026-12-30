import CombUnipotent.LeviExtension.PairedWittPower
import CombUnipotent.LeviExtension.MiddleLiftCompression
import CombUnipotent.LeviExtension.WittSeparation

/-! # The middle lift is a section of middle compression -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- The middle lift is a section of middle compression. -/
theorem middle_lift_section (y : End ℂ (middle Q E)) :
    middleLiftCompression hE (middleLift hE y) = y := by
  apply LinearMap.ext
  intro w
  change (hE.coordinates.symm ((middleLift hE y) w)).2.1 = y w
  rw [middle_apply hE y w]
  have hcoord : hE.coordinates ((0, y w, 0) : Blocks Q E) = (y w : V) := by
    rw [coordinates_apply hE]
    simp
  have hinv : hE.coordinates.symm (y w : V) =
      ((0, y w, 0) : Blocks Q E) := by
    rw [← hcoord]
    exact hE.coordinates.symm_apply_apply _
  rw [hinv]

end BMSZ.Theory.LeviExtension.CompactBase
