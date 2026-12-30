import CombUnipotent.LeviExtension.LiftAxes
import CombUnipotent.LeviExtension.AxisCriterion

/-! # Division by the transverse variable in a free block -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.Columns
open BMSZ.Theory.LeviExtension.Punctured
variable {Y : Type} [AddCommGroup Y] [Module Plane Y]
    {ι : Type} [Fintype ι] {P : Submodule Plane Y}
    {π : Y →ₗ[Plane] (ι → Plane)} (b : (ι → Plane) →ₗ[Plane] Y)

/-- Divide each vanishing component in the polynomial ring before considering the submodule. -/
theorem block_division (x : ι → Plane)
    (h : ∀ i, project Columns.t ![1,0] (x i) = 0) :
  ∃ z : ι → Plane, Columns.s • z = x := by
  classical
  have hd : ∀ i, Columns.s ∣ x i := by
    intro i
    simpa only [h i, sub_zero] using
      (Columns.inducing_coordinates.divides (x i))
  choose z hz using hd
  refine ⟨z, funext fun i => ?_⟩
  change Columns.s * z i = x i
  exact (hz i).symm

end BMSZ.Theory.LeviExtension.CompactLift
