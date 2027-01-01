import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The chosen range meets the kernel trivially. -/
theorem block_split_disjoint (F : X →ₗ[ℂ] Y) (J : Y →ₗ[ℂ] X) (h : ∀ y, F (J y) = y) :
    Disjoint (LinearMap.range J) (LinearMap.ker F) := by
  rw [disjoint_iff_inf_le]
  rintro x ⟨⟨y, rfl⟩, hx⟩
  have hy : y = 0 := by
    calc
      y = F (J y) := (h y).symm
      _ = 0 := LinearMap.mem_ker.mp hx
  simp [hy]

end BMSZ.Counting.JInduction
