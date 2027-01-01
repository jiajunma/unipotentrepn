import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Projection and residual span the source. -/
theorem block_split_sup (F : X →ₗ[ℂ] Y) (J : Y →ₗ[ℂ] X) (h : ∀ y, F (J y) = y) :
    LinearMap.range J ⊔ LinearMap.ker F = ⊤ := by
  apply top_unique
  intro x hx
  rw [Submodule.mem_sup]
  refine ⟨J (F x), ⟨F x, rfl⟩, x - J (F x), ?_, ?_⟩
  · change F (x - J (F x)) = 0
    rw [map_sub, h, sub_self]
  · abel

end BMSZ.Counting.JInduction
