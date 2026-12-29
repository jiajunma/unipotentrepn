import CombUnipotent.AC.ReesAxis

/-! # The image of the other parameter and the common correction
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (s t : End R M)

theorem range_product :
  t.range.map s = (s * t).range := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨t z, ⟨z, rfl⟩, rfl⟩

end BMSZ.AC.Rees
