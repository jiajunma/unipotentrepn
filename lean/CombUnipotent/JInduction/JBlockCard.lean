import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- A coset coordinate set is nonempty and has nonzero complex cardinal. -/
theorem block_card_ne_zero [Fintype C] (e : C × H ≃ G) : (Fintype.card C : ℂ) ≠ 0 := by
  classical
  haveI : Nonempty C := ⟨(e.symm 1).1⟩
  have h : Fintype.card C ≠ 0 := Nat.ne_of_gt Fintype.card_pos
  exact Nat.cast_ne_zero.mpr h

end BMSZ.Counting.JInduction
