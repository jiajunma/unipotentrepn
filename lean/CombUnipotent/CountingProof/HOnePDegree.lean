import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The right component has positive dimension in character form. -/
theorem rightCell_degree_ne [Fintype W] (d : Basis W ℂ (W → ℂ)) (i : W) : (rightCell d i).character 1 ≠ 0 := by
  letI : Nonempty (Component (doubleAction W) d i) :=
    ⟨⟨i, .refl, .refl⟩⟩
  rw [Representation.char_one, Nat.cast_ne_zero]
  exact (Module.finrank_pos :
    0 < Module.finrank ℂ (Component (doubleAction W) d i → ℂ)).ne'

end BMSZ.Counting.Hecke
