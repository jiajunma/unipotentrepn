import CombUnipotent.CountingProof.HOnePPath
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Equal principal spans detect the double cell. -/
theorem principalSpan_eq_iff [Fintype W] (d : Basis W ℂ (W → ℂ)) (i j : W) :
    principalSpan d j = principalSpan d i ↔ j ∈ regularCell d i := by
  constructor
  · intro h
    have h₁ := (principalSpan_le_iff d i j).1 (le_of_eq h)
    have h₂ := (principalSpan_le_iff d j i).1 (le_of_eq h.symm)
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    apply le_antisymm
    · exact (principalSpan_le_iff d i j).2 h₁
    · exact (principalSpan_le_iff d j i).2 h₂

end BMSZ.Counting.Hecke
