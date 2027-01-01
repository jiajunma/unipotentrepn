import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePIndex
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The kernel of the label map is the mutual comparison relation. -/
theorem labelSpan_ker_iff [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) (a b : L) :
    Setoid.ker (labelSpan d S) a b ↔ ConstituentOrder d (S.action a) (S.action b) ∧ ConstituentOrder d (S.action b) (S.action a) := by
  change labelSpan d S a = labelSpan d S b ↔ _
  constructor
  · intro h
    constructor
    · exact (labelSpan_le_iff d S a b).mp (le_of_eq h.symm)
    · exact (labelSpan_le_iff d S b a).mp (le_of_eq h)
  · rintro ⟨h₁, h₂⟩
    apply le_antisymm
    · exact (labelSpan_le_iff d S b a).mpr h₂
    · exact (labelSpan_le_iff d S a b).mpr h₁

end BMSZ.Counting.Hecke
