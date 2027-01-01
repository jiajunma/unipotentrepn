import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePCover
import CombUnipotent.CountingProof.HOnePLabel
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Each principal span is attained on a label. -/
theorem principalSpan_mem_range [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) (i : W) :
    principalSpan d i ∈ Set.range (labelSpan d S) := by
  obtain ⟨l, hl⟩ := label_occurs_at d S i
  exact ⟨l, (labelSpan_eq_iff d S i l).mpr hl⟩

end BMSZ.Counting.Hecke
