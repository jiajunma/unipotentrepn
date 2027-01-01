import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePWitness
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Each label is represented by a principal span. -/
theorem labelSpan_mem_range [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) (a : L) :
    labelSpan d S a ∈ Set.range (principalSpan d) := by
  letI := S.simple a
  obtain ⟨i, _, hi⟩ := rightSpan_witness d (S.action a)
  exact ⟨i, hi.symm⟩

end BMSZ.Counting.Hecke
