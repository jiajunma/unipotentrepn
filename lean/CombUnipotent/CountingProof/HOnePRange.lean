import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePImage
import CombUnipotent.CountingProof.HOnePOnto
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Resolution labels parametrize precisely the actual principal spans. -/
theorem labelSpan_range [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ))
    (S : Resolution W L) :
    Set.range (labelSpan d S) = Set.range (principalSpan d) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact labelSpan_mem_range d S a
  · rintro ⟨i, rfl⟩
    exact principalSpan_mem_range d S i

end BMSZ.Counting.Hecke
