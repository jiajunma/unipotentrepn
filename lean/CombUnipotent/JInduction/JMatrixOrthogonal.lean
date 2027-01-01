import CombUnipotent.JInduction.JMatrixIntertwiner
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The rectangular sum vanishes on inequivalent simple types. -/
theorem rectangularSum_inequivalent [Fintype H] (S : Representation ℂ H U) (P : Representation ℂ H V) (hS : S.IsIrreducible) (hP : P.IsIrreducible) (hn : ¬ Nonempty (Representation.Equiv S P)) (B : U →ₗ[ℂ] V) : rectangularSum S P B = 0 := by
  letI := hS
  letI := hP
  obtain ⟨F, hF⟩ := rectangularSum_intertwiner S P B
  rw [← hF]
  rcases Representation.IsIrreducible.bijective_or_eq_zero F with hb | hzero
  · exact (hn ⟨F.ofBijective hb⟩).elim
  · rw [hzero]
    rfl

end BMSZ.Counting.JInduction
