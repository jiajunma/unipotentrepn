import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The action on the subrepresentation agrees with the ambient action. -/
theorem rank_column_inclusion (P : Representation ℂ G V) (S : Subrepresentation P) (a : MonoidAlgebra ℂ G) (y : S.toSubmodule) : (S.toRepresentation.asAlgebraHom a y).val = P.asAlgebraHom a y.val := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P S
  have h := central_column_intertwiner S.toRepresentation P i a y
  rw [hi y, hi (S.toRepresentation.asAlgebraHom a y)] at h
  exact h.symm

end BMSZ.Counting.JInduction
