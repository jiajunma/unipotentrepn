import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.JDoubleInject
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The actual inclusion has an equivariant retraction. -/
theorem rank_matrix_split [Fintype G] (P : Representation ℂ G V) (v : V) : ∃ i : (rankColumn P v).toRepresentation.IntertwiningMap P, (∀ y, i y = y.val) ∧ ∃ q : P.IntertwiningMap (rankColumn P v).toRepresentation, q.toLinearMap.comp i.toLinearMap = LinearMap.id := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (rankColumn P v)
  obtain ⟨q, hq⟩ := retract i (rank_inclusion_injective P v i hi)
  refine ⟨i, hi, q, ?_⟩
  apply LinearMap.ext
  intro x
  change q (i x) = x
  exact hq x

end BMSZ.Counting.JInduction
