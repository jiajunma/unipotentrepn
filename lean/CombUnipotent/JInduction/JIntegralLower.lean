import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JOccMap
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {H G V W : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A nonzero rank-one element excludes the same column in every module on which the element vanishes. -/
theorem integral_rank_lower [Finite H] (A : Representation ℂ H V) (v : V) (f : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (a : MonoidAlgebra ℂ H) (hr : ∀ x, A.asAlgebraHom a x = f x • v) (Q : Representation ℂ H W) (hz : Q.asAlgebraHom a = 0) : finrank ℂ ((rankColumn A v).toRepresentation.IntertwiningMap Q) = 0 := by
  letI : Subsingleton ((rankColumn A v).toRepresentation.IntertwiningMap Q) :=
    ⟨fun L M =>
      (rank_column_map_zero A v f hv hf a hr Q hz L).trans
        (rank_column_map_zero A v f hv hf a hr Q hz M).symm⟩
  exact Module.finrank_eq_zero_of_subsingleton ℂ _

end BMSZ.Counting.JInduction
