import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JDoubleFixed
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- An action taking values in the column factors through its restriction. -/
theorem rank_matrix_factor (P : Representation ℂ G V) (v : V) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ y, i y = y.val) (q : P.IntertwiningMap (rankColumn P v).toRepresentation) (hq : q.toLinearMap.comp i.toLinearMap = LinearMap.id) (a : MonoidAlgebra ℂ G) (ha : ∀ x, P.asAlgebraHom a x ∈ rankColumn P v) : P.asAlgebraHom a = i.toLinearMap.comp (((rankColumn P v).toRepresentation.asAlgebraHom a).comp q.toLinearMap) := by
  apply LinearMap.ext
  intro x
  change P.asAlgebraHom a x =
    i (((rankColumn P v).toRepresentation.asAlgebraHom a) (q x))
  first
  | rw [central_column_intertwiner P (rankColumn P v).toRepresentation q a x]
    exact (rank_matrix_fixed P v i hi q hq _ (ha x)).symm
  | rw [← central_column_intertwiner P (rankColumn P v).toRepresentation q a x]
    exact (rank_matrix_fixed P v i hi q hq _ (ha x)).symm

end BMSZ.Counting.JInduction
