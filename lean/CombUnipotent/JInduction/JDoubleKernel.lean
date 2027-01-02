import CombUnipotent.JInduction.JRankInclusion
import CombUnipotent.JInduction.JDoubleFactor
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Restriction has the same kernel as the full action on these elements. -/
theorem rank_matrix_kernel (P : Representation ℂ G V) (v : V) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ y, i y = y.val) (q : P.IntertwiningMap (rankColumn P v).toRepresentation) (hq : q.toLinearMap.comp i.toLinearMap = LinearMap.id) (a : MonoidAlgebra ℂ G) (ha : ∀ x, P.asAlgebraHom a x ∈ rankColumn P v) : P.asAlgebraHom a = 0 ↔ (rankColumn P v).toRepresentation.asAlgebraHom a = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rw [rank_column_inclusion P (rankColumn P v) a y, h]
    simp
  · intro h
    rw [rank_matrix_factor P v i hi q hq a ha, h]
    simp

end BMSZ.Counting.JInduction
