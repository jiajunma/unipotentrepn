import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The retraction is a left inverse pointwise. -/
theorem rank_matrix_left_inverse (P : Representation ℂ G V) (v : V) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (q : P.IntertwiningMap (rankColumn P v).toRepresentation) (hq : q.toLinearMap.comp i.toLinearMap = LinearMap.id) (z : (rankColumn P v).toSubmodule) : q (i z) = z := by
  have h := DFunLike.congr_fun hq z
  change q.toLinearMap (i.toLinearMap z) = z at h
  exact h

end BMSZ.Counting.JInduction
