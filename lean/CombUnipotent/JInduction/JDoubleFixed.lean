import CombUnipotent.JInduction.JDoubleLeft
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The split projection fixes every member of the actual column. -/
theorem rank_matrix_fixed (P : Representation ℂ G V) (v : V) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ y, i y = y.val) (q : P.IntertwiningMap (rankColumn P v).toRepresentation) (hq : q.toLinearMap.comp i.toLinearMap = LinearMap.id) (x : V) (hx : x ∈ rankColumn P v) : i (q x) = x := by
  let z : (rankColumn P v).toSubmodule := ⟨x, hx⟩
  have e : i z = x := hi z
  have h := congrArg (fun y => i y) (rank_matrix_left_inverse P v i q hq z)
  rw [e] at h
  exact h

end BMSZ.Counting.JInduction
