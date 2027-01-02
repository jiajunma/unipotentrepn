import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JPathMember
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Relation
open scoped Classical MonoidAlgebra
variable {H G V I : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V]

/-- A nonzero scalar translate of the generator spans the same rank column. -/
theorem integral_orbit_column [Finite H] (P : Representation ℂ H V) (v : V) (f : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (a : MonoidAlgebra ℂ H) (hc : ∀ x, P.asAlgebraHom a x = f x • v) (w : V) (hw : w ≠ 0) (ht : ∃ h : H, ∃ t : ℂ, w = t • P h v) :
    rankColumn P v = rankColumn P w := by
  refine rank_column_eq_of_mem P v f hv hf a hc w hw ?_
  rcases ht with ⟨h, t, htw⟩
  rw [htw]
  exact (rankColumn P v).toSubmodule.smul_mem t
    ((rankColumn P v).apply_mem_toSubmodule h (rank_column_self P v))

end BMSZ.Counting.JInduction
