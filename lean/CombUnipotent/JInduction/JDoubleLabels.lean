import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathPath
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Every selected rank operator takes values in the common copy. -/
theorem rank_path_values [Fintype G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ j, v j ≠ 0) (hf : ∀ j, f j ≠ 0) (hc : ∀ j x, P.asAlgebraHom (c j) x = f j x • v j) (E : I → I → Prop) (hE : ∀ j k, E j k → (∃ t : ℂ, v k = t • v j) ∨ (∃ t : ℂ, f k = t • f j)) (b : I) (hr : ∀ j, Relation.ReflTransGen E b j) (j : I) (x : V) :
    P.asAlgebraHom (c j) x ∈ (rankColumn P (v b)) := by
  rw [rank_path_constant P v f c hv hf hc E hE b j (hr j)]
  rw [hc j x]
  exact (rankColumn P (v j)).toSubmodule.smul_mem _ (rank_column_self P (v j))

end BMSZ.Counting.JInduction
