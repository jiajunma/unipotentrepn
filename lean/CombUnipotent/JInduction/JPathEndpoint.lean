import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathIff
import CombUnipotent.JInduction.JPathPath
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The two endpoints of a path have a nonzero sandwich in the representation. -/
theorem rank_path_sandwich [Finite G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ i, v i ≠ 0) (hf : ∀ i, f i ≠ 0) (hc : ∀ i x, P.asAlgebraHom (c i) x = f i x • v i) (E : I → I → Prop) (hE : ∀ i j, E i j → (∃ t : ℂ, v j = t • v i) ∨ (∃ t : ℂ, f j = t • f i)) (i j : I) (h : Relation.ReflTransGen E i j) : ∃ g : G, P.asAlgebraHom (c i * MonoidAlgebra.single g 1 * c j) ≠ 0 := by
  exact (rank_sandwich_iff P (v i) (f i) (hv i) (hf i) (c i) (hc i) (v j) (f j) (hv j) (hf j) (c j) (hc j)).mp (rank_path_constant P v f c hv hf hc E hE i j h)

end BMSZ.Counting.JInduction
