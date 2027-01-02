import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathEdge
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The column subrepresentation is constant on every finite path of these steps. -/
theorem rank_path_constant [Finite G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ i, v i ≠ 0) (hf : ∀ i, f i ≠ 0) (hc : ∀ i x, P.asAlgebraHom (c i) x = f i x • v i) (E : I → I → Prop) (hE : ∀ i j, E i j → (∃ t : ℂ, v j = t • v i) ∨ (∃ t : ℂ, f j = t • f i)) (i j : I) (h : Relation.ReflTransGen E i j) : rankColumn P (v i) = rankColumn P (v j) := by
  induction h with
  | refl => rfl
  | tail hpath hedge ih =>
      exact ih.trans (rank_edge_constant P (v _) (f _) (hv _) (hf _) (c _) (hc _)
        (v _) (f _) (hv _) (hf _) (c _) (hc _) (hE _ _ hedge))

end BMSZ.Counting.JInduction
