import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathIff
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Vanishing of the cross sandwiches implies pairwise distinct columns. -/
theorem rank_cross_distinct [Finite G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ i, v i ≠ 0) (hf : ∀ i, f i ≠ 0) (hc : ∀ i x, P.asAlgebraHom (c i) x = f i x • v i) (F : Finset I) (hzero : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ g : G, P.asAlgebraHom (c i * MonoidAlgebra.single g 1 * c j) = 0) : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → rankColumn P (v i) ≠ rankColumn P (v j) := by
  intro i hi j hj hij h
  obtain ⟨g, hg⟩ := (rank_sandwich_iff P (v i) (f i) (hv i) (hf i) (c i) (hc i)
    (v j) (f j) (hv j) (hf j) (c j) (hc j)).mp h
  exact hg (hzero i hi j hj hij g)

end BMSZ.Counting.JInduction
