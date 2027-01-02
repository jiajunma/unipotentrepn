import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathDirect
import CombUnipotent.JInduction.JPathCross
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Vanishing of all cross sandwiches gives a direct sum. -/
theorem rank_cross_direct [Finite G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ i, v i ≠ 0) (hf : ∀ i, f i ≠ 0) (hc : ∀ i x, P.asAlgebraHom (c i) x = f i x • v i) (F : Finset I) (hzero : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ g : G, P.asAlgebraHom (c i * MonoidAlgebra.single g 1 * c j) = 0) (x : I → V) (hx : ∀ i ∈ F, x i ∈ rankColumn P (v i)) (hz : ∑ i ∈ F, x i = 0) : ∀ k ∈ F, x k = 0 := by
  exact rank_columns_direct P v f c hv hf hc F
    (rank_cross_distinct P v f c hv hf hc F hzero) x hx hz

end BMSZ.Counting.JInduction
