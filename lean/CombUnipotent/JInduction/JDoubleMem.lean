import CombUnipotent.JInduction.JSupportProduct
import CombUnipotent.JInduction.JDoubleExpression
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A two-sided subspace containing the element contains every lift. -/
theorem rank_matrix_mem [Fintype G] [FiniteDimensional ℂ V] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (W : Submodule ℂ (MonoidAlgebra ℂ G)) (hL : ∀ a b : MonoidAlgebra ℂ G, b ∈ W → a * b ∈ W) (hR : ∀ a b : MonoidAlgebra ℂ G, a ∈ W → a * b ∈ W) (hw : c ∈ W) (B : Module.End ℂ (rankColumn P v).toSubmodule) : matrixLift (rankColumn P v).toRepresentation B ∈ W := by
  obtain ⟨F, hF⟩ := rank_matrix_expression P v ℓ hv hl c hc B
  rw [hF]
  apply W.sum_mem
  intro h hh
  exact hL _ _ (hR c _ hw)

end BMSZ.Counting.JInduction
