import CombUnipotent.JInduction.JDoubleLower
import CombUnipotent.JInduction.JDoubleUpper
import CombUnipotent.JInduction.JDoubleKernel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A two-sided subspace concentrated on the column gives precisely its matrix block. -/
theorem rank_matrix_block [Fintype G] [FiniteDimensional ℂ V] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (W : Submodule ℂ (MonoidAlgebra ℂ G)) (hL : ∀ a b : MonoidAlgebra ℂ G, b ∈ W → a * b ∈ W) (hR : ∀ a b : MonoidAlgebra ℂ G, a ∈ W → a * b ∈ W) (hw : c ∈ W) (hr : ∀ a ∈ W, ∀ x, P.asAlgebraHom a x ∈ rankColumn P v) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ y, i y = y.val) (q : P.IntertwiningMap (rankColumn P v).toRepresentation) (hq : q.toLinearMap.comp i.toLinearMap = LinearMap.id) : Set.image P.asAlgebraHom (W : Set (MonoidAlgebra ℂ G)) = Set.range (fun B : Module.End ℂ (rankColumn P v).toSubmodule => i.toLinearMap.comp (B.comp q.toLinearMap)) ∧ (∀ a ∈ W, P.asAlgebraHom a = 0 ↔ (rankColumn P v).toRepresentation.asAlgebraHom a = 0) := by
  constructor
  · exact Set.Subset.antisymm
      (rank_matrix_upper P v W hr i hi q hq)
      (rank_matrix_lower P v ℓ hv hl c hc W hL hR hw i hi q hq)
  · intro a ha
    exact rank_matrix_kernel P v i hi q hq a (hr a ha)

end BMSZ.Counting.JInduction
