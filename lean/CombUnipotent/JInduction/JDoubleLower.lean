import CombUnipotent.JInduction.JDoubleMem
import CombUnipotent.JInduction.JDoubleCopy
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Every matrix on the copy is in the image of the given subspace. -/
theorem rank_matrix_lower [Fintype G] [FiniteDimensional ℂ V]
    (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0)
    (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v)
    (W : Submodule ℂ (MonoidAlgebra ℂ G))
    (hL : ∀ a b : MonoidAlgebra ℂ G, b ∈ W → a * b ∈ W)
    (hR : ∀ a b : MonoidAlgebra ℂ G, a ∈ W → a * b ∈ W) (hw : c ∈ W)
    (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ y, i y = y.val)
    (q : P.IntertwiningMap (rankColumn P v).toRepresentation)
    (hq : q.toLinearMap.comp i.toLinearMap = LinearMap.id) :
    Set.range (fun B : Module.End ℂ (rankColumn P v).toSubmodule =>
      i.toLinearMap.comp (B.comp q.toLinearMap)) ⊆
      Set.image P.asAlgebraHom (W : Set (MonoidAlgebra ℂ G)) := by
  rintro _ ⟨B, rfl⟩
  exact ⟨matrixLift (rankColumn P v).toRepresentation B,
    rank_matrix_mem P v ℓ hv hl c hc W hL hR hw B,
    rank_matrix_copy P v ℓ hv hl c hc i hi q hq B⟩

end BMSZ.Counting.JInduction
