import CombUnipotent.JInduction.JDoubleFactor
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The whole action lies in the copy when its values do. -/
theorem rank_matrix_upper (P : Representation ℂ G V) (v : V) (W : Submodule ℂ (MonoidAlgebra ℂ G)) (hr : ∀ a ∈ W, ∀ x, P.asAlgebraHom a x ∈ rankColumn P v) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ y, i y = y.val) (q : P.IntertwiningMap (rankColumn P v).toRepresentation) (hq : q.toLinearMap.comp i.toLinearMap = LinearMap.id) : Set.image P.asAlgebraHom (W : Set (MonoidAlgebra ℂ G)) ⊆ Set.range (fun B : Module.End ℂ (rankColumn P v).toSubmodule => i.toLinearMap.comp (B.comp q.toLinearMap)) := by
  rintro y ⟨a, ha, rfl⟩
  refine ⟨(rankColumn P v).toRepresentation.asAlgebraHom a, ?_⟩
  exact (rank_matrix_factor P v i hi q hq a (hr a ha)).symm

end BMSZ.Counting.JInduction
