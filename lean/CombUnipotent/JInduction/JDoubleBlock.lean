import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JDoubleSplit
import CombUnipotent.JInduction.JDoubleImage
import CombUnipotent.JInduction.JDoubleAnchor
import CombUnipotent.JInduction.JDoubleValues
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The first matrix block on the ambient space and its kernel along a family of paths. -/
theorem rank_path_block [FiniteDimensional ℂ V] [Fintype G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ j, v j ≠ 0) (hf : ∀ j, f j ≠ 0) (hc : ∀ j x, P.asAlgebraHom (c j) x = f j x • v j) (E : I → I → Prop) (hE : ∀ j k, E j k → (∃ t : ℂ, v k = t • v j) ∨ (∃ t : ℂ, f k = t • f j)) (b : I) (hr : ∀ j, Relation.ReflTransGen E b j) (W : Submodule ℂ (MonoidAlgebra ℂ G)) (K : Submodule ℂ (MonoidAlgebra ℂ G)) (hw : W = Submodule.span ℂ (Set.range c) ⊔ K) (hk : ∀ a ∈ K, P.asAlgebraHom a = 0) (hL : ∀ a b : MonoidAlgebra ℂ G, b ∈ W → a * b ∈ W) (hR : ∀ a b : MonoidAlgebra ℂ G, a ∈ W → a * b ∈ W) : ∃ i : (rankColumn P (v b)).toRepresentation.IntertwiningMap P, (∀ y, i y = y.val) ∧ (∃ q : P.IntertwiningMap (rankColumn P (v b)).toRepresentation, q.toLinearMap.comp i.toLinearMap = LinearMap.id ∧ Set.image P.asAlgebraHom (W : Set (MonoidAlgebra ℂ G)) = Set.range (fun B : Module.End ℂ (rankColumn P (v b)).toSubmodule => i.toLinearMap.comp (B.comp q.toLinearMap)) ∧ (∀ a ∈ W, P.asAlgebraHom a = 0 ↔ (rankColumn P (v b)).toRepresentation.asAlgebraHom a = 0)) := by
  obtain ⟨i, hi, q, hq⟩ := rank_matrix_split P (v b)
  refine ⟨i, hi, q, hq, ?_⟩
  exact rank_matrix_block P (v b) (f b) (hv b) (hf b) (c b) (hc b) W hL hR
    (rank_span_anchor c b W K hw)
    (fun a ha x => rank_path_span_values P v f c hv hf hc E hE b hr W K hw hk a ha x)
    i hi q hq

end BMSZ.Counting.JInduction
