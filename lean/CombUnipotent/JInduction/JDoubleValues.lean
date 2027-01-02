import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JDoubleLabels
import CombUnipotent.JInduction.JDoubleSpan
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The strict part contributes zero on the entire representation. -/
theorem rank_path_span_values [Fintype G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ j, v j ≠ 0) (hf : ∀ j, f j ≠ 0) (hc : ∀ j x, P.asAlgebraHom (c j) x = f j x • v j) (E : I → I → Prop) (hE : ∀ j k, E j k → (∃ t : ℂ, v k = t • v j) ∨ (∃ t : ℂ, f k = t • f j)) (b : I) (hr : ∀ j, Relation.ReflTransGen E b j) (W : Submodule ℂ (MonoidAlgebra ℂ G)) (K : Submodule ℂ (MonoidAlgebra ℂ G)) (hw : W = Submodule.span ℂ (Set.range c) ⊔ K) (hk : ∀ a ∈ K, P.asAlgebraHom a = 0) (a : MonoidAlgebra ℂ G) (ha : a ∈ W) (x : V) : P.asAlgebraHom a x ∈ (rankColumn P (v b)) := by
  rw [hw] at ha
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add, hk a₂ ha₂, add_zero]
  exact rank_span_values P (rankColumn P (v b)) c
    (fun j y => rank_path_values P v f c hv hf hc E hE b hr j y) a₁ ha₁ x

end BMSZ.Counting.JInduction
