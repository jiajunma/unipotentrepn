import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Values in a fixed invariant subspace persist on the linear span. -/
theorem rank_span_values (P : Representation ℂ G V) (S : Subrepresentation P) (c : I → MonoidAlgebra ℂ G) (h : ∀ j x, P.asAlgebraHom (c j) x ∈ S) (a : MonoidAlgebra ℂ G) (ha : a ∈ Submodule.span ℂ (Set.range c)) (x : V) : P.asAlgebraHom a x ∈ S := by
  induction ha using Submodule.span_induction with
  | mem b hb =>
      obtain ⟨j, rfl⟩ := hb
      exact h j x
  | zero =>
      rw [map_zero]
      change (0 : V) ∈ S.toSubmodule
      exact S.toSubmodule.zero_mem
  | add b₁ b₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      change P.asAlgebraHom b₁ x + P.asAlgebraHom b₂ x ∈ S.toSubmodule
      exact S.toSubmodule.add_mem ih₁ ih₂
  | smul r b _ ih =>
      rw [map_smul]
      change r • P.asAlgebraHom b x ∈ S.toSubmodule
      exact S.toSubmodule.smul_mem r ih

end BMSZ.Counting.JInduction
