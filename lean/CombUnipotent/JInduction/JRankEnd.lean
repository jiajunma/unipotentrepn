import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JRankScalar
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Every equivariant endomorphism of this subspace is scalar. -/
theorem rank_column_end [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (T : (rankColumn P v).toRepresentation.IntertwiningMap (rankColumn P v).toRepresentation) : ∃ t : ℂ, ∀ z, T z = t • z := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (rankColumn P v)
  obtain ⟨t, ht⟩ := rank_column_scalar P v ℓ hv hl c hc (i.comp T)
  refine ⟨t, fun z => ?_⟩
  apply Subtype.ext
  change (T z).val = t • z.val
  rw [← hi (T z)]
  have h := ht z
  change i (T z) = t • z.val at h
  exact h

end BMSZ.Counting.JInduction
