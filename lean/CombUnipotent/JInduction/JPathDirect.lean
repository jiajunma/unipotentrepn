import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathRead
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A finite sum in pairwise distinct column spaces vanishes only term by term. -/
theorem rank_columns_direct [Finite G] (P : Representation ℂ G V) (v : I → V) (f : I → V →ₗ[ℂ] ℂ) (c : I → MonoidAlgebra ℂ G) (hv : ∀ i, v i ≠ 0) (hf : ∀ i, f i ≠ 0) (hc : ∀ i x, P.asAlgebraHom (c i) x = f i x • v i) (F : Finset I) (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → rankColumn P (v i) ≠ rankColumn P (v j)) (x : I → V) (hx : ∀ i ∈ F, x i ∈ rankColumn P (v i)) (hz : ∑ i ∈ F, x i = 0) : ∀ k ∈ F, x k = 0 := by
  intro k hk
  obtain ⟨R, hR, eR⟩ := subrep_projection_exists P (rankColumn P (v k))
  have h := (rank_read_summand P v f c hv hf hc F hsep x hx k hk R hR eR).symm
  rw [hz, map_zero] at h
  exact h

end BMSZ.Counting.JInduction
