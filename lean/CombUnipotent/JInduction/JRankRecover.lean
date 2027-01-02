import CombUnipotent.JInduction.JRankInvariant
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A detected vector puts the generating column in the invariant space. -/
theorem rank_column_recover (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (S : Subrepresentation P) (x : V) (hx : x ∈ S) (he : ℓ x ≠ 0) : v ∈ S := by
  have h := rank_column_invariant P S c x hx
  rw [hc] at h
  have h' := S.toSubmodule.smul_mem (ℓ x)⁻¹ h
  rwa [inv_smul_smul₀ he] at h'

end BMSZ.Counting.JInduction
