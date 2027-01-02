import CombUnipotent.JInduction.JOccImage
import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- An intertwiner into an annihilated representation kills the generator. -/
theorem rank_column_map_generator_zero [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (Q : Representation ℂ G W) (hz : Q.asAlgebraHom c = 0) (T : (rankColumn P v).toRepresentation.IntertwiningMap Q) (u : (rankColumn P v).toSubmodule) (hu : u.val = v) : T u = 0 := by
  obtain ⟨z, hzu⟩ := rank_column_hits_generator P v ℓ hv hl c hc u hu
  have h := (central_column_intertwiner (rankColumn P v).toRepresentation Q T c z).symm
  rw [hzu, hz] at h
  simpa using h

end BMSZ.Counting.JInduction
