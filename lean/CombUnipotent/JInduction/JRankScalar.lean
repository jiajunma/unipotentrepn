import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankGenerator
import CombUnipotent.JInduction.JRankMove
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Every equivariant map into the ambient space is scalar on the whole column space. -/
theorem rank_column_scalar [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (L : (rankColumn P v).toRepresentation.IntertwiningMap P) : ∃ t : ℂ, ∀ z, L z = t • z.val := by
  let u : (rankColumn P v).toSubmodule := ⟨v, rank_column_self P v⟩
  have hu : u.val = v := rfl
  obtain ⟨t, ht⟩ := rank_column_generator P v ℓ hv hl c hc L u hu
  refine ⟨t, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := rank_column_move P v u hu z
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (rankColumn P v)
  have hiu : i u = v := (hi u).trans hu
  calc
    L z = L ((rankColumn P v).toRepresentation.asAlgebraHom a u) := by rw [ha]
    _ = P.asAlgebraHom a (L u) :=
      (central_column_intertwiner (rankColumn P v).toRepresentation P L a u).symm
    _ = t • P.asAlgebraHom a v := by rw [ht, map_smul]
    _ = t • P.asAlgebraHom a (i u) := by rw [hiu]
    _ = t • i ((rankColumn P v).toRepresentation.asAlgebraHom a u) := by
      exact congrArg (fun w : V => t • w)
        (central_column_intertwiner (rankColumn P v).toRepresentation P i a u)
    _ = t • i z := by rw [ha]
    _ = t • z.val := by rw [hi z]

end BMSZ.Counting.JInduction
