import CombUnipotent.JInduction.JRankInclusion
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The right translate acts on the column by the translated row. -/
theorem rank_right_translate (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ)
    (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (h : G)
    (z : (rankColumn P v).toSubmodule) :
    ((rankColumn P v).toRepresentation.asAlgebraHom (c * MonoidAlgebra.single h 1) z).val =
      ℓ (P h z.val) • v := by
  rw [rank_column_inclusion P (rankColumn P v) _ z, map_mul, Module.End.mul_apply,
    Representation.asAlgebraHom_single_one, hc]

end BMSZ.Counting.JInduction
