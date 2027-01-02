import CombUnipotent.JInduction.JOccPoint
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Every intertwiner into an annihilated target is zero. -/
theorem rank_column_map_zero [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (Q : Representation ℂ G W) (hz : Q.asAlgebraHom c = 0) (T : (rankColumn P v).toRepresentation.IntertwiningMap Q) : T = 0 := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  simpa using rank_column_map_point_zero P v ℓ hv hl c hc Q hz T y

end BMSZ.Counting.JInduction
