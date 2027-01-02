import CombUnipotent.JInduction.JOccGenerator
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankMove
import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- An intertwiner into an annihilated representation vanishes pointwise. -/
theorem rank_column_map_point_zero [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (Q : Representation ℂ G W) (hz : Q.asAlgebraHom c = 0) (T : (rankColumn P v).toRepresentation.IntertwiningMap Q) (y : (rankColumn P v).toSubmodule) : T y = 0 := by
  let u : (rankColumn P v).toSubmodule := ⟨v, rank_column_self P v⟩
  obtain ⟨a, ha⟩ := rank_column_move P v u rfl y
  have h := central_column_intertwiner (rankColumn P v).toRepresentation Q T a u
  rw [ha, rank_column_map_generator_zero P v ℓ hv hl c hc Q hz T u rfl, map_zero] at h
  exact h.symm

end BMSZ.Counting.JInduction
