import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JIntegralInside
import CombUnipotent.JInduction.JGenerateLeast
import CombUnipotent.JInduction.JGenerateMem
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankLe
import CombUnipotent.JInduction.JRankModel

local notation "Subrepresentation.apply_mem" => Subrepresentation.apply_mem_toSubmodule

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {H G V W : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The actual integral inclusion generates exactly the ambient column. -/
theorem integral_column_generated (φ : H →* G) (P : Representation ℂ G V) (u : G) (v : V) (i : Representation.IntertwiningMap (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation (P.comp φ)) (hi : ∀ x, i x = x.val) : generated φ (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation P i = (rankColumn P v) := by
  apply le_antisymm
  · apply generated_le φ (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation P i
      (rankColumn P v)
    intro x
    rw [hi x]
    exact integral_column_inside φ P u v x.val x.property
  · apply rank_column_le P v
    let x : (rankColumn (P.comp φ) (P u⁻¹ v)).toSubmodule :=
      ⟨P u⁻¹ v, rank_column_self (P.comp φ) (P u⁻¹ v)⟩
    have hmem := generated_mem φ
      (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation P i x
    rw [hi x] at hmem
    change P u⁻¹ v ∈
      (generated φ (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation P i).toSubmodule at hmem
    have hstab :
        P u (P u⁻¹ v) ∈
          (generated φ (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation P i).toSubmodule := by
      exact Subrepresentation.apply_mem
        (generated φ (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation P i) u hmem
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at hstab
    change v ∈
      (generated φ (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation P i).toSubmodule
    exact hstab

end BMSZ.Counting.JInduction
