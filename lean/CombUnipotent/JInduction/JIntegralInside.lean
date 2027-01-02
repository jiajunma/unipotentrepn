import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JRankMem
import CombUnipotent.JInduction.JRankInvariant
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JIntegralRestrict
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {H G V W : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The translated integral column lies inside the original ambient column. -/
theorem integral_column_inside (φ : H →* G) (P : Representation ℂ G V) (u : G) (v : V) (x : V) (hx : x ∈ (rankColumn (P.comp φ) (P u⁻¹ v))) : x ∈ (rankColumn P v) := by
  obtain ⟨a, ha⟩ := (rank_column_mem (P.comp φ) (P u⁻¹ v) x).mp hx
  rw [← ha, ← integral_push_action φ P a]
  apply rank_column_invariant P (rankColumn P v) _ (P u⁻¹ v)
  exact (rankColumn P v).apply_mem_toSubmodule u⁻¹ (rank_column_self P v)

end BMSZ.Counting.JInduction
