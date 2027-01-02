import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.JInduction.JIntegralGenerated
import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JRankIncludeNe
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {H G V W : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An actual nonzero inclusion of the translated integral column generates the specified ambient column. -/
theorem integral_column_inclusion (φ : H →* G) (P : Representation ℂ G V) (u : G) (v : V) (hw : (P u⁻¹ v) ≠ 0) : ∃ i : Representation.IntertwiningMap (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation (P.comp φ), (∀ x, i x = x.val) ∧ i ≠ 0 ∧ generated φ (rankColumn (P.comp φ) (P u⁻¹ v)).toRepresentation P i = (rankColumn P v) := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists (P.comp φ) (rankColumn (P.comp φ) (P u⁻¹ v))
  exact ⟨i, hi, rank_column_include_ne (P.comp φ) (P u⁻¹ v) hw i hi, integral_column_generated φ P u v i hi⟩

end BMSZ.Counting.JInduction
