import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The half commutator is jointly continuous in both entries. -/
theorem radical_power_correction_continuous (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) :
    Continuous (fun xy : X × X => radicalCorrection X Z hp xy.1 xy.2) := by
  have h₁ : Continuous (fun xy : X × X => (xy.1.val : Matrix κ κ ℂ)) :=
    continuous_subtypeVal.comp continuous_fst
  have h₂ : Continuous (fun xy : X × X => (xy.2.val : Matrix κ κ ℂ)) :=
    continuous_subtypeVal.comp continuous_snd
  refine Continuous.subtype_mk
    (f := fun xy : X × X => radicalBracket xy.1.val xy.2.val) ?_
    (fun xy => hp xy.1 xy.2)
  change Continuous (fun xy : X × X =>
    (2 : ℝ)⁻¹ • (xy.1.val * xy.2.val - xy.2.val * xy.1.val))
  exact ((h₁.matrix_mul h₂).sub (h₂.matrix_mul h₁)).const_smul ((2 : ℝ)⁻¹)

end BMSZ.Theory.LeviExtension
