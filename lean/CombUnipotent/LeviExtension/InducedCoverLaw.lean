import CombUnipotent.LeviExtension.InducedCoverCorrection
import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

attribute [local irreducible] BMSZ.Theory.LeviExtension.radicalCorrection

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The full product in the real coordinates is jointly continuous. -/
theorem radical_power_law_continuous (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) : Continuous (fun z : (X × Z) × (X × Z) => (z.1.1 + z.2.1, z.1.2 + radicalCorrection X Z hp z.1.1 z.2.1 + z.2.2)) := by
  have hX1 : Continuous (fun z : (X × Z) × (X × Z) => z.1.1) :=
    continuous_fst.fst
  have hX2 : Continuous (fun z : (X × Z) × (X × Z) => z.2.1) :=
    continuous_snd.fst
  have hZ1 : Continuous (fun z : (X × Z) × (X × Z) => z.1.2) :=
    continuous_fst.snd
  have hZ2 : Continuous (fun z : (X × Z) × (X × Z) => z.2.2) :=
    continuous_snd.snd
  have hcorr : Continuous (fun z : (X × Z) × (X × Z) =>
      radicalCorrection X Z hp z.1.1 z.2.1) :=
    (radical_power_correction_continuous X Z hp).comp (hX1.prodMk hX2)
  exact (hX1.add hX2).prodMk ((hZ1.add hcorr).add hZ2)

end BMSZ.Theory.LeviExtension
