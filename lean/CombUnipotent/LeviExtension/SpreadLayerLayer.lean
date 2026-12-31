import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.SpreadLayerPart
import CombUnipotent.LeviExtension.SpreadLayerQuotient

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- The ambient annihilator kills every power subquotient. -/
theorem spread_layer (I : Ideal A) (i : ℕ) :
    Module.annihilator A M ≤ Module.annihilator A (Layer M I i) := by
  exact (spread_part (M := M) (power M I i)).trans
    (spread_quotient (multiple (power M I i) I))

end BMSZ.Theory.LeviExtension.Effective
