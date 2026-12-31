import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- Restricting to a submodule preserves the ambient annihilator. -/
theorem spread_part (P : Submodule A M) : Module.annihilator A M ≤ Module.annihilator A ↥P := by
  intro c hc
  refine Module.mem_annihilator.mpr (fun x => ?_)
  apply Subtype.ext
  exact Module.mem_annihilator.mp hc x.val

end BMSZ.Theory.LeviExtension.Effective
