import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- The power quotient is finite over the polynomial ring. -/
theorem spread_finite [IsNoetherianRing A] [Module.Finite A M] (t : A) (I : Ideal A) (i : ℕ) :
    Module.Finite A (Layer (QuotSMulTop t M) I i) := by
  unfold Layer QuotSMulTop
  infer_instance

end BMSZ.Theory.LeviExtension.Effective
