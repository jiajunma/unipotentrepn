import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.SpreadLayerQuotient
import CombUnipotent.LeviExtension.SpreadLayerLayer

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- The translated image equations annihilate every global special layer. -/
theorem spread_special (t : A) (I : Ideal A) (i : ℕ) (H : Ideal A)
    (hk : H ≤ Module.annihilator A M) :
    H ≤ Module.annihilator A (Layer (QuotSMulTop t M) I i) := by
  exact hk.trans ((spread_quotient (M := M) (t • (⊤ : Submodule A M))).trans
    (spread_layer (M := QuotSMulTop t M) I i))

end BMSZ.Theory.LeviExtension.Effective
