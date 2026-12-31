import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.SpreadLayerScalar
import CombUnipotent.LeviExtension.SpreadLayerField

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- An annihilator over a domain vanishes if the generic dimension is positive. -/
theorem spread_domain [IsDomain A] (a : A) (ha : a ∈ Module.annihilator A M)
    (h : 0 < finrank (FractionRing A) ((FractionRing A) ⊗[A] M)) : a = 0 := by
  apply IsFractionRing.injective A (FractionRing A)
  simpa only [map_zero] using
    (spread_field (M := FractionRing A ⊗[A] M) (algebraMap A (FractionRing A) a)
      (spread_scalar (M := M) (D := FractionRing A) a ha) h)

end BMSZ.Theory.LeviExtension.Effective
