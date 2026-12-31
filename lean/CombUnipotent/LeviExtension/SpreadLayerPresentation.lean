import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.SpreadLayerFinite

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- The component restrictions are finitely presented. -/
theorem spread_presentation [IsDomain D] [Algebra A D] [IsNoetherianRing A]
    [IsNoetherianRing D] [Module.Finite A M] (t : A) (I : Ideal A) (i : ℕ) :
    Module.FinitePresentation D (D ⊗[A] (Layer (QuotSMulTop t M) I i)) := by
  letI : Module.Finite A (Layer (QuotSMulTop t M) I i) :=
    spread_finite (M := M) t I i
  exact Module.finitePresentation_of_finite D (D ⊗[A] (Layer (QuotSMulTop t M) I i))

end BMSZ.Theory.LeviExtension.Effective
