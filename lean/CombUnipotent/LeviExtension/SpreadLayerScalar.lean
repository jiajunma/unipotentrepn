import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.ChartParameterKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- A scalar in the annihilator still kills after scalar extension. -/
theorem spread_scalar [Algebra A D] (a : A) (ha : a ∈ Module.annihilator A M) :
    algebraMap A D a ∈ Module.annihilator D (D ⊗[A] M) := by
  exact chart_parameter_kernel (A := A) (B := D) (M := M)
    (Ideal.mem_map_of_mem (algebraMap A D) ha)

end BMSZ.Theory.LeviExtension.Effective
