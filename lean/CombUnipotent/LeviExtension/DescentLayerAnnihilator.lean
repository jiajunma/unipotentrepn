import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.ChartParameterKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Mapped annihilators suffice to impose every fixed equation. -/
theorem descent_annihilator (J : Ideal B) (hJ : J ≤ Ideal.map (algebraMap A B) (Module.annihilator A N)) :
    J ≤ Module.annihilator B (B ⊗[A] N) := by exact hJ.trans (chart_parameter_kernel (A := A) (B := B) (M := N))

end BMSZ.Theory.LeviExtension.Effective
