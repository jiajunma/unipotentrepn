import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.ChartParameterKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- The mapped ideal annihilates the tensor of each global special layer. -/
theorem section_annihilator [Algebra A B] [Module A M] (t : A) (I : Ideal A) (i : ℕ) :
    I.map (algebraMap A B) ≤
      Module.annihilator B (B ⊗[A] (Layer (QuotSMulTop t M) I i)) := by
  exact (Ideal.map_mono (layer_killed (QuotSMulTop t M) I i)).trans
    (chart_parameter_kernel (A := A) (B := B)
      (M := Layer (QuotSMulTop t M) I i))

end BMSZ.Theory.LeviExtension.Effective
