import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- Trivial intersection of scalars with the reduced ideal gives injectivity. -/
theorem section_injective [Algebra S B] (K : Ideal B) (hf : ∀ s : S, algebraMap S B s ∈ K → s = 0) :
    Function.Injective (algebraMap S (B ⧸ K)) := by
  intro s t hst
  apply sub_eq_zero.mp
  apply hf (s - t)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change algebraMap S (B ⧸ K) (s - t) = 0
  rw [map_sub, hst, sub_self]

end BMSZ.Theory.LeviExtension.Effective
