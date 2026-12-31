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

/-- A retraction on the completed chart detects scalars in the reduced ideal. -/
theorem section_scalar [Algebra S B] (K : Ideal B) (ρ : B →+* S)
    (hl : Function.LeftInverse ρ (algebraMap S B)) (hk : K ≤ RingHom.ker ρ) :
    ∀ s : S, algebraMap S B s ∈ K → s = 0 := by
  intro s hs
  have h : ρ (algebraMap S B s) = 0 := by simpa using hk hs
  exact (hl s).symm.trans h

end BMSZ.Theory.LeviExtension.Effective
