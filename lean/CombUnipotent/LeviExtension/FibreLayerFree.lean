import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Use a finite free completed layer and its actual rank over the orbit coordinates. -/
theorem fibre_free [Algebra S B] (t : A) (I : Ideal A) (i : ℕ) (d : ℕ)
    [Module.Free S (B ⊗[A] (Layer (QuotSMulTop t N) I i))]
    [Module.Finite S (B ⊗[A] (Layer (QuotSMulTop t N) I i))]
    (hd : finrank S (B ⊗[A] (Layer (QuotSMulTop t N) I i)) = d)
    [Nontrivial S] :
    Nonempty (Basis (Fin d) S (B ⊗[A] (Layer (QuotSMulTop t N) I i))) := by
  subst d
  exact ⟨Module.finBasis S _⟩

end BMSZ.Theory.LeviExtension.Effective
