import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerReduced
import CombUnipotent.LeviExtension.OrbitLayerAnnihilator

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- Recover the basis of the completed global layer from its reduced chart. -/
theorem section_special [Algebra A B] [Algebra S B] [Module A M]
    (t : A) (I : Ideal A) (i : ℕ)
    (hc : Function.Bijective (algebraMap S (B ⧸ (I.map (algebraMap A B)))))
    (d : ℕ)
    (hb : Nonempty (Basis (Fin d) (B ⧸ (I.map (algebraMap A B)))
      ((B ⧸ (I.map (algebraMap A B))) ⊗[A] (Layer (QuotSMulTop t M) I i)))) :
    Nonempty (Basis (Fin d) S (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  exact section_reduced (A := A) (B := B) (S := S) (M := Layer (QuotSMulTop t M) I i) (I.map (algebraMap A B)) (section_annihilator (B := B) (M := M) t I i) hc d hb

end BMSZ.Theory.LeviExtension.Effective
