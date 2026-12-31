import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerComponent
import CombUnipotent.LeviExtension.OrbitLayerSpecial

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- A component basis after scalar extension gives a completed special layer basis. -/
theorem section_open [Algebra A B] [Algebra S B] [Module A M] (t : A) (I : Ideal A) (i : ℕ)
    [Algebra A D] [Algebra D (B ⧸ (I.map (algebraMap A B)))]
    [IsScalarTower A D (B ⧸ (I.map (algebraMap A B)))]
    (hc : Function.Bijective (algebraMap S (B ⧸ (I.map (algebraMap A B)))))
    (d : ℕ)
    (hb : Nonempty (Basis (Fin d) (B ⧸ (I.map (algebraMap A B)))
      ((B ⧸ (I.map (algebraMap A B))) ⊗[D] (D ⊗[A] (Layer (QuotSMulTop t M) I i))))) :
    Nonempty (Basis (Fin d) S (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  have hcomp := section_component (M := Layer (QuotSMulTop t M) I i)
    (A := A) (D := D) (C := (B ⧸ (I.map (algebraMap A B)))) d hb
  exact section_special (A := A) (S := S) (B := B) (M := M) t I i hc d hcomp

end BMSZ.Theory.LeviExtension.Effective
