import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerOpen

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- Pass a finite family of component bases to the actual completed global layers. -/
theorem section_family [Algebra A B] [Algebra S B] [Module A M] (t : A) (I : Ideal A) [Algebra A D] [Algebra D (B ⧸ (I.map (algebraMap A B)))] [IsScalarTower A D (B ⧸ (I.map (algebraMap A B)))] (hc : Function.Bijective (algebraMap S (B ⧸ (I.map (algebraMap A B))))) (n : ℕ) (d : ℕ → ℕ) (hb : ∀ i < n, Nonempty (Basis (Fin (d i)) (B ⧸ (I.map (algebraMap A B))) ((B ⧸ (I.map (algebraMap A B))) ⊗[D] (D ⊗[A] (Layer (QuotSMulTop t M) I i))))) :
    ∀ i < n, Nonempty (Basis (Fin (d i)) S (B ⊗[A] (Layer (QuotSMulTop t M) I i))) := by
  intro i hi
  exact section_open (A := A) (D := D) (B := B) (S := S) (M := M) t I i hc (d i) (hb i hi)

end BMSZ.Theory.LeviExtension.Effective
