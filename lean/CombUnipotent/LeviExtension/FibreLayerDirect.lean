import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerCartan
import CombUnipotent.LeviExtension.FibreLayerFixedIdeal
import CombUnipotent.LeviExtension.FibreLayerFixedTime

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Compare the original tensor and actual fixed layer with direct scalar maps. -/
theorem fibre_direct [IsScalarTower A R B] [Module.Flat R B]
    (hs : Function.Surjective (algebraMap A R))
    (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N)
    (J : Ideal B)
    (hJ : J ≤ Ideal.map (algebraMap A B) (Module.annihilator A N))
    (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((B ⊗[A] (Layer (QuotSMulTop t N) I i)) ≃ₗ[B]
      (Layer (QuotSMulTop (algebraMap A (B ⧸ J) t) ((B ⧸ J) ⊗[A] N))
        (I.map (algebraMap A (B ⧸ J))) i)) := by
  have h := descent_cartan (A := A) (R := R) (B := B) (N := N) hs hk J hJ t I i
  rw [fibre_fixed_ideal J I, fibre_fixed_time J t] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
