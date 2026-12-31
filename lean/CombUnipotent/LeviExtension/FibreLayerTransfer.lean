import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.FibreLayerDirect

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Transfer a completed global layer basis through the fixed equations. -/
theorem fibre_transfer [Algebra S B] [IsScalarTower A R B] [Module.Flat R B]
    (hs : Function.Surjective (algebraMap A R))
    (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N)
    (J : Ideal B)
    (hJ : J ≤ Ideal.map (algebraMap A B) (Module.annihilator A N))
    (t : A) (I : Ideal A) (i : ℕ) (d : ℕ)
    (hb : Nonempty (Basis (Fin d) S (B ⊗[A] (Layer (QuotSMulTop t N) I i)))) :
    Nonempty (Basis (Fin d) S
      (Layer (QuotSMulTop (algebraMap A (B ⧸ J) t) ((B ⧸ J) ⊗[A] N))
        (I.map (algebraMap A (B ⧸ J))) i)) := by
  obtain ⟨e⟩ := fibre_direct (A := A) (R := R) (B := B) (N := N) hs hk J hJ t I i
  obtain ⟨b⟩ := hb
  exact ⟨b.map (e.restrictScalars S)⟩

end BMSZ.Theory.LeviExtension.Effective
