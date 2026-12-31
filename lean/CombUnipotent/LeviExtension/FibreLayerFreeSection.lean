import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.FibreLayerFree
import CombUnipotent.LeviExtension.FibreLayerSection

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Transfer finite freeness and rank through completion and passage to the Cartan quotient. -/
theorem fibre_free_section
    [Algebra S B] [IsScalarTower A R B] [Module.Flat R B]
    (hs : Function.Surjective (algebraMap A R))
    (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N)
    (J : Ideal B)
    (hJ : J ≤ Ideal.map (algebraMap A B) (Module.annihilator A N))
    (t : A) (I : Ideal A) (i : ℕ) (d : ℕ)
    [Nontrivial S]
    [Module.Free S (B ⊗[A] (Layer (QuotSMulTop t N) I i))]
    [Module.Finite S (B ⊗[A] (Layer (QuotSMulTop t N) I i))]
    (hd : finrank S (B ⊗[A] (Layer (QuotSMulTop t N) I i)) = d) :
    Nonempty (affine_layer_basis N (algebraMap A (B ⧸ J))
      (algebraMap S (B ⧸ J)) (algebraMap A (B ⧸ J) t)
      (I.map (algebraMap A (B ⧸ J))) i d) := by
  apply fibre_section (A := A) (R := R) (B := B) (N := N) (S := S) hs hk J hJ t I i d
  exact fibre_free (A := A) (B := B) (N := N) (S := S) t I i d hd

end BMSZ.Theory.LeviExtension.Effective
