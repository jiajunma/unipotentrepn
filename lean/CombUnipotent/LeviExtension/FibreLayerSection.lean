import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.FibreLayerTransfer
import CombUnipotent.LeviExtension.FibreLayerAffine

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Read the actual affine layer using a basis of the completed global layer. -/
theorem fibre_section [Algebra S B] [IsScalarTower A R B] [Module.Flat R B] (hs : Function.Surjective (algebraMap A R)) (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N) (J : Ideal B) (hJ : J ≤ Ideal.map (algebraMap A B) (Module.annihilator A N)) (t : A) (I : Ideal A) (i : ℕ) (d : ℕ) (hb : Nonempty (Basis (Fin d) S (B ⊗[A] (Layer (QuotSMulTop t N) I i)))) :
    Nonempty (affine_layer_basis N (algebraMap A (B ⧸ J)) (algebraMap S (B ⧸ J)) (algebraMap A (B ⧸ J) t) (I.map (algebraMap A (B ⧸ J))) i d) := by
  obtain ⟨b⟩ := fibre_transfer (A := A) (R := R) (B := B) (N := N) (S := S) hs hk J hJ t I i d hb
  exact fibre_affine (A := A) (S := S) (B := B ⧸ J) (N := N) (algebraMap A (B ⧸ J) t) (I.map (algebraMap A (B ⧸ J))) i d ⟨b⟩

end BMSZ.Theory.LeviExtension.Effective
