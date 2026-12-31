import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.FibreLayerFreeSection

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Recover the rank of an affine layer through the finite free completed layer. -/
theorem fibre_rank [Algebra S B] [IsScalarTower A R B] [Module.Flat R B] [Nontrivial S] (hs : Function.Surjective (algebraMap A R)) (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N) (J : Ideal B) (hJ : J ≤ Ideal.map (algebraMap A B) (Module.annihilator A N)) (t : A) (I : Ideal A) (n : ℕ) (d : ℕ → ℕ) (hf : ∀ i < n, Module.Free S (B ⊗[A] (Layer (QuotSMulTop t N) I i))) (hg : ∀ i < n, Module.Finite S (B ⊗[A] (Layer (QuotSMulTop t N) I i))) (hd : ∀ i < n, finrank S (B ⊗[A] (Layer (QuotSMulTop t N) I i)) = d i) :
    ∀ i < n, Nonempty (affine_layer_basis N (algebraMap A (B ⧸ J)) (algebraMap S (B ⧸ J)) (algebraMap A (B ⧸ J) t) (I.map (algebraMap A (B ⧸ J))) i (d i)) := by
  intro i hi
  letI := hf i hi
  letI := hg i hi
  exact fibre_free_section (A := A) (R := R) (B := B) (N := N) (S := S) hs hk J hJ t I i (d i) (hd i hi)

end BMSZ.Theory.LeviExtension.Effective
