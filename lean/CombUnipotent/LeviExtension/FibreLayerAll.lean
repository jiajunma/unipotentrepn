import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.FibreLayerSection

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Supply every required affine layer from one family of completed global bases. -/
theorem fibre_all [Algebra S B] [IsScalarTower A R B] [Module.Flat R B]
    (hs : Function.Surjective (algebraMap A R))
    (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N)
    (J : Ideal B)
    (hJ : J ≤ Ideal.map (algebraMap A B) (Module.annihilator A N))
    (t : A) (I : Ideal A) (n : ℕ) (d : ℕ → ℕ)
    (hb : ∀ i < n, Nonempty (Basis (Fin (d i)) S (B ⊗[A] (Layer (QuotSMulTop t N) I i)))) :
    ∀ i < n, Nonempty (affine_layer_basis N (algebraMap A (B ⧸ J)) (algebraMap S (B ⧸ J)) (algebraMap A (B ⧸ J) t) (I.map (algebraMap A (B ⧸ J))) i (d i)) := by
  intro i hi
  exact fibre_section (A := A) (R := R) (B := B) (N := N) (S := S) hs hk J hJ t I i (d i) (hb i hi)

end BMSZ.Theory.LeviExtension.Effective
