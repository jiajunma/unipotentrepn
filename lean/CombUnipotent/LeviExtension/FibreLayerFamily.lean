import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.FibreLayerTimeEntry

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra R B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Compute all chart bases at the chosen time coordinate using one set of ring maps. -/
theorem fibre_family [Module.Flat R B] (π : A →+* R) (δ : A →+* B) (η : S →+* B)
    (hc : ∀ x, δ x = algebraMap R B (π x)) (hs : Function.Surjective π)
    (hk : RingHom.ker π ≤ Module.annihilator A N) (J : Ideal B)
    (hJ : J ≤ Ideal.map δ (Module.annihilator A N)) (t : A) (I : Ideal A)
    (n : ℕ) (d : ℕ → ℕ) (z : B) (hz : z = δ t) :
    letI : Algebra A B := δ.toAlgebra;
    letI : Algebra S B := η.toAlgebra;
    (∀ i < n, Nonempty (Basis (Fin (d i)) S (B ⊗[A] (Layer (QuotSMulTop t N) I i)))) →
      ∀ i < n, Nonempty (affine_layer_basis N ((Ideal.Quotient.mk J).comp δ)
        ((Ideal.Quotient.mk J).comp η) (Ideal.Quotient.mk J z)
        (I.map ((Ideal.Quotient.mk J).comp δ)) i (d i)) := by
  letI : Algebra A B := δ.toAlgebra
  letI : Algebra S B := η.toAlgebra
  intro hb i hi
  exact fibre_time_entry (A := A) (R := R) (B := B) (S := S) (N := N)
    π δ η hc hs hk J hJ t I i (d i) z hz (hb i hi)

end BMSZ.Theory.LeviExtension.Effective
