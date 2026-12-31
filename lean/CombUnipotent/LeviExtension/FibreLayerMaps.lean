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
    [Algebra R B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Compute affine layer bases using the indicated chart and section homomorphisms. -/
theorem fibre_maps [Module.Flat R B] (π : A →+* R) (δ : A →+* B) (η : S →+* B) (hc : ∀ x, δ x = algebraMap R B (π x)) (hs : Function.Surjective π) (hk : RingHom.ker π ≤ Module.annihilator A N) (J : Ideal B) (hJ : J ≤ Ideal.map δ (Module.annihilator A N)) (t : A) (I : Ideal A) (i : ℕ) (d : ℕ) :
    letI : Algebra A B := δ.toAlgebra; letI : Algebra S B := η.toAlgebra; Nonempty (Basis (Fin d) S (B ⊗[A] (Layer (QuotSMulTop t N) I i))) → Nonempty (affine_layer_basis N ((Ideal.Quotient.mk J).comp δ) ((Ideal.Quotient.mk J).comp η) (Ideal.Quotient.mk J (δ t)) (I.map ((Ideal.Quotient.mk J).comp δ)) i d) := by
  letI : Algebra A R := π.toAlgebra
  letI : Algebra A B := δ.toAlgebra
  letI : Algebra S B := η.toAlgebra
  letI : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq fun x => hc x
  intro hb
  exact fibre_section (A := A) (R := R) (B := B) (S := S) (N := N) hs hk J hJ t I i d hb

end BMSZ.Theory.LeviExtension.Effective
