import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerLayerEquiv
import CombUnipotent.LeviExtension.DescentLayerRestriction
import CombUnipotent.LeviExtension.DescentLayerFibre

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Identify layers after time reduction by an equivalence of restricted modules. -/
theorem descent_special [Module R M] [IsScalarTower A R M] (e : M ≃ₗ[A] N) (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((Layer (QuotSMulTop (algebraMap A R t) M) (I.map (algebraMap A R)) i) ≃ₗ[A] (Layer (QuotSMulTop t N) I i)) := by
  obtain ⟨e₁⟩ := descent_restriction (A := A) (R := R)
    (M := QuotSMulTop (algebraMap A R t) M) I i
  obtain ⟨e₂⟩ := descent_fibre (R := R) e t
  obtain ⟨e₃⟩ := central_layer_equiv
    (M := QuotSMulTop (algebraMap A R t) M)
    (N := QuotSMulTop t N) e₂ I i
  exact ⟨e₁.trans e₃⟩

end BMSZ.Theory.LeviExtension.Effective
