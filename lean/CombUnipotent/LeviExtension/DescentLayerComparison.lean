import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerExtension
import CombUnipotent.LeviExtension.DescentLayerCompletion
import CombUnipotent.LeviExtension.DescentLayerComposite

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Compare the global special layer to its completion over a quotient. -/
theorem descent_comparison [IsScalarTower A R B] [Module.Flat R B] (hs : Function.Surjective (algebraMap A R)) (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N) (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((B ⊗[A] (Layer (QuotSMulTop t N) I i)) ≃ₗ[B] (Layer (QuotSMulTop (algebraMap A B t) (B ⊗[A] N)) (I.map (algebraMap A B)) i)) := by
  obtain ⟨e₁⟩ := descent_extension (A := A) (R := R) (B := B) (N := N) hs hk t I i
  obtain ⟨e₂⟩ := descent_completion (A := A) (B := B) (R := R) (N := N) t I i
  obtain ⟨e₃⟩ := descent_composite (A := A) (R := R) (B := B) (N := N) t I i
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end BMSZ.Theory.LeviExtension.Effective
