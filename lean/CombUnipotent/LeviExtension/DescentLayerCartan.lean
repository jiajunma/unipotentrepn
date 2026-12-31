import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerComparison
import CombUnipotent.LeviExtension.DescentLayerFixed
import CombUnipotent.LeviExtension.DescentLayerAnnihilator

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Recover the fixed special layer without supposing a flat Cartan quotient. -/
theorem descent_cartan [IsScalarTower A R B] [Module.Flat R B] (hs : Function.Surjective (algebraMap A R)) (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N) (J : Ideal B) (hJ : J ≤ Ideal.map (algebraMap A B) (Module.annihilator A N)) (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((B ⊗[A] (Layer (QuotSMulTop t N) I i)) ≃ₗ[B] (Layer (QuotSMulTop (algebraMap B (B ⧸ J) (algebraMap A B t)) ((B ⧸ J) ⊗[A] N)) ((I.map (algebraMap A B)).map (algebraMap B (B ⧸ J))) i)) := by
  obtain ⟨e⟩ := descent_comparison (A := A) (R := R) (B := B) (N := N) hs hk t I i
  have hJ' : J ≤ Module.annihilator B (B ⊗[A] N) :=
    descent_annihilator (A := A) (B := B) (N := N) J hJ
  obtain ⟨f⟩ := descent_fixed (A := A) (B := B) (N := N) J hJ' t I i
  exact ⟨e.trans f.symm⟩

end BMSZ.Theory.LeviExtension.Effective
