import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.ParameterDescentTensor
import CombUnipotent.LeviExtension.DescentLayerKer
import CombUnipotent.LeviExtension.DescentLayerScalar

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Extension of scalars recovers a restricted module over a surjective base. -/
theorem descent_tensor [Module R M] [IsScalarTower A R M]
    (hs : Function.Surjective (algebraMap A R)) (e : M ≃ₗ[A] N) :
    Nonempty ((R ⊗[A] N) ≃ₗ[R] M) := by
  have hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N :=
    descent_ker (R := R) e
  obtain ⟨f⟩ := parameter_descent_tensor (M := N) hs hk
  exact descent_scalar (M := R ⊗[A] N) (N := M) hs (f.trans e.symm)

end BMSZ.Theory.LeviExtension.Effective
