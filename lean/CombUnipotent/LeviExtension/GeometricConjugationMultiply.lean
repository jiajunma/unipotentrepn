import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.RegularPost

/-! # Base-changed left multiplication equals multiplication by the pure tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Base-changed left multiplication equals multiplication by the pure tensor. -/
theorem geometric_conjugation_multiply (x : End ℂ V) (v : Ω ⊗[ℂ] End ℂ V) : (Algebra.lmul ℂ (End ℂ V) x).baseChange Ω v = ((1 : Ω) ⊗ₜ[ℂ] x) * v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
      rw [LinearMap.baseChange_tmul]
      change a ⊗ₜ[ℂ] (x * y) = ((1 : Ω) ⊗ₜ[ℂ] x) * (a ⊗ₜ[ℂ] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add u w hu hw =>
      rw [map_add, mul_add, hu, hw]

end BMSZ.Theory.LeviExtension.CompactBase
