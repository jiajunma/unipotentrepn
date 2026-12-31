import CombUnipotent.LeviExtension.MatrixChartValue
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixDualReadAdd
import CombUnipotent.LeviExtension.MatrixDualReadScalar

/-! # Algebra homomorphisms commute with the dual read after tensor extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)

/-- Algebra homomorphisms commute with the dual read after tensor extension. -/
theorem formal_point_read (u : S →ₐ[ℂ] R) (l : Dual ℂ X) : u (read l t) = read l (u.toLinearMap.rTensor X t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero]
  | tmul s x =>
      simp only [LinearMap.rTensor_tmul, read_pure]
      exact map_smul u.toLinearMap (l x) s
  | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
