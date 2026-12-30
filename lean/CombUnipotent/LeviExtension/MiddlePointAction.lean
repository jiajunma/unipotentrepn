import CombUnipotent.LeviExtension.MiddleEntryOperator
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.MiddleTensorFibre

/-! # Base-changed D intertwines the two entry operators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective
open Analysis.SectionTen.Moment

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [Field Ω] [Algebra ℂ Ω]
    {A : Subalgebra ℂ (G → ℂ)}
    (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]


/-- Base-changed D intertwines the two entry operators. -/
theorem middle_point_action (D : End ℂ N) (R : End ℂ (End ℂ W))
    (hgen : ∀ (b : Coordinate W) (n : N),
      D ((MvPolynomial.X b : Poly W) • n) =
        (MvPolynomial.X (b.comp R) : Poly W) • D n)
    (b : Coordinate W) (m : Ω ⊗[ℂ] N) :
    D.baseChange Ω ((middleEntryOperator N b).baseChange Ω m) =
      (middleEntryOperator N (b.comp R)).baseChange Ω (D.baseChange Ω m) := by
  induction m using TensorProduct.inductionOn with
  | add m₁ m₂ hm₁ hm₂ =>
      simp only [map_add, hm₁, hm₂]
  | tmul ω n =>
      simp only [LinearMap.baseChange_tmul]
      change ω ⊗ₜ[ℂ] D ((MvPolynomial.X b : Poly W) • n) =
        ω ⊗ₜ[ℂ] ((MvPolynomial.X (b.comp R) : Poly W) • D n)
      rw [hgen b n]

end BMSZ.Theory.LeviExtension.CompactBase
