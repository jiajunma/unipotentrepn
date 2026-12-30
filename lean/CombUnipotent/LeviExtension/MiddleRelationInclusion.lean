import CombUnipotent.LeviExtension.MiddleRelationKernel
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.MiddleTensorFibre

/-! # The middle relation inclusion holds for the two regular operators -/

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


/-- The middle relation inclusion holds for the two regular operators. -/
theorem middle_relation_inclusion (x : Ω ⊗[ℂ] End ℂ W) (χ : A →ₐ[ℂ] Ω) (D : G → End ℂ N) (R : G → End ℂ (End ℂ W)) (hD : ∀ n : N, (fun g ↦ D g n) ∈ regular A N) (hR : ∀ y : End ℂ W, (fun g ↦ R g y) ∈ regular A (End ℂ W)) (hgen : ∀ g : G, ∀ (b : Coordinate W) (n : N), D g ((MvPolynomial.X b : Poly W) • n) = (MvPolynomial.X (b.comp (R g)) : Poly W) • D g n) : middleFibreRelations N ((regularOperator (regularPointMap χ (End ℂ W)) R) x) ≤ (middleFibreRelations N x).comap (regularOperator (regularPointMap χ N) D) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨b, m⟩, rfl⟩
  change (regularOperator (regularPointMap χ N) D)
      (middleEntryValue N
        ((regularOperator (regularPointMap χ (End ℂ W)) R) x) b m) ∈
    middleFibreRelations N x
  apply (Submodule.Quotient.mk_eq_zero (middleFibreRelations N x)).mp
  exact middle_relation_kernel (N := N) χ D R hD hR hgen x b m

end BMSZ.Theory.LeviExtension.CompactBase
