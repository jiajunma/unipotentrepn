import CombUnipotent.LeviExtension.MiddleRelationInclusion
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.MiddleTensorFibre

/-! # The reverse middle relation follows generatorwise from the inclusion at y -/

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


/-- The reverse middle relation follows generatorwise from the inclusion at y. -/
theorem middle_relation_reverse
    (D : G → End ℂ N) (R : G → End ℂ (End ℂ W))
    (χ : A →ₐ[ℂ] Ω)
    (hD : ∀ (n : N), (fun g ↦ D g n) ∈ regular A N)
    (hR : ∀ (y : End ℂ W), (fun g ↦ R g y) ∈ regular A (End ℂ W))
    (hgen : ∀ (g : G) (b : Coordinate W) (n : N),
      D g ((MvPolynomial.X b : Poly W) • n) =
        (MvPolynomial.X (b.comp (R g)) : Poly W) • D g n)
    (x : Ω ⊗[ℂ] End ℂ W) (y : Ω ⊗[ℂ] End ℂ W)
    (hxy : regularOperator (regularPointMap χ (End ℂ W)) R y = x) :
    middleFibreRelations N x ≤
      (middleFibreRelations N y).comap (regularOperator (regularPointMap χ N) D) := by
  rw [← hxy]
  exact middle_relation_inclusion (N := N) y χ D R hD hR hgen

end BMSZ.Theory.LeviExtension.CompactBase
