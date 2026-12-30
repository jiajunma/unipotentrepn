import CombUnipotent.LeviExtension.MiddleRelationAction
import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.MiddleTensorFibre

/-! # Middle entry generators remain in the relation kernel after regular transport -/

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


/-- Middle entry generators remain in the relation kernel after regular transport. -/
theorem middle_relation_kernel
    (χ : A →ₐ[ℂ] Ω) (D : G → End ℂ N) (R : G → End ℂ (End ℂ W))
    (hD : ∀ n, (fun g ↦ D g n) ∈ regular A N)
    (hR : ∀ y, (fun g ↦ R g y) ∈ regular A (End ℂ W))
    (hgen : ∀ (g : G), ∀ (b : Coordinate W) (n : N),
      D g ((MvPolynomial.X b : Poly W) • n) =
        (MvPolynomial.X (b.comp (R g)) : Poly W) • D g n)
    (x : Ω ⊗[ℂ] End ℂ W) (b : Coordinate W) (m : Ω ⊗[ℂ] N) :
    (middleFibreRelations N x).mkQ
      ((regularOperator (regularPointMap χ N) D)
        (middleEntryValue N
          ((regularOperator (regularPointMap χ (End ℂ W)) R) x) b m)) = 0 := by
  have h := regular_omega_intertwine χ D hD R hR
    (middleFibreRelations N x).mkQ (geometricRead Ω b) x
    ((middleEntryOperator N b).baseChange Ω m) m
    (fun g ↦ middle_relation_action N (D g) (R g) (hgen g) x b m)
  exact h

end BMSZ.Theory.LeviExtension.CompactBase
