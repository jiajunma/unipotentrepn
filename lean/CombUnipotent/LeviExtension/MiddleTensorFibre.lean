import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.LeviExtension.MiddleTensorRelations
import CombUnipotent.LeviExtension.EntryPolynomialTower
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.MiddleEntryValue

/-! # The middle fibre quotient agrees with the relative tensor product on pure representatives -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W Ω : Type} [AddCommGroup W] [Module ℂ W]
    [Field Ω] [Algebra ℂ Ω] (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]

/-- The middle fibre quotient agrees with the relative tensor product on pure representatives. -/
theorem middle_tensor_fibre (y : Ω ⊗[ℂ] End ℂ W) :
    letI : Algebra (Poly W) Ω := (MvPolynomial.aeval (fun b : Coordinate W ↦ read b y)).toRingHom.toAlgebra
    ∃ e : ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N y) ≃ₗ[Ω] (Ω ⊗[Poly W] N),
      ∀ (z : Ω) (m : N),
        e ((middleFibreRelations N y).mkQ (z ⊗ₜ[ℂ] m)) =
          z ⊗ₜ[Poly W] m := by
  letI : Algebra (Poly W) Ω :=
    (MvPolynomial.aeval (fun b : Coordinate W ↦ read b y)).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Poly W) Ω :=
    entry_polynomial_tower Ω (fun b : Coordinate W ↦ read b y)
  have h : middleFibreRelations N y =
      entryTensorRelations Ω (Poly W) N
        (MvPolynomial.X : Coordinate W → Poly W) := by
    exact middle_tensor_relations N y
  rw [h]
  exact entry_tensor_equivalence Ω (Poly W) N MvPolynomial.X
    MvPolynomial.adjoin_range_X

end BMSZ.Theory.LeviExtension.Effective
