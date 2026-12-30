import CombUnipotent.LeviExtension.MiddleRelationGenerator
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.MiddleTensorFibre

/-! # A relation generator vanishes after quotienting -/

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


/-- A relation generator vanishes after quotienting. -/
theorem middle_relation_value (x : Ω ⊗[ℂ] End ℂ W) (b : Coordinate W) (m : Ω ⊗[ℂ] N) :
    (middleFibreRelations N x).mkQ (((middleEntryOperator N b).baseChange Ω) m) =
      read b x • ((middleFibreRelations N x).mkQ m) := by
  have hq : (middleFibreRelations N x).mkQ
      (middleEntryValue N x b m) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact middle_relation_generator N x b m
  simp only [middleEntryValue, map_sub, map_smul] at hq
  exact sub_eq_zero.mp hq

end BMSZ.Theory.LeviExtension.CompactBase
