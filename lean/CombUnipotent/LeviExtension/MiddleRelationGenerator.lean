import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.MiddleTensorFibre

/-! # Each middle-entry value is a generator of the middle fibre relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective
open Analysis.SectionTen.Moment

/-- Each middle-entry value is a generator of the middle fibre relations. -/
theorem middle_relation_generator {W Ω : Type} [AddCommGroup W] [Module ℂ W] [Field Ω] [Algebra ℂ Ω] (N : Type) [AddCommGroup N] [Module ℂ N] [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N] (x : Ω ⊗[ℂ] End ℂ W) (b : Coordinate W) (m : Ω ⊗[ℂ] N) : middleEntryValue N x b m ∈ middleFibreRelations N x := by
  unfold middleFibreRelations
  apply Submodule.subset_span
  exact ⟨(b, m), rfl⟩

end BMSZ.Theory.LeviExtension.CompactBase
