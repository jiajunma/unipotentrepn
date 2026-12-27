import CombUnipotent.Analysis.OpenCellCompactQuadraticDetour

/-! # Squares in the connected component of the Levi identity -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : D.Paper V)

include E in
theorem scalar_square (A : D.levi) (hu : IsUnit A.val) :
    S.scalar ψ (D.left A A) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let X := D.eye - A
  let F := E.complexBlock X
  let C := regular F
  have : PreconnectedSpace C := regular_connected F
  have h0 : (0:ℂ) ∈ C := by simp [C,regular]
  have h1 : (1:ℂ) ∈ C := by
    simpa [C,regular,F,X,E.block_diff,sub_sub_cancel] using (E.unit_block A).mpr hu
  let f : C → D.levi := fun z ↦ detour X z.val
  have hf : Continuous f := by
    unfold f detour
    fun_prop
  have hh := S.scalar_connected ψ E.central f hf (E.unit_detour X)
    ⟨0,h0⟩ (detour_zero X) ⟨1,h1⟩
  exact detour_one A ▸ (show S.scalar ψ (detour (D.eye-A) 1) from hh)
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
