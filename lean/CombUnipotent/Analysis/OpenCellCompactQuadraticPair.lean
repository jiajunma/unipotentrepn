import CombUnipotent.Analysis.OpenCellCompactQuadraticOpen

/-! # Multiplication of pairs of Levi coordinates -/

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

def pairMul : (D.levi × D.levi) →L[ℝ] (D.levi × D.levi) →L[ℝ] (D.levi × D.levi) :=
  let f : (D.levi × D.levi) →ₗ[ℝ] ((D.levi × D.levi) →L[ℝ] (D.levi × D.levi)) :=
    { toFun := fun X ↦ (D.left X.1).prodMap (D.left X.2)
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        exact Prod.ext (Subtype.ext (add_mul x.1.val y.1.val z.1.val))
          (Subtype.ext (add_mul x.2.val y.2.val z.2.val))
      map_smul' := by
        intro t x
        apply ContinuousLinearMap.ext
        intro z
        exact Prod.ext (Subtype.ext (smul_mul_assoc t x.1.val z.1.val))
          (Subtype.ext (smul_mul_assoc t x.2.val z.2.val)) }
  ⟨f, LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := D.levi × D.levi) (F' := (D.levi × D.levi) →L[ℝ] (D.levi × D.levi)) f⟩

theorem pair_left (x : D.levi × D.levi) : D.pairMul (D.eye,D.eye) x = x :=
  Prod.ext (D.eye_left _) (D.eye_left _)

theorem pair_right (x : D.levi × D.levi) : D.pairMul x (D.eye,D.eye) = x :=
  Prod.ext (D.left_eye _) (D.left_eye _)

theorem near_unit (x : D.levi) : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (D.eye + t • x).val := by
  have hh : ∀ᶠ A : D.levi in 𝓝 D.eye, IsUnit A.val :=
    (Units.isOpen.preimage continuous_subtypeVal).mem_nhds
      (show IsUnit D.eye.val from isUnit_one)
  have ht : Tendsto (fun t : ℝ ↦ D.eye + t • x) (𝓝 0) (𝓝 D.eye) := by
    simpa using (show Continuous fun t : ℝ ↦ D.eye + t • x by fun_prop).tendsto 0
  exact ht.eventually hh

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
