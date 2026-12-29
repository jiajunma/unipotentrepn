import CombUnipotent.Analysis.NativeRallisSourceHeight

/-! # Differentiating the defining norm in a real matrix model -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator NativeCoordinates

variable {A : ClassicalGroup}

def toMetric (A : ClassicalGroup) :
    Mat A.V →L[ℝ] ((standard A).Y →L[ℝ] (standard A).Y) := by
  let e := (standard A).e
  let op (X : Mat A.V) := (matrices A.space).symm X
  let f (X : Mat A.V) := LinearMap.toContinuousLinearMap
    (e.toLinearMap.comp (((op X).restrictScalars ℝ).comp e.symm.toLinearMap))
  let L : Mat A.V →ₗ[ℝ] ((standard A).Y →L[ℝ] (standard A).Y) :=
    { toFun := f
      map_add' := by
        intro X Y
        apply ContinuousLinearMap.ext
        intro z
        change e ((matrices A.space).symm (X+Y) (e.symm z)) =
          e (op X (e.symm z)) + e (op Y (e.symm z))
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro t X
        apply ContinuousLinearMap.ext
        intro z
        change e ((matrices A.space).symm (t • X) (e.symm z)) = t • e (op X (e.symm z))
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  exact L.toContinuousLinearMap

theorem in_metric (g : A.G) :
    toMetric A (A.native.represent g) = matrixAction A g := by
  apply ContinuousLinearMap.ext
  intro z
  let e := (standard A).e
  change e ((matrices A.space).symm (matrices A.space
    (op A.matrix (A.native.cover.proj g))) (e.symm z)) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem matrix_velocity (d : A.CoverData) (X : tangentSpace A) :
    HasDerivAt (fun t ↦ matrixAction A (motion d X t)) (toMetric A X.val) 0 := by
  have h := (toMetric A).hasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) 0 (velocity d X)
  simp only [Function.comp_def,in_metric] at h
  exact h

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
