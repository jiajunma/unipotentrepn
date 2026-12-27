import CombUnipotent.Analysis.OpenCellCompactCharacterQuaternion

/-! # The centre of a real or quaternionic endomorphism algebra -/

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
open InnerProductSpace

namespace Conjugation
variable (Q : Conjugation U)

def sample (e y : U) : (U →L[ℝ] U) :=
  ⟪e,y⟫_ℝ • (1:(U →L[ℝ] U)) - ⟪e,Q.i y⟫_ℝ • Q.i + Q.sign • (⟪e,Q.j y⟫_ℝ • Q.j) -
    Q.sign • (⟪e,Q.j (Q.i y)⟫_ℝ • (Q.i * Q.j))

omit [FiniteDimensional ℝ U] in
theorem sample_apply (e y x : U) :
    Q.sample e y x = ⟪e,y⟫_ℝ • x - ⟪e,Q.i y⟫_ℝ • Q.i x + Q.sign • (⟪e,Q.j y⟫_ℝ • Q.j x) -
      Q.sign • (⟪e,Q.j (Q.i y)⟫_ℝ • Q.i (Q.j x)) := rfl

omit [FiniteDimensional ℝ U] in
theorem sample_rank (e v y : U) :
    Q.project (rankOne ℝ v e) y = Q.sample e y v := by
  rw [Q.project_apply,Q.sample_apply]
  simp only [rankOne_apply,map_smul]

omit [FiniteDimensional ℝ U] in
theorem sample_project (e y : U) : Q.project (Q.sample e y) = (4 * ⟪e,y⟫_ℝ) • (1:(U →L[ℝ] U)) := by
  apply ContinuousLinearMap.ext
  intro x
  change Q.project (Q.sample e y) x = (4 * ⟪e,y⟫_ℝ) • x
  rcases Q.cases with h|h <;>
    simp only [project_apply,sample_apply,map_add,map_sub,map_neg,map_smul,Q.ji,Q.ii,Q.jj,neg_neg,
      h,one_smul,neg_smul] <;> module

end Conjugation

namespace Datum
variable (D : Datum I U)
theorem central_conjugation (Q : Conjugation U)
    (h : ∀ X, X ∈ D.levi ↔ X*Q.i = Q.i*X ∧ X*Q.j = Q.j*X) : D.Central :=
  D.central_projection Q.project Q.sample (c := 4) (by norm_num)
    (fun X ↦ (h _).mpr ⟨Q.project_i X,Q.project_j X⟩)
    (fun Z ↦ Q.project_left ((h _).mp Z.prop).1 ((h _).mp Z.prop).2)
    Q.sample_rank Q.sample_project

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
