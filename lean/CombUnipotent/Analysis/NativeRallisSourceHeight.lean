import CombUnipotent.Analysis.IntegralCycleFamilyHeightGrowth
import CombUnipotent.Analysis.NativeRallisSourceTranslate

/-! # The matrix weight and its sharp translation cost at the identity -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive NativeCoordinates MeasureTheory StarExact OpenCell.Induction

variable {A : ClassicalGroup}

def matrixAction (A : ClassicalGroup) :=
  NativeCoordinates.action (S := A) (standard A).e

theorem matrix_cont (A : ClassicalGroup) : Continuous (matrixAction A) :=
  (NativeCoordinates.coordinates (S := A) (standard A).e).cont

def matrixWeight (A : ClassicalGroup) : Decay.Weight A.dg (height (matrixAction A)) where
  continuous := continuous_const.add (matrix_cont A).norm
  one_le g := le_add_of_nonneg_right (norm_nonneg _)
  power := A.sig.rank * A.decayWeight.power
  integral := by
    have hc : Continuous (height (matrixAction A)) := continuous_const.add (matrix_cont A).norm
    refine A.decayWeight.integral.mono'
      ((hc.pow _).inv₀ (fun g ↦ (pow_pos (height_pos _ g) _).ne')).aestronglyMeasurable
      (.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (height_pos _ g).le _)),pow_mul]
    exact inv_anti₀ (pow_pos (A.decayWeight.pos g) _) (pow_le_pow_left₀
      (A.decayWeight.pos g).le ((expands (standard A)).mass_le g) _)

def factor (A : ClassicalGroup) (g : A.G) : ℝ := max 1 ‖matrixAction A g‖

theorem factor_cont (A : ClassicalGroup) : Continuous (factor A) :=
  continuous_const.max (matrix_cont A).norm

theorem factor_one (g : A.G) : 1 ≤ factor A g := le_max_left _ _

theorem translate_height (g h : A.G) :
    height (matrixAction A) (g*h) ≤ height (matrixAction A) g * factor A h := by
  unfold height
  rw [map_mul,add_mul,one_mul]
  exact add_le_add (factor_one h) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))

theorem compact_factor (k : A.native.K) : factor A k.val = 1 := by
  apply max_eq_left
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  let M := standard A
  obtain ⟨x,rfl⟩ := M.e.surjective y
  change ‖NativeCoordinates.matrix (S := A) M.e k.val (M.e x)‖ ≤ 1 * ‖M.e x‖
  rw [NativeCoordinates.matrix_apply,one_mul]
  exact (compact_norm M (k := A.native.defining.data.rep k.val) k.prop x).le

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
