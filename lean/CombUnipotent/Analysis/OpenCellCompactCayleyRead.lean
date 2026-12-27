import CombUnipotent.Analysis.OpenCellCompactCayleyBasic

/-! # Recovering a close matrix from its skew coordinate -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Cayley
open ContinuousLinearMap
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ R] in
theorem two_unit : IsUnit ((1:R)+1) := by
  have h := (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map (algebraMap ℝ R)
  rwa [← one_add_one_eq_two,map_add,map_one] at h

theorem back_cont : ContinuousAt (back (R := R)) 1 := by
  have := FiniteDimensional.completeSpace ℝ R
  have h : ContinuousAt Ring.inverse ((1:R)+1) :=
    (hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (two_unit (R := R)).unit).continuousAt
  exact (continuousAt_id.sub continuousAt_const).mul
    (h.comp (f := fun g : R ↦ g + 1) (continuousAt_id.add continuousAt_const))

theorem read_cont : ContinuousAt (read (R := R)) 1 := back_cont.const_smul _

theorem near_read : ∀ᶠ g : R in 𝓝 1, IsUnit (g+1) ∧ chart (read g) = g := by
  have := FiniteDimensional.completeSpace ℝ R
  have hu : ∀ᶠ g : R in 𝓝 1, IsUnit (g+1) :=
    ((continuousAt_id.add continuousAt_const).tendsto).eventually (Units.isOpen.mem_nhds two_unit)
  have hv : ∀ᶠ g : R in 𝓝 1, IsUnit (1-back g) :=
    ((continuousAt_const.sub back_cont).tendsto).eventually (Units.isOpen.mem_nhds
      (by simp [back] : IsUnit ((1:R)-back 1)))
  filter_upwards [hu,hv] with g hg h'
  exact ⟨hg,chart_read g hg h'⟩

variable (W : Submodule ℝ R)

theorem projection : ∃ p : R →L[ℝ] W, ∀ x : W, p x = x := by
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective W.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨l.toContinuousLinearMap,fun x ↦ LinearMap.congr_fun hl x⟩
end Cayley
end Compact
end BMSZ.Analysis.OpenCell
