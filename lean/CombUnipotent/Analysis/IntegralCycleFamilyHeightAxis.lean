import CombUnipotent.Analysis.IntegralCycleFamilyChartInduced
import CombUnipotent.Analysis.IntegralCycleFamilyDualRow
import CombUnipotent.Analysis.SymplecticGrowthOscillator
import CombUnipotent.Analysis.OpenCellGeometryGrowth

/-! # Actual expanding directions in the source group for the open orbit -/

noncomputable section

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.NativeCoordinates
open Symplectic.RadialGrowth OpenCell.Induction
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open scoped InnerProductSpace

variable {S : ClassicalGroup} (M : Metric S)

theorem expanding_slot {n c z : ℕ} {t : Analysis.Coord n} {I : Type*} {d : I → ℝ}
    (s : Weights.Spectrum c z t d) (hc : 0 < c) (i : Fin n) :
    ∃ j, d j = Real.exp |t i| := by
  by_cases h : 0 ≤ t i
  · refine ⟨s.enum.symm (.inl (i,⟨0,hc⟩,true)),?_⟩
    rw [s.value,s.enum.apply_symm_apply,Weights.axis,Weights.pm,abs_of_nonneg h,ite_eq_left rfl]
  · refine ⟨s.enum.symm (.inl (i,⟨0,hc⟩,false)),?_⟩
    rw [s.value,s.enum.apply_symm_apply,Weights.axis,Weights.pm,abs_of_neg (lt_of_not_ge h)]
    rfl

theorem compact_norm {k : S.space.realGroup} (hk : k.val ∈ S.space.compactGroup) (x : S.V) :
    ‖M.e (k.val x)‖ = ‖M.e x‖ := by
  have eq := (S.space.mem_compactGroup.mp hk).2 x x
  rw [← Real.sqrt_sq (norm_nonneg (M.e _)),← real_inner_self_eq_norm_sq,
    M.metric,eq,← M.metric,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.NativeCoordinates
