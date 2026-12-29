import CombUnipotent.Theory.GoodOscillatorLinear
import CombUnipotent.Analysis.OpenCellCompactDirection

/-! # Weak differentiability on each real direction of a cover -/

noncomputable section
namespace BMSZ.Theory.GoodOscillator
open Analysis.SectionTen.InductionStep Analysis.OpenCell Analysis.OpenCell.Compact
open scoped ContDiff

theorem of_weak {S : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
    [FirstCountableTopology E] [T2Space E] (π : S.G →* (E →L[ℂ] E))
    (h : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _))
    (hs : ∀ u, Continuous (fun g ↦ π g u))
    (hw : ∀ d : ℝ → S.G, Direction d → ∀ u (L : E →L[ℂ] ℂ),
      ContDiff ℝ 2 (fun t ↦ L (π (d t) u))) : WeakAction π := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  refine ⟨hs,fun d hd ↦ ?_⟩
  have hh : Closure.Weak (π ∘ d) := hw d hd
  obtain ⟨Z,hZ⟩ := hh.derivative
  refine ⟨Z,fun u L ↦ ?_⟩
  have he := direction_derivative hd hh hZ u L 0
  rw [hd.zero,map_one] at he
  exact he

end BMSZ.Theory.GoodOscillator
