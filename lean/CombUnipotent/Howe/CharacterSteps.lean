import CombUnipotent.Howe.GeneratedStep
import CombUnipotent.Howe.RealLength
import CombUnipotent.Theory.DistributionTransport
import CombUnipotent.Analysis.NativeRallisSliceImages

/-! # The full chart and an open mapping criterion -/

namespace BMSZ.Theory.CharacterSpace
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.QuotientDual BMSZ.Analysis.StarExact.Decay
open BMSZ.Theory BMSZ.Theory.InducedUnitary BMSZ.Theory.UnitaryLift
open BMSZ.Howe.SmoothTower BMSZ.Howe.Scale
open scoped Classical

/-- A chart on objects in both directions transports the native series. -/
theorem finite_of_real_chart {G : Type} [Group G] (A : CharacterSpace G)
    {R : ClassicalGroup} (d : R.CoverData) (i : R.G ≃* G)
    (m : ∀ X : Action G, X ∈ A.cw ↔
      CasselmanWallach d (operators (Langlands.pull i.toMonoidHom X))) :
  A.category.FiniteLength := by
  have h : A.category.RealChart := ⟨R, d, i, fun X => m X⟩
  exact BMSZ.Theory.GoodCoinvariant.Category.RealChart.finite h

/-- A continuous linear section yields local sections through every point. -/
theorem open_split {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] (T : E →L[ℂ] F) (S : F →L[ℂ] E)
    (h : Function.RightInverse S T) :
  IsOpenMap T := by
  apply IsOpenMap.of_sections
  intro x
  refine ⟨fun y => x + S (y - T x), ?_, ?_, ?_⟩
  · fun_prop
  · simp
  · intro y
    change T (x + S (y - T x)) = y
    rw [map_add, h (y - T x)]
    abel

end BMSZ.Theory.CharacterSpace
