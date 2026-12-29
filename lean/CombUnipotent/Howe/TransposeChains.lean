import CombUnipotent.Analysis.StarGenerationDual

/-! # Both chain conditions by transposition -/

namespace BMSZ.Analysis.StarExact.CompactSource
open BMSZ BMSZ.Analysis BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open MeasureTheory QuotientDual StarExact

/-- Annihilators carry strict inclusions to strict reverse inclusions in the paired representation. -/
theorem transpose_chains {G K X Y : Type*} [Group G] [Group K]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {t : G →* X →L[ℂ] X} {r : G →* Y →L[ℂ] Y} {M : Pairing X Y}
    [TopologicalSpace K] [MeasurableSpace K] {dk : Measure K} {i : K →* G}
    [PolynormableSpace ℂ X] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure dk]
    [dk.IsOpenPosMeasure] [IsTopologicalGroup K] [T2Space K]
    (c : CompactSource dk i t r M) (a : ACC r)
    (d : WellFounded ((· < ·) : Invariant r → _ → Prop)) :
  ACC t ∧ WellFounded ((· < ·) : Invariant t → _ → Prop) := by
  exact ⟨(InvImage.wf c.ann d).mono (fun _ _ h ↦ c.strict_anti h), c.artinian a⟩

end BMSZ.Analysis.StarExact.CompactSource
