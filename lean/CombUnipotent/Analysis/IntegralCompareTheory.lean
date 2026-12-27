import CombUnipotent.Analysis.IntegralCompareAdditive

/-! # Construction of the partial associated-cycle theory of Section 10 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

open MeasureTheory _root_.ILS
universe u
variable {V H K D : Type*} [Group H] [Group K] [TopologicalSpace K]
  [MeasurableSpace K] [Fintype D] [AddCommGroup V] [Module ℂ V]
  [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K]

/-- Exactness, positivity and uniqueness of marked cycles on representations
from the corresponding graded-module rules. -/
def theory (P : Paths V H D) (dk : Measure K) [IsFiniteMeasure dk]
    [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] [dk.IsInvInvariant] (i : K →* H)
    (C : Associated.{u} (Poly V) K MarkedCycle) : InductionStep.Associated.{u} H where
  has := Computes P dk i C
  unique h g := h.unique g
  effective h := h.positive
  zero h := h.zero
  exact h q ho hq he := h.exact q ho hq he

end BMSZ.Analysis.SectionTen.Moment.Layers
