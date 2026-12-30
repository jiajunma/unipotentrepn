import CombUnipotent.AC.HomSite
import CombUnipotent.AC.HomSiteDegree
import CombUnipotent.AC.HomRemainders
import CombUnipotent.AC.HomEntryValues
import CombUnipotent.AC.HomDualExpansion
import CombUnipotent.AC.HomTraceWord
import CombUnipotent.AC.HomTraceCoordinates
import CombUnipotent.AC.HomSourceMoment

/-! # The enveloping element in trace coordinates -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace word is the enveloping image of the trace Lie element. -/
theorem trace_inclusion {n : ℕ} (u : Coordinate (AxisSpace n)) :
  UniversalEnvelopingAlgebra.ι ℂ (traceLie u) = traceWord u := by
  classical
  simp [traceLie, traceWord, generator]

/-- Expand its action on a vector on any representation space. -/
theorem trace_action {n : ℕ} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (D : Family.linear.U n →ₐ[ℂ] Module.End ℂ Y) (u : Coordinate (AxisSpace n)) (y : Y) :
  D (traceWord u) y = ∑ i, ∑ j, coefficient u i j • D (generator i j) y := by
  simp only [traceWord, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

end BMSZ.AC.TypeA.HomSymbol
