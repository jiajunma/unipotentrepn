import CombUnipotent.AC.HomSite
import CombUnipotent.AC.HomSiteDegree
import CombUnipotent.AC.HomRemainders
import CombUnipotent.AC.HomEntryValues
import CombUnipotent.AC.HomDualExpansion
import CombUnipotent.AC.HomTraceWord
import CombUnipotent.AC.HomTraceCoordinates
import CombUnipotent.AC.HomSourceMoment

/-! # Linear expansion of the larger quadratic pullback -/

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

/-- The target moment on an arbitrary linear test uses the same trace coefficients. -/
theorem target_linear {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (u : Coordinate (AxisSpace N)) :
  quadratic (toSmall s t) (toLarge s t) u =
      ∑ i : Fin N, ∑ j : Fin N, coefficient u i j • targetEntry s t i j := by
  apply MvPolynomial.funext
  intro z
  simp only [← aeval_eq_eval]
  rw [quadratic_eval, coordinate_expansion]
  simp only [map_sum, map_smul, aeval_eq_eval, target_value, target_moment]
  rfl

end BMSZ.AC.TypeA.HomSymbol
