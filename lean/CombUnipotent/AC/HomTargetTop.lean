import CombUnipotent.AC.HomLeftTop
import CombUnipotent.AC.HomTargetLinear
import CombUnipotent.AC.HomTraceExpansion
import CombUnipotent.AC.HomTraceSelection
import CombUnipotent.AC.HomMomentPull
import CombUnipotent.AC.HomDoubleRemainder

/-! # The trace-dual operator on the larger side -/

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

/-- Every linear test of the larger moment gives the top multiplication operator. -/
theorem left_top {N n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
    (s : Fin N → Bool) (t : Fin n → Bool) (u : Coordinate (AxisSpace N))
    {d : ℕ} (p : Slot (Sites N n) d) :
  totalDegree (leftMap b (letters_ccr (polarize b (sameSign s t))) (traceWord u) p.val -
        quadratic (toSmall s t) (toLarge s t) u * p.val) ≤ d := by
  rw [trace_action (leftMap b (letters_ccr (polarize b (sameSign s t)))) u p.val, target_linear s t u]
  exact double_remainder p.val (fun i j ↦ leftMap b (letters_ccr (polarize b (sameSign s t))) (generator i j) p.val) (targetEntry s t) (coefficient u) (fun i j ↦ left_unit_top b s t i j p)

end BMSZ.AC.TypeA.HomSymbol
