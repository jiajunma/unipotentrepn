import CombUnipotent.AC.HomSite
import CombUnipotent.AC.HomSiteDegree
import CombUnipotent.AC.HomRemainders
import CombUnipotent.AC.HomEntryValues
import CombUnipotent.AC.HomDualExpansion
import CombUnipotent.AC.HomTraceWord
import CombUnipotent.AC.HomTraceCoordinates
import CombUnipotent.AC.HomSourceMoment

/-! # The large moment symbol on a matrix generator -/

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

/-- The target operator has AB symbol and the uniform remainder bound. -/
theorem left_unit_top {N n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
    (s : Fin N → Bool) (t : Fin n → Bool) (i j : Fin N)
    {d : ℕ} (p : Slot (Sites N n) d) :
  totalDegree (leftMap b (letters_ccr (polarize b (sameSign s t))) (generator i j) p.val -
        targetEntry s t i j * p.val) ≤ d := by
  rw [left_formula]
  unfold targetEntry
  refine sum_remainder p.val _ _ ?_ _ ?_
  · intro a
    rw [signed_product]
    exact site_tail (sameSign s t) (i, a) (j, a) p
  · split
    · exact half_degree p _
    · rw [totalDegree_zero]
      exact Nat.zero_le _

end BMSZ.AC.TypeA.HomSymbol
