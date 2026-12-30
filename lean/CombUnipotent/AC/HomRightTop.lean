import CombUnipotent.AC.HomSite
import CombUnipotent.AC.HomSiteDegree
import CombUnipotent.AC.HomRemainders
import CombUnipotent.AC.HomEntryValues
import CombUnipotent.AC.HomDualExpansion
import CombUnipotent.AC.HomTraceWord
import CombUnipotent.AC.HomTraceCoordinates
import CombUnipotent.AC.HomSourceMoment

/-! # The smaller action after changing the diagonal sign -/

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

/-- The negative source operator has positive BA symbol and the uniform remainder bound. -/
theorem right_unit_top {N n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
    (s : Fin N → Bool) (t : Fin n → Bool) (a c : Fin n)
    {d : ℕ} (p : Slot (Sites N n) d) :
  totalDegree (-(rightMap b (letters_ccr (polarize b (sameSign s t))) (generator a c) p.val) -
        sourceEntry s t a c * p.val) ≤ d := by
  rw [right_formula]
  simp only [neg_neg]
  unfold sourceEntry
  refine sum_remainder p.val _ _ ?_ _ ?_
  · intro i
    rw [signed_product]
    exact site_tail _ _ _ _
  · split_ifs
    · exact half_degree p _
    · rw [totalDegree_zero]
      exact Nat.zero_le d

end BMSZ.AC.TypeA.HomSymbol
