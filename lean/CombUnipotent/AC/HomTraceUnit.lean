import CombUnipotent.AC.HomRightTop
import CombUnipotent.AC.HomTargetLinear
import CombUnipotent.AC.HomTraceExpansion
import CombUnipotent.AC.HomTraceSelection
import CombUnipotent.AC.HomMomentPull
import CombUnipotent.AC.HomDoubleRemainder

/-! # Recovering a matrix unit from its trace tests -/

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

/-- The dual functional selected by a single unit gives exactly that generator. -/
theorem trace_word_unit {n : ℕ} (a b : Fin n) :
  traceWord (readEntry a b) = generator a b := by
  unfold traceWord
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [coefficient, trace_selection, and_self, if_true, one_smul]
    · intro j _ hj
      simp only [coefficient, trace_selection, Ne.symm hj, and_false, if_false, zero_smul]
    · intro hb
      exact (hb (Finset.mem_univ b)).elim
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp only [coefficient, trace_selection, Ne.symm hi, false_and, if_false, zero_smul]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

end BMSZ.AC.TypeA.HomSymbol
