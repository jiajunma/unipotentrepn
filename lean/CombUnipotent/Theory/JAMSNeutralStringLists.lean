import CombUnipotent.Theory.JAMSLinearStrings
import CombUnipotent.Theory.JAMSSignatureSizes
import CombUnipotent.CountingProof.DualCompletion

/-! # The row lists and their doubled eigenvalues with multiplicity -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart
open BMSZ.Theory BMSZ.Counting.DualGroup

theorem neutral_row_list (m : ℕ) :
    UnitaryLift.row m = (↑(Neutral.spectrum m) : Multiset ℤ) := by
  cases m with
  | zero =>
      simp [UnitaryLift.row, Neutral.spectrum]
  | succ n =>
      have hlist : (List.finRange (n + 1)).map (StringSpace.twice (n := n)) =
          Neutral.spectrum (n + 1) := by
        apply List.ext_getElem
        · simp [Neutral.spectrum]
        · intro i hi1 hi2
          simp [Neutral.spectrum, StringSpace.twice] <;> omega
      rw [UnitaryLift.row, Finset.val_univ_fin, Multiset.map_coe, hlist]

theorem neutral_row_term (m : ℕ) (i : Fin m) :
    (Neutral.spectrum m).getD i.val 0 = (m : ℤ) - 1 - 2 * i.val := by
  simp [Neutral.spectrum, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i.isLt]

theorem spectrum_multiset_sum (xs : DualPart) :
    (↑(xs.flatMap Neutral.spectrum) : Multiset ℤ) = (xs.map (fun m ↦ (↑(Neutral.spectrum m) :
      Multiset ℤ))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih] <;> rfl

end BMSZ.Theory.Paper.JAMS.Family
