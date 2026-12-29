import CombUnipotent.Theory.JAMSPacket
import CombUnipotent.Analytic.MatrixPrincipalString

/-! # Half-neutral strings in the character of every linear row -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Orbit BMSZ.Theory BMSZ.Counting.ComplexGroups

theorem linearValues_length (xs : DualPart) :
    (linearValues xs).length = xs.sum := by
  unfold linearValues
  rw [Multiset.length_sort, UnitaryLift.size]

theorem linearValues_sorted (xs : DualPart) :
    (linearValues xs).Pairwise (· ≥ ·) := by
  unfold linearValues
  apply Multiset.pairwise_sort

theorem linearValues_multiset (xs : DualPart) :
    (↑(linearValues xs) : Multiset ℤ) = UnitaryLift.parameter xs := by simpa [linearValues] using (Multiset.sort_eq (UnitaryLift.parameter xs) (· ≥ ·))

theorem linearValues_valid {n : ℕ} {xs : DualPart} (h : Valid .A n xs) :
    (linearValues xs).length = n := by
  unfold linearValues
  rw [Multiset.length_sort, UnitaryLift.size]
  exact ((valid_A n xs).mp h).2.2

theorem linearValues_empty :
    linearValues [] = [] := by
  simp [linearValues, UnitaryLift.parameter]

theorem string_doubled_neutral (n : ℕ) :
    (UnitaryLift.row (n+1)).map (fun x : ℤ ↦ (x : ℂ)) = (Finset.univ : Finset (Fin
      (n+1))).val.map (BMSZ.Counting.Analytic.standardDiagonal (n+1)) := by
  unfold UnitaryLift.row
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro i hi
  exact (BMSZ.Counting.Analytic.matrix_string_diagonal n i).symm

theorem linearValues_blocks (xs : DualPart) :
    (↑(linearValues xs) : Multiset ℤ) = (xs.map UnitaryLift.row).sum := by
  rw [linearValues, Multiset.sort_eq]
  induction xs with
  | nil => simp [UnitaryLift.parameter]
  | cons a xs ih =>
    rw [UnitaryLift.parameter, List.map_cons, List.sum_cons, ih]

end BMSZ.Theory.Paper.JAMS.Family
