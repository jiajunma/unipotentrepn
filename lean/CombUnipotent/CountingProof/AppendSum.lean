import CombUnipotent.CountingProof.WeylCharacters
import CombUnipotent.Specht.RenameLabel

/-! # Concatenation as transport from the disjoint sum
-/

noncomputable section

namespace BMSZ.Counting.Roots
open Module

open SignedPerm Wreath
open scoped Classical

theorem append_at_sum {m n : ℕ} (x : Fin m → ℤ) (y : Fin n → ℤ) (i : Fin m ⊕ Fin n) :
  (Fin.append x y : Fin (m+n) → ℤ) (finSumFinEquiv i) = Sum.elim x y i := by
  cases i with
  | inl j =>
    change (Fin.append x y : Fin (m + n) → ℤ) (j.castAdd n) = x j
    apply Fin.append_left
  | inr j =>
    change (Fin.append x y : Fin (m + n) → ℤ) (Fin.natAdd m j) = y j
    apply Fin.append_right

end BMSZ.Counting.Roots
