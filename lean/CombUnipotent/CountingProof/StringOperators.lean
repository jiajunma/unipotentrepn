import CombUnipotent.CountingProof.NeutralOperators
import CombUnipotent.CountingProof.StringSumRank
import CombUnipotent.CountingProof.StringColumns

/-! # The canonical triple for a row list

Each row of length L contributes the string with weights
L−1, L−3, ..., 1−L. A length-zero row contributes the zero
space. The direct sum is defined also for the empty diagram.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

open BMSZ.Orbit OrthogonalFamily

def rowTriple : (n : ℕ) → Triple (Fin n → ℂ)
  | 0 => ⟨0, 0, 0, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  | n+1 => ⟨StringSpace.neutral n, StringSpace.shift n, StringSpace.lowering n,
    StringSpace.ef, StringSpace.he, StringSpace.hf⟩

theorem row_weight (n : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    (rowTriple n).H x i = (((n : ℤ) - 1 - 2 * i.val : ℤ) : ℂ) • x i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simp [rowTriple, StringSpace.neutral_apply, StringSpace.twice]

theorem row_rank (n r : ℕ) : powerRank (rowTriple n).E r = n-r := by
  cases n with
  | zero =>
    rw [Nat.zero_sub, powerRank]
    apply le_antisymm _ (Nat.zero_le _)
    simpa [Module.finrank_pi] using
      (LinearMap.range ((rowTriple 0).E ^ r)).finrank_le
  | succ n => exact shift_rank n r

abbrev Strings (xs : DualPart) := (j : Fin xs.length) → Fin (xs.get j) → ℂ

def strings (xs : DualPart) : Triple (Strings xs) where
  H := sumMap fun j ↦ (rowTriple (xs.get j)).H
  E := sumMap fun j ↦ (rowTriple (xs.get j)).E
  F := sumMap fun j ↦ (rowTriple (xs.get j)).F
  ef x := funext fun j ↦ (rowTriple _).ef (x j)
  he x := funext fun j ↦ (rowTriple _).he (x j)
  hf x := funext fun j ↦ (rowTriple _).hf (x j)

theorem string_powerRank (xs : DualPart) (r : ℕ) :
    powerRank (strings xs).E r = (xs.map (· - r)).sum := by
  change powerRank (sumMap fun j ↦ (rowTriple (xs.get j)).E) r = _
  rw [sum_powerRank]
  simp only [row_rank, sum_over_rows]

theorem string_columns (xs : DualPart) (hs : xs.SortedGE) :
    HasColumns (strings xs).E (diagram xs hs).transpose.colLens :=
  (ranks_of_rows hs _).mpr (string_powerRank xs)
end BMSZ.Counting.Neutral
