import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisSpecialize
import CombUnipotent.AC.RowGradeSpecial

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- At a zero parameter the base change is the exact target Jordan equation. -/
theorem basis_collision (φ : R →+* S) (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) (h : φ s = 0) :
    (equation u α b a s).map φ = (X : S[X]) ^ (a + ∑ i ∈ u, (b i + b i)) := by
  rw [basis_specialize φ u α b a s, h, grade_special]

end BMSZ.AC.TypeA.Row
