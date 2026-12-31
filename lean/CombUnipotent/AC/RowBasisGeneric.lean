import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisDegree
import CombUnipotent.AC.RowBasisMonic
import CombUnipotent.AC.RowBasisPowers
import CombUnipotent.AC.RowBasisGraded

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- A power basis with the stated grades exists over the entire parameter ring. -/
theorem basis_generic [Nontrivial R] (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) (h : aeval (-root (equation u α b a s)) (equation u α b a s) = 0) :
    ∃ B : Module.Basis (Fin (a + ∑ i ∈ u, (b i + b i))) R (AdjoinRoot (equation u α b a s)),
      ∀ i, B i = root (equation u α b a s) ^ i.val ∧ reflectRow (equation u α b a s) (equation u α b a s) h (B i) =
        (-1 : AdjoinRoot (equation u α b a s)) ^ i.val * B i := by
  rw [← basis_degree u α b a s]
  have hp := basis_monic u α b a s
  refine ⟨(AdjoinRoot.powerBasis' hp).basis, fun i => ?_⟩
  constructor
  · exact basis_powers hp i
  · exact basis_graded hp h i

end BMSZ.AC.TypeA.Row
