import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitSplit

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Every vector on the first primary is a polynomial multiple of its projected generator. -/
theorem grade_cyclic (h : IsCoprime p q) (e : AdjoinRoot (p * q))
    (he : splitRow p q e = (1, 0)) (z : AdjoinRoot (p * q))
    (hz : (splitRow p q z).2 = 0) :
    ∃ t : R[X], z = mk (p * q) t * e := by
  revert hz
  refine AdjoinRoot.induction_on (p * q) z (fun t => ?_)
  intro hz
  refine ⟨t, ?_⟩
  apply (row_split h).1
  rw [map_mul, he]
  apply Prod.ext
  · simp
  · simpa using hz

end BMSZ.AC.TypeA.Row
