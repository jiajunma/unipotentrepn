import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeLift
import CombUnipotent.AC.RowGradeIdempotent
import CombUnipotent.AC.RowGradeNil
import CombUnipotent.AC.RowGradeStrict
import CombUnipotent.AC.RowGradeAlternating
import CombUnipotent.AC.RowGradePower
import CombUnipotent.AC.RowGradeEven
import CombUnipotent.AC.RowSplitWing

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Recover the full length and all grades of the residual generator on the punctured row. -/
theorem grade_main [Nontrivial R] (h : ∀ i ∈ u, IsUnit (s * α i)) (a : ℕ) (b : ι → ℕ) (hf : aeval (-root (equation u α b a s)) (equation u α b a s) = 0) :
    ∃ e : AdjoinRoot (equation u α b a s), splitRow (X ^ a : R[X]) (wings u α b s) e = (1, 0) ∧ e * e = e ∧
      root (equation u α b a s) ^ a * e = 0 ∧ (∀ i < a, root (equation u α b a s) ^ i * e ≠ 0) ∧
      ∀ i : ℕ, reflectRow (equation u α b a s) (equation u α b a s) hf (root (equation u α b a s) ^ i * e) =
        (-1 : AdjoinRoot (equation u α b a s)) ^ i * (root (equation u α b a s) ^ i * e) := by
  have hcop : IsCoprime (X ^ a : R[X]) (wings u α b s) := row_wing h a b
  obtain ⟨e, he, -⟩ := grade_lift hcop
  refine ⟨e, he, grade_idempotent hcop e he, grade_nil hcop e he, ?_, ?_⟩
  · intro i hi
    exact grade_strict e he i hi
  · intro i
    exact grade_alternating hcop (grade_power R a) (grade_even u α b s) hf e he i

end BMSZ.AC.TypeA.Row
