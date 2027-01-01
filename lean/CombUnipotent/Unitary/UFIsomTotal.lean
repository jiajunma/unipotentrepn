import CombUnipotent.Unitary.UFIsomInner
import CombUnipotent.Unitary.UFIsomRotate
import CombUnipotent.Unitary.UFIsomContract
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Unitary mixing preserves the sum of the column inner products. -/
theorem mixColumns_inner_sum (M : Matrix I I ℂ) (h : M * Mᴴ = 1) (x y : I → V) : (∑ i : I, ⟪mixColumns M x i, mixColumns M y i⟫_ℂ) = ∑ i : I, ⟪x i, y i⟫_ℂ := by
  calc
    (∑ i : I, ⟪mixColumns M x i, mixColumns M y i⟫_ℂ) =
        ∑ i : I, ∑ j : I, ∑ l : I,
          (conj (M j i) * M l i) * ⟪x j, y l⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact mixColumns_inner M x y i
    _ = ∑ j : I, ∑ l : I, ∑ i : I,
          (conj (M j i) * M l i) * ⟪x j, y l⟫_ℂ :=
      mixColumns_rotate
        (fun i j l => (conj (M j i) * M l i) * ⟪x j, y l⟫_ℂ)
    _ = ∑ i : I, ⟪x i, y i⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact mixColumns_contract M h x y j

end BMSZ.Theory.Paper.JAMS
