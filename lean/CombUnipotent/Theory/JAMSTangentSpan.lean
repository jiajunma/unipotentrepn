import CombUnipotent.Theory.JAMSRealPaths
import CombUnipotent.Theory.JAMSColumnsLinear
import CombUnipotent.Theory.JAMSDifferentialExt

/-! # The two-term span criterion and the actual real matrix paths -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator

theorem real_matrix_direction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realColumns A ∈ directions (realMatrix (n := n)) := by
  let r : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Mat n :=
    { toFun := realColumns
      map_add' := real_columns_add
      map_smul' := fun t x ↦ real_columns_smul t x }
  exact directions_of_linear (m := realMatrix (n := n)) r (fun _ ↦ rfl) A

theorem real_tangent_full {n : ℕ} (h : ∀ A : Matrix (Fin n) (Fin n) ℝ, realColumns A ∈ directions
    (realMatrix (n := n))) :
    ∀ Z : Mat n, ∃ a b : Mat n, a ∈ directions (realMatrix (n := n)) ∧ b ∈ directions
      (realMatrix (n := n)) ∧ a + Complex.I • b = Z := by
  intro Z
  obtain ⟨x, y, hxy⟩ := real_columns_decompose Z
  exact ⟨realColumns x, realColumns y, h x, h y, hxy⟩

end BMSZ.Theory.Paper.JAMS.Family
