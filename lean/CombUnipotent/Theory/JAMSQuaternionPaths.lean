import CombUnipotent.Theory.JAMSRealPaths
import CombUnipotent.Theory.JAMSQuaternionDecomposition

/-! # The quaternionic exponential and its action on complex columns -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator

theorem quaternion_matrix_direction {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    quaternionColumns A ∈ directions (quaternionMatrix (n := n)) := by
  let r : Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] Mat (n + n) :=
    { toFun := quaternionColumns
      map_add' := quaternion_columns_add
      map_smul' := fun t x ↦ quaternion_columns_smul t x }
  exact directions_of_linear (m := quaternionMatrix (n := n)) r (fun _ ↦ rfl) A

theorem quaternion_tangent_full {n : ℕ} (h : ∀ A : Matrix (Fin n) (Fin n) (Quaternion ℝ),
    quaternionColumns A ∈ directions (quaternionMatrix (n := n))) :
    ∀ Z : Mat (n+n), ∃ a b : Mat (n+n), a ∈ directions (quaternionMatrix (n := n)) ∧ b ∈
      directions (quaternionMatrix (n := n)) ∧ a + Complex.I • b = Z := by
  intro Z
  obtain ⟨x, y, hxy⟩ := quaternion_columns_decompose Z
  exact ⟨quaternionColumns x, quaternionColumns y, h x, h y, hxy⟩

end BMSZ.Theory.Paper.JAMS.Family
