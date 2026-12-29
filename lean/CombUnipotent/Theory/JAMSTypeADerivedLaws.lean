import CombUnipotent.Theory.JAMSTypeADerived

/-! # Unique derivatives in the four type A rows and the original category test -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator
open scoped ContDiff

theorem real_differential_exists {n : ℕ} {X : Action (RealGL n)} (h : SmoothA X) :
    ∃! D : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, Differentiates realMatrix X D := by
  exact typeA_differential_exists (M := Matrix (Fin n) (Fin n) ℝ) (n := n)
    (m := realMatrix) (X := X)
    (Units.coeHom (Matrix (Fin n) (Fin n) ℝ))
    (⊤ : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (units_continuous _) (units_finite_kernel _)
    (fun _ ↦ Submodule.mem_top) (units_exponentials _)
    (realMatrixColumns n) (fun g ↦ real_matrix_columns g)
    (fun a b ↦ real_columns_mul a b)
    (top_column_pair (realMatrixColumns n) (real_columns_pair n)) h

theorem quaternion_differential_exists {n : ℕ} {X : Action (QuaternionGL n)} (h : SmoothA X) :
    ∃! D : Family.linear.U (n + n) →ₐ[ℂ] Module.End ℂ X.V, Differentiates quaternionMatrix X D
      := by
  exact typeA_differential_exists
    (M := Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (n := n + n) (m := quaternionMatrix) (X := X)
    (Units.coeHom (Matrix (Fin n) (Fin n) (Quaternion ℝ)))
    (⊤ : Submodule ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)))
    (units_continuous _) (units_finite_kernel _)
    (fun _ ↦ Submodule.mem_top) (units_exponentials _)
    (quaternionMatrixColumns n) (fun g ↦ quaternion_matrix_columns g)
    (fun a b ↦ quaternion_columns_mul a b)
    (top_column_pair (quaternionMatrixColumns n) (quaternion_columns_pair n)) h

theorem unitary_differential_exists {cv : Bool} {z : BMSZ.Orbit.Signs} {X : Action (Unitary cv z)}
    (h : SmoothA X) :
    ∃! D : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V, Differentiates unitaryMatrix X D
      := by
  exact typeA_differential_exists (X := X) (m := unitaryMatrix)
    (BMSZ.UnitaryFock.Covariant.Signature.projection (cv, z))
    (unitaryTangent (cv, z))
    (unitary_projection_continuous (cv, z))
    (unitary_projection_kernel (cv, z))
    (fun g ↦ unitary_projection_difference g)
    (unitary_exponentials (cv, z))
    (unitaryColumns cv z)
    (fun g ↦ rfl)
    (unitary_reindexed_mul cv z)
    (unitary_reindexed_pair cv z)
    h

theorem typeA_derived_test {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n} {X :
    Action G} (F : ∀ _ : SmoothA X, ∃! D : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, Differentiates
    m X D) (h : SmoothA X) :
    Differentiates m X (typeADerived (m := m) (X := X) F h) := by
  unfold typeADerived
  exact (F h).exists.choose_spec

theorem typeA_category_iff {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n} {X :
    Action G} (F : ∀ _ : SmoothA X, ∃! D : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, Differentiates
    m X D) (P : (Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V) → Prop) :
    (∃ D : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, TypeACW m X D ∧ Differentiates m X D ∧ P D)
      ↔ ∃ h : SmoothA X, BMSZ.Analysis.Symplectic.RadialGrowth.Uniform (height m) (operators X)
      ∧ FiniteLength m X (typeADerived (m := m) (X := X) F h) ∧ P (typeADerived (m := m) (X :=
      X) F h) := by
  constructor
  · rintro ⟨D, ⟨hp, hc, he, hs, hw, hg, hl⟩, hd, hP⟩
    let h : SmoothA X := ⟨hp, hc, he, hs, hw⟩
    have e : D = typeADerived (m := m) (X := X) F h :=
      (F h).unique hd (F h).exists.choose_spec
    rw [e] at hl hP
    exact ⟨h, hg, hl, hP⟩
  · rintro ⟨h, hg, hl, hP⟩
    refine ⟨typeADerived (m := m) (X := X) F h, ?_, ?_, hP⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hg, hl⟩
    · exact (F h).exists.choose_spec

end BMSZ.Theory.Paper.JAMS.Family
