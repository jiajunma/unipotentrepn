import CombUnipotent.LeviExtension.PencilColumnRealization
import CombUnipotent.LeviExtension.PencilColumnClosed
import CombUnipotent.LeviExtension.PencilColumnCoefficient
import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilColumnLength

/-! # The two signed row decompositions with a single quadratic correction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The two signed row decompositions with a single quadratic correction -/
theorem pencil_column_formula (Q : ClassicalSpace V) (δ : Bool) (m : ℕ)
    (h : m = 0 → δ = true → Q.ε = 1 ∧ Q.d = 1 ∧ Q.gradingSignature = (1,1)) :
    ∃ Y Z : End ℂ (Fin (m+1) → V),
      Y ∈ (space Q m).g ∧ (∀ x, diag Q m (Y x) = -Y (diag Q m x)) ∧
      Z ∈ (space Q m).g ∧ (∀ x, diag Q m (Z x) = -Z (diag Q m x)) ∧
      (Y ≠ 0 ↔ m = 0 ∧ δ = true) ∧
      ∀ z : ℂ, z ≠ 0 → (∃ F : (((Fin (pencilColumnWidth δ m (finrank ℂ V)) → ℂ) × (Fin (pencilColumnWidth δ m (finrank ℂ V)) → ℂ)) × (Fin (pencilColumnLength δ m) → V)) ≃ₗ[ℂ] (Fin (m+1) → V), (∀ a b w, (shift m + z • Y + z ^ 2 • Z : End ℂ (Fin (m+1) → V)) (F ((a,b),w)) = F ((z • a,(-z) • b),pencilStringResidual (pencilColumnLength δ m) w)) ∧ ∀ a b w, diag Q m (F ((a,b),w)) = F ((b,a),pencilColumnSign Q (pencilColumnLength δ m) w)) ∧ (∃ F : (((Fin (pencilColumnWidth δ m (finrank ℂ V)) → ℂ) × (Fin (pencilColumnWidth δ m (finrank ℂ V)) → ℂ)) × (Fin (pencilColumnLength δ m) → V)) ≃ₗ[ℂ] (Fin (m+1) → V), (∀ a b w, (shift m + z • (-Y) + z ^ 2 • Z : End ℂ (Fin (m+1) → V)) (F ((a,b),w)) = F ((z • a,(-z) • b),pencilStringResidual (pencilColumnLength δ m) w)) ∧ ∀ a b w, diag Q m (F ((a,b),w)) = F ((b,a),pencilColumnSign Q (pencilColumnLength δ m) w)) := by
  cases m with
  | zero =>
    cases δ with
    | false =>
      refine ⟨0, 0, zero_mem _, ?_, zero_mem _, ?_, ?_, ?_⟩
      · intro x
        simp only [LinearMap.zero_apply, map_zero, neg_zero]
      · intro x
        simp only [LinearMap.zero_apply, map_zero, neg_zero]
      · simp
      · intro z _
        obtain ⟨F, hF, hdiag⟩ := pencil_column_closed Q z
        rw [neg_zero]
        exact ⟨⟨F, hF, hdiag⟩, ⟨F, hF, hdiag⟩⟩
    | true =>
      obtain ⟨he, hd, hg⟩ := h rfl rfl
      obtain ⟨Y, hYmem, hYodd, hYne, hYcharts⟩ :=
        pencil_column_coefficient Q he hd hg
      refine ⟨Y, 0, hYmem, hYodd, zero_mem _, ?_, ?_, ?_⟩
      · intro x
        simp only [LinearMap.zero_apply, map_zero, neg_zero]
      · constructor
        · intro _
          exact ⟨rfl, rfl⟩
        · intro _
          exact hYne
      · intro z _
        exact hYcharts z
  | succ n =>
    obtain ⟨Z, hZmem, hZodd, hZcharts⟩ := pencil_column_realization Q n
    refine ⟨0, Z, zero_mem _, ?_, hZmem, hZodd, ?_, ?_⟩
    · intro x
      simp only [LinearMap.zero_apply, map_zero, neg_zero]
    · simp
    · intro z hz
      obtain ⟨F, hF, hdiag⟩ := hZcharts z hz
      constructor
      · refine ⟨F, ?_, ?_⟩
        · simp only [neg_zero, smul_zero, add_zero]
          exact hF
        · exact hdiag
      · refine ⟨F, ?_, ?_⟩
        · simp only [neg_zero, smul_zero, add_zero]
          exact hF
        · exact hdiag

end BMSZ.Theory.LeviExtension.Effective
