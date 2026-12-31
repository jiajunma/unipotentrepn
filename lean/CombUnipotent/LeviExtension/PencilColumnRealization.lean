import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnBasis
import CombUnipotent.LeviExtension.PencilColumnDimension
import CombUnipotent.LeviExtension.PencilColumnRight
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # Realize the pencil and reindex its columns -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Realize the pencil and reindex its columns. -/
theorem pencil_column_realization (Q : ClassicalSpace V) (n : ℕ) : ∃ Z : End ℂ (Fin ((n+1)+1) → V), Z ∈ (space Q (n+1)).g ∧ (∀ x, diag Q (n+1) (Z x) = -Z (diag Q (n+1) x)) ∧ ∀ z : ℂ, z ≠ 0 → ∃ F : (((Fin (finrank ℂ V) → ℂ) × (Fin (finrank ℂ V) → ℂ)) × (Fin n → V)) ≃ₗ[ℂ] (Fin ((n+1)+1) → V), (∀ a b w, (shift (n+1) + z ^ 2 • Z : End ℂ (Fin ((n+1)+1) → V)) (F ((a,b),w)) = F ((z • a,(-z) • b),pencilStringResidual n w)) ∧ ∀ a b w, diag Q (n+1) (F ((a,b),w)) = F ((b,a),pencilColumnSign Q n w) := by
  obtain ⟨Z, hZmem, hZanti, hZparam⟩ := pencil_string_realization Q n
  refine ⟨Z, hZmem, hZanti, ?_⟩
  intro z hz
  obtain ⟨f, hx, hs⟩ := hZparam z hz
  have hs' : ∀ (a b : V) (w : Fin n → V),
      diag Q (n+1) (f ((a, b), w)) =
        f ((Q.S b, Q.S a), pencilColumnSign Q n w) := by
    intro a b w
    rw [← pencil_column_right Q n w]
    exact hs a b w
  exact pencil_column_basis Q.S f (pencil_column_dimension (V:=V))
    _ _ z hx _ _ Q.S_sq hs'

end BMSZ.Theory.LeviExtension.Effective
