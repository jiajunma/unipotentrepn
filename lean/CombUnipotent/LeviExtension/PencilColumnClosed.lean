import CombUnipotent.LeviExtension.PencilColumnProjection
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # A projection on the empty-index factors gives the required equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A projection on the empty-index factors gives the required equivalence. -/
theorem pencil_column_closed (Q : ClassicalSpace V) (z : ℂ) : ∃ F : (((Fin 0 → ℂ) × (Fin 0 → ℂ)) × (Fin 1 → V)) ≃ₗ[ℂ] (Fin (0+1) → V), (∀ a b w, (shift 0 + z • (0 : End ℂ (Fin 1 → V)) + z ^ 2 • (0 : End ℂ (Fin 1 → V)) : End ℂ (Fin (0+1) → V)) (F ((a,b),w)) = F ((z • a,(-z) • b),pencilStringResidual 1 w)) ∧ ∀ a b w, diag Q 0 (F ((a,b),w)) = F ((b,a),pencilColumnSign Q 1 w) := by
  obtain ⟨F, hF⟩ := pencil_column_projection (V := V)
  refine ⟨F, ?_, ?_⟩
  · intro a b w
    rw [hF a b w, hF (z • a) ((-z) • b) (pencilStringResidual 1 w)]
    simp [pencilStringResidual]
  · intro a b w
    rw [hF a b w, hF b a (pencilColumnSign Q 1 w)]
    rfl

end BMSZ.Theory.LeviExtension.Effective
