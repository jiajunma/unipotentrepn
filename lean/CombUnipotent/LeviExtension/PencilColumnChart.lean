import CombUnipotent.LeviExtension.PencilColumnModel
import CombUnipotent.LeviExtension.PencilColumnScaling
import CombUnipotent.LeviExtension.PencilColumnPositive
import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # Construct the model chart and verify its two identities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- Construct the model chart and verify its two identities. -/
theorem pencil_column_chart
    (ha : ∀ a b : ℂ, A (f (a, b)) = f (a, -b))
    (hs : ∀ a b : ℂ, Q.S (f (a, b)) = f (b, a))
    (z : ℂ) :
    ∃ F : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) ≃ₗ[ℂ] (Fin (0+1) → V),
      (∀ a b w,
        (shift 0 + z • (sumMap (fun _ : Fin 1 => A)) + z ^ 2 • (0 : End ℂ (Fin 1 → V)) : End ℂ (Fin (0+1) → V))
            (F ((a, b), w)) =
          F ((z • a, (-z) • b), pencilStringResidual 0 w)) ∧
        ∀ a b w,
          diag Q 0 (F ((a, b), w)) = F ((b, a), pencilColumnSign Q 0 w) := by
  obtain ⟨F, hF⟩ := pencil_column_model f
  refine ⟨F, ?_, ?_⟩
  · exact pencil_column_scaling (A := A) (f := f) F hF ha z
  · exact pencil_column_positive (Q := Q) (f := f) F hF hs

end BMSZ.Theory.LeviExtension.Effective
