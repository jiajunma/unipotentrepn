import CombUnipotent.LeviExtension.PencilColumnSplit
import CombUnipotent.LeviExtension.PencilColumnSkew
import CombUnipotent.LeviExtension.PencilColumnNegative
import CombUnipotent.LeviExtension.PencilColumnWitness
import CombUnipotent.LeviExtension.PencilColumnRange
import CombUnipotent.LeviExtension.PencilColumnChart
import CombUnipotent.LeviExtension.PencilColumnOrbit
import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # Construct the coefficient from the pencil split data -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- Construct the coefficient from the pencil split data. -/
theorem pencil_column_coefficient (Q : ClassicalSpace V) (he : Q.ε = 1) (hd : Q.d = 1) (hg : Q.gradingSignature = (1,1)) :
  ∃ Y : End ℂ (Fin 1 → V), Y ∈ (space Q 0).g ∧ (∀ x, diag Q 0 (Y x) = -Y (diag Q 0 x)) ∧ Y ≠ 0 ∧ ∀ z : ℂ, (∃ F : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) ≃ₗ[ℂ] (Fin (0+1) → V), (∀ a b w, (shift 0 + z • Y + z ^ 2 • (0 : End ℂ (Fin 1 → V)) : End ℂ (Fin (0+1) → V)) (F ((a,b),w)) = F ((z • a,(-z) • b),pencilStringResidual 0 w)) ∧ ∀ a b w, diag Q 0 (F ((a,b),w)) = F ((b,a),pencilColumnSign Q 0 w)) ∧ (∃ F : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) ≃ₗ[ℂ] (Fin (0+1) → V), (∀ a b w, (shift 0 + z • (-Y) + z ^ 2 • (0 : End ℂ (Fin 1 → V)) : End ℂ (Fin (0+1) → V)) (F ((a,b),w)) = F ((z • a,(-z) • b),pencilStringResidual 0 w)) ∧ ∀ a b w, diag Q 0 (F ((a,b),w)) = F ((b,a),pencilColumnSign Q 0 w)) := by
  obtain ⟨A', f', hA', ha', hs⟩ := pencil_column_split Q he hd hg
  refine ⟨sumMap (fun _ : Fin 1 => A'), pencil_column_skew Q A' hA', ?_, ?_, ?_⟩
  · intro x
    simpa using pencil_column_negative Q A' hA' x
  · exact pencil_column_range A' (pencil_column_witness A' f' ha')
  · intro z
    exact ⟨pencil_column_chart Q A' f' ha' hs z,
      pencil_column_orbit Q A' f' ha' hs z⟩

end BMSZ.Theory.LeviExtension.Effective
