import CombUnipotent.LeviExtension.PencilColumnFormula
import CombUnipotent.LeviExtension.PencilWittLift
import CombUnipotent.LeviExtension.PencilResidualRoot
import CombUnipotent.LeviExtension.PencilResidualRow

/-! # One pair of corrections for all punctured parameters -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A) (δ : Bool)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- One pair of corrections for all punctured parameters -/
theorem pencil_residual_deformation
    (h : ∀ i : Fin l, i.val = 0 → δ = true →
        (A.M i).space.ε = 1 ∧ (A.M i).space.d = 1 ∧ (A.M i).space.gradingSignature = (1,1)) :
    ∃ Y Z : ∀ i, End ℂ (A.row i),
      H.e.conj (sumMap Y) ∈ Q.p ∧ H.e.conj (sumMap Z) ∈ Q.p ∧
      (∀ i, Y i ≠ 0 ↔ i.val = 0 ∧ δ = true) ∧
      ∀ z : ℂ, z ≠ 0 → ∀ i : Fin l,
        (∃ F : ((pencilResidualRoot A δ i × pencilResidualRoot A δ i) × pencilResidualRow A δ i) ≃ₗ[ℂ] A.row i,
          (∀ a b w, (shift i.val + z • Y i + z ^ 2 • Z i : End ℂ (A.row i)) (F ((a,b),w)) =
             F ((z • a,(-z) • b),pencilStringResidual (pencilColumnLength δ i.val) w)) ∧
          ∀ a b w, diag (A.M i).space i.val (F ((a,b),w)) =
             F ((b,a),pencilColumnSign (A.M i).space (pencilColumnLength δ i.val) w)) ∧
        (∃ F : ((pencilResidualRoot A δ i × pencilResidualRoot A δ i) × pencilResidualRow A δ i) ≃ₗ[ℂ] A.row i,
          (∀ a b w, (shift i.val + z • (-Y i) + z ^ 2 • Z i : End ℂ (A.row i)) (F ((a,b),w)) =
             F ((z • a,(-z) • b),pencilStringResidual (pencilColumnLength δ i.val) w)) ∧
          ∀ a b w, diag (A.M i).space i.val (F ((a,b),w)) =
             F ((b,a),pencilColumnSign (A.M i).space (pencilColumnLength δ i.val) w)) := by
  choose Y Z hYZ using
    fun i : Fin l => pencil_column_formula (A.M i).space δ i.val (h i)
  refine ⟨Y, Z, ?_, ?_, ?_, ?_⟩
  · exact pencil_witt_lift H Y (fun i => (hYZ i).1)
      (fun i => (hYZ i).2.1)
  · exact pencil_witt_lift H Z (fun i => (hYZ i).2.2.1)
      (fun i => (hYZ i).2.2.2.1)
  · intro i
    exact (hYZ i).2.2.2.2.1
  · intro z hz i
    exact (hYZ i).2.2.2.2.2 z hz

end BMSZ.Theory.LeviExtension.Effective
