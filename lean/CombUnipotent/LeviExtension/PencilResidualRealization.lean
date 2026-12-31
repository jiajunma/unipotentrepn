import CombUnipotent.LeviExtension.PencilResidualSum
import CombUnipotent.LeviExtension.PencilWittFormula
import CombUnipotent.LeviExtension.PencilColumnNonzero
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # Parabolic realization with the full graded residual model -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A) (δ : Bool)
    {E : Submodule ℂ V} (hE : Isotropic Q E)
    {G : Type} [Group G] (s : Cover G Q)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Parabolic realization with the full graded residual model -/
theorem pencil_residual_realization
    (Y Z : ∀ i, End ℂ (A.row i)) (hk : ∑ i : Fin l, pencilColumnWidth δ i.val (finrank ℂ (A.M i).V) = finrank ℂ ↥E)
    (hy : H.e.conj (sumMap Y) ∈ Q.p) (hz : H.e.conj (sumMap Z) ∈ Q.p)
    (hf : ∀ z : ℂ, z ≠ 0 → ∀ i : Fin l,
      ∃ F : ((pencilResidualRoot A δ i × pencilResidualRoot A δ i) × pencilResidualRow A δ i) ≃ₗ[ℂ] A.row i,
          (∀ a b w, (shift i.val + z • Y i + z ^ 2 • Z i : End ℂ (A.row i)) (F ((a,b),w)) =
             F ((z • a,(-z) • b),pencilStringResidual (pencilColumnLength δ i.val) w)) ∧
          ∀ a b w, diag (A.M i).space i.val (F ((a,b),w)) =
             F ((b,a),pencilColumnSign (A.M i).space (pencilColumnLength δ i.val) w)) :
    ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
      (∃ r : (∀ i, pencilResidualRow A δ i) ≃ₗ[ℂ] ↥(middle Q E),
        (∀ w, hE.adapted.space.S (r w) = r (fun i => pencilColumnSign (A.M i).space (pencilColumnLength δ i.val) (w i))) ∧
        ∀ w, y (r w) = r (fun i => pencilStringResidual (pencilColumnLength δ i.val) (w i))) ∧
      ∀ z : ℂ, z ≠ 0 → ∃ g : G, H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z) = total hE s g z y := by
  refine pencil_witt_formula H Y Z (fun i => 1)
    (fun i => pencilColumnSign (A.M i).space (pencilColumnLength δ i.val))
    (fun i => pencilStringResidual (V := (A.M i).V) (pencilColumnLength δ i.val))
    hE s ((pencil_residual_sum A δ).trans hk)
    (fun i => pencil_column_nonzero (V := (A.M i).V) (pencilColumnLength δ i.val))
    hy hz ?_
  intro z hz i
  obtain ⟨F, hF, hF'⟩ := hf z hz i
  refine ⟨F, hF, ?_⟩
  intro a b w
  simpa using hF' a b w

end BMSZ.Theory.LeviExtension.Effective
