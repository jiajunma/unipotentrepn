import CombUnipotent.LeviExtension.PencilFibreOrbit
import CombUnipotent.LeviExtension.PencilFibreAction
import CombUnipotent.LeviExtension.PencilColumnLength
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification
import CombUnipotent.LeviExtension.PencilResidualRow

/-! # Normalized pencil fibres follow from the orbit fibre formula and the column action identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (δ : Bool) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (C : ClassicalSpace W) (y : End ℂ W)
    (r : (∀ i, pencilResidualRow A δ i) ≃ₗ[ℂ] W)
    (n : ℕ) (a : ℂ)

/-- Normalized pencil fibres follow from the orbit fibre formula and the column action identity. -/
theorem pencil_fibre_normalized {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A) (δ : Bool) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (C : ClassicalSpace W) (y : End ℂ W) (r : (∀ i, pencilResidualRow A δ i) ≃ₗ[ℂ] W) (n : ℕ) (a : ℂ) :
    (∑ i : Fin l, if pencilColumnLength δ i.val = n+1 then finrank ℂ ((A.M i).space.S.eigenspace a) else 0) = finrank ℂ (Q.kernelEndPiece H.X (n+2) a) + (if n = 0 ∧ δ = false then finrank ℂ (Q.kernelEndPiece H.X 0 a) else 0) := by
  rw [pencil_fibre_orbit H (n + 2) a, pencil_fibre_orbit H 0 a]
  exact pencil_fibre_action (fun i : Fin l => finrank ℂ ((A.M i).space.S.eigenspace a)) δ n

end BMSZ.Theory.LeviExtension.Effective
