import CombUnipotent.LeviExtension.PencilFibrePair
import CombUnipotent.LeviExtension.PencilFibreRealization
import CombUnipotent.LeviExtension.PencilFibreSign
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Combine the two sign contributions by the grading signature -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} (A : StringFamily Q l)
    (w : Fin l → ℕ) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (C : ClassicalSpace W) (y : End ℂ W)
    (r : (∀ i : Fin l, Fin (w i) → (A.M i).V) ≃ₗ[ℂ] W)
    (n : ℕ) (a : ℂ)

/-- Combine the two sign contributions by the grading signature. -/
theorem pencil_fibre_basis (ht : y ∈ C.p) (hs : ∀ v, C.S (r v) = r (fun i => pencilColumnSign (A.M i).space (w i) (v i))) (hy : ∀ v, y (r v) = r (fun i => pencilStringResidual (w i) (v i))) : column y n = (∑ i : Fin l, if n < w i then finrank ℂ (A.M i).V else 0) := by
  rw [pencil_fibre_pair n ht]
  rw [pencil_fibre_realization A w C y r n 1 hs hy]
  rw [pencil_fibre_realization A w C y r n (-1) hs hy]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    pencil_fibre_sign (A := A) (w := w) (n := n) i

end BMSZ.Theory.LeviExtension.Effective
