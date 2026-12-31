import CombUnipotent.LeviExtension.PencilFibreRestrict
import CombUnipotent.LeviExtension.PencilFibreRealization
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The piece dimension follows from the two endpoint sums -/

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

/-- The piece dimension follows from the two endpoint sums. -/
theorem pencil_fibre_model
    (hs : ∀ v, C.S (r v) = r (fun i => pencilColumnSign (A.M i).space (w i) (v i)))
    (hy : ∀ v, y (r v) = r (fun i => pencilStringResidual (w i) (v i))) :
    finrank ℂ (C.kernelEndPiece y n a) =
      (∑ i : Fin l, if w i = n + 1 then finrank ℂ ((A.M i).space.S.eigenspace a) else 0) := by
  have h₁ := pencil_fibre_realization A w C y r (n + 1) a hs hy
  have h₀ := pencil_fibre_realization A w C y r n a hs hy
  have hadd := C.kernelEndPiece_add_finrank y n a
  rw [h₁, h₀] at hadd
  exact pencil_fibre_restrict w
    (fun i : Fin l => finrank ℂ ((A.M i).space.S.eigenspace a)) n
    (finrank ℂ (C.kernelEndPiece y n a)) hadd

end BMSZ.Theory.LeviExtension.Effective
