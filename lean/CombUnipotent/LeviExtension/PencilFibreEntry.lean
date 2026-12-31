import CombUnipotent.LeviExtension.PencilFibreRank
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # The two intertwining equations give the desired fibre-kernel rank equality -/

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

/-- The two intertwining equations give the desired fibre-kernel rank equality. -/
theorem pencil_fibre_entry
    (hs : ∀ v, C.S (r v) = r (fun i => pencilColumnSign (A.M i).space (w i) (v i)))
    (hy : ∀ v, y (r v) = r (fun i => pencilStringResidual (w i) (v i))) :
    finrank ℂ (C.kernelEnd y n a) =
      finrank ℂ (pencilFibreKernel
        (sumMap (fun i : Fin l => pencilColumnSign (A.M i).space (w i)))
        (sumMap (fun i : Fin l => pencilStringResidual (V := (A.M i).V) (w i))) n a) := by
  exact pencil_fibre_rank
    (sumMap (fun i : Fin l => pencilColumnSign (A.M i).space (w i)))
    (sumMap (fun i : Fin l => pencilStringResidual (V := (A.M i).V) (w i)))
    C.S y r n a hs hy

end BMSZ.Theory.LeviExtension.Effective
