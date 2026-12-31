import CombUnipotent.LeviExtension.PencilFibreEntry
import CombUnipotent.LeviExtension.PencilFibreEquation
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # Realize the kernel end as a sum of pencil-fibre ranks -/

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

/-- Realize the kernel end as a sum of pencil-fibre ranks. -/
theorem pencil_fibre_realization
    (hs : ∀ v, C.S (r v) = r (fun i => pencilColumnSign (A.M i).space (w i) (v i)))
    (hy : ∀ v, y (r v) = r (fun i => pencilStringResidual (w i) (v i))) :
    finrank ℂ (C.kernelEnd y n a) = (∑ i : Fin l, if n < w i then finrank ℂ ((A.M i).space.S.eigenspace a) else 0) := by
  exact (pencil_fibre_entry (A := A) (w := w) (C := C) (y := y) (r := r)
    (n := n) (a := a) (hs := hs) (hy := hy)).trans
    (pencil_fibre_equation (A := A) (w := w) (n := n) (a := a))

end BMSZ.Theory.LeviExtension.Effective
