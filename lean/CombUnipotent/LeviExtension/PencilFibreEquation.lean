import CombUnipotent.LeviExtension.PencilFibreSum
import CombUnipotent.LeviExtension.PencilFibreFormula
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # The pencil fibre rank equals the sum of the individual column ranks -/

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

/-- The pencil fibre rank equals the sum of the individual column ranks. -/
theorem pencil_fibre_equation :
    finrank ℂ (pencilFibreKernel (sumMap (fun i : Fin l => pencilColumnSign (A.M i).space (w i))) (sumMap (fun i : Fin l => pencilStringResidual (V := (A.M i).V) (w i))) n a) = (∑ i : Fin l, if n < w i then finrank ℂ ((A.M i).space.S.eigenspace a) else 0) := by
  rw [pencil_fibre_sum
    (fun i : Fin l => pencilColumnSign (A.M i).space (w i))
    (fun i : Fin l => pencilStringResidual (V := (A.M i).V) (w i)) n a]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact pencil_fibre_formula (A.M i).space (w i) n a

end BMSZ.Theory.LeviExtension.Effective
