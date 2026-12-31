import CombUnipotent.LeviExtension.PencilFibreTest
import CombUnipotent.LeviExtension.PencilFibreGrading
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # The kernel and eigenvalue conditions give the stated conclusion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (m n : ℕ) (a : ℂ)

/-- The kernel and eigenvalue conditions give the stated conclusion. -/
theorem pencil_fibre_target (v : Fin (m+1) → V) (hv : v ∈ pencilFibreKernel (diag Q m) (shift m) n a) :
    v = slot 0 (v 0) ∧ Q.S (v 0) = a • v 0 := by
  have htest := (pencil_fibre_test (diag Q m) (shift m) n a v).1 hv
  have hker : shift m v = 0 := htest.1
  have heig : diag Q m v = a • v := htest.2.1
  have hfirst : v = slot 0 (v 0) := ker_slot v hker
  refine ⟨hfirst, ?_⟩
  have h0 := congrFun heig (0 : Fin (m + 1))
  simpa [diag_eval] using h0

end BMSZ.Theory.LeviExtension.Effective
