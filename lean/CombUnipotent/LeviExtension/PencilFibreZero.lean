import CombUnipotent.LeviExtension.PencilFibreTest
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # The pencil fibre kernel is zero when n exceeds m -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (m n : ℕ) (a : ℂ)

/-- The pencil fibre kernel is zero when n exceeds m. -/
theorem pencil_fibre_zero (h : m < n) : pencilFibreKernel (diag Q m) (shift m) n a = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have hv' := (pencil_fibre_test (diag Q m) (shift m) n a v).1 hv
  obtain ⟨u, hu⟩ := hv'.2.2
  have hv0 : v = 0 := by
    funext i
    calc
      v i = ((shift m) ^ n) u i := congrFun hu.symm i
      _ = 0 := high_zero u n i (by omega)
  rw [hv0]
  exact Submodule.zero_mem _

end BMSZ.Theory.LeviExtension.Effective
