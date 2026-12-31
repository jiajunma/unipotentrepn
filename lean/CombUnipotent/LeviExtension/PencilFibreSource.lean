import CombUnipotent.LeviExtension.PencilFibreTest
import CombUnipotent.LeviExtension.PencilFibreGrading
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # The slot-zero vector lies in the pencil fibre kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (m n : ℕ) (a : ℂ)

/-- The slot-zero vector lies in the pencil fibre kernel. -/
theorem pencil_fibre_source (h : n ≤ m) (v : V) (hv : Q.S v = a • v) :
    slot (0 : Fin (m+1)) v ∈ pencilFibreKernel (diag Q m) (shift m) n a := by
  rw [pencil_fibre_test]
  refine ⟨?_, ?_, ?_⟩
  · exact StringSpace.first v
  · funext i
    by_cases hi : i = (0 : Fin (m + 1))
    · subst i
      simpa [diag_eval, slot] using hv
    · simp [diag_eval, slot, hi]
  · refine ⟨slot (⟨n, by omega⟩ : Fin (m + 1)) v, ?_⟩
    exact StringSpace.endpoint v n h

end BMSZ.Theory.LeviExtension.Effective
