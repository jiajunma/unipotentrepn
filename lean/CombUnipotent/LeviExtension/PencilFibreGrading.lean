import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # The zero-slot diagonal eigenvalue condition is equivalent to the source eigenvalue condition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (m n : ℕ) (a : ℂ)

/-- The zero-slot diagonal eigenvalue condition is equivalent to the source eigenvalue condition. -/
theorem pencil_fibre_grading (v : V) :
    diag Q m (slot (0 : Fin (m + 1)) v) = a • slot 0 v ↔ Q.S v = a • v := by
  constructor
  · intro h
    have h0 := congrArg (fun u : Fin (m + 1) → V => u (0 : Fin (m + 1))) h
    simpa [diag_eval, slot] using h0
  · intro h
    funext j
    by_cases hj : j = 0
    · subst j
      simpa [diag_eval, slot] using h
    · rw [diag_eval]
      simp [slot, hj]

end BMSZ.Theory.LeviExtension.Effective
