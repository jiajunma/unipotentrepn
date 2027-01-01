import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedTraceAtOne
import CombUnipotent.LeviExtension.InducedTraceTrace
import CombUnipotent.LeviExtension.InducedTraceDet
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The embedded determinant has derivative the real trace at the identity. -/
theorem section_matrix_derivative (M : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (he : M 0 = 1) (hd : ∀ i j, HasDerivAt (fun s => M s i j) (A i j) 0) : HasDerivAt (fun t => ((M t).det : ℂ)) (A.trace : ℂ) 0 := by
  have h := BMSZ.Analysis.Symplectic.Two.Fock.jacobi_one
    (M := fun s => Complex.ofRealHom.mapMatrix (M s))
    (A := Complex.ofRealHom.mapMatrix A) (t := (0 : ℝ))
    (he := section_matrix_one M he)
    (hd := fun i j => (hd i j).ofReal_comp)
  simpa only [section_matrix_det, section_matrix_trace] using h

end BMSZ.Theory.LeviExtension
