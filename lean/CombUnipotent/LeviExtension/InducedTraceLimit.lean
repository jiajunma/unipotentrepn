import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedTraceJacobi
import CombUnipotent.LeviExtension.InducedTraceAtZero
import CombUnipotent.LeviExtension.InducedTraceSlope
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The embedded determinant gives the trace limit. -/
theorem section_det_jet (M : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (he : M 0 = 1) (hd : ∀ i j, HasDerivAt (fun s => M s i j) (A i j) 0) : sectionJet (fun t => ((M t).det : ℂ)) 1 (A.trace : ℂ) := by
  exact section_complex_jet (fun t => ((M t).det : ℂ)) (A.trace : ℂ)
    (section_matrix_derivative M A he hd) (section_det_one M he)

end BMSZ.Theory.LeviExtension
