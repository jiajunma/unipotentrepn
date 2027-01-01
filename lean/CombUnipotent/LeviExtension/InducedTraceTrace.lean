import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The complex matrix trace is the embedded real trace. -/
theorem section_matrix_trace (A : Matrix ι ι ℝ) : (Complex.ofRealHom.mapMatrix A).trace = (A.trace : ℂ) := by
  change (∑ i, (A i i : ℂ)) = ((∑ i, A i i : ℝ) : ℂ)
  rw [Complex.ofReal_sum]

end BMSZ.Theory.LeviExtension
