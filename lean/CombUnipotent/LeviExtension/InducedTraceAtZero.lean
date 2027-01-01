import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The embedded real determinant has base value one. -/
theorem section_det_one (M : ℝ → Matrix ι ι ℝ) (he : M 0 = 1) : ((M 0).det : ℂ) = 1 := by rw [he, Matrix.det_one, Complex.ofReal_one]

end BMSZ.Theory.LeviExtension
