import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The complex determinant is the embedded real determinant. -/
theorem section_matrix_det (A : Matrix ι ι ℝ) :
    (Complex.ofRealHom.mapMatrix A).det = (A.det : ℂ) := by
  exact (RingHom.map_det Complex.ofRealHom A).symm

end BMSZ.Theory.LeviExtension
