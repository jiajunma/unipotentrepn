import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The complex embedding preserves the identity at the base. -/
theorem section_matrix_one (M : ℝ → Matrix ι ι ℝ) (he : M 0 = 1) : Complex.ofRealHom.mapMatrix (M 0) = 1 := by
  rw [he]
  exact map_one _

end BMSZ.Theory.LeviExtension
