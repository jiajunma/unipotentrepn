import CombUnipotent.CountingProof.HeckeGram
import CombUnipotent.CountingProof.HOneFRegular
import CombUnipotent.CountingProof.HOneFAdjoint
import CombUnipotent.CountingProof.HOneFSimilar

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- Inversion conjugates the trace of a finite group matrix. -/
theorem matrix_inverse_trace [Fintype G] (M : G →* Matrix I I ℂ) (g : G) :
    Matrix.trace (M g⁻¹) = star (Matrix.trace (M g)) := by
  rw [← Matrix.trace_conjTranspose]
  symm
  exact trace_unit_intertwine _ _ (finiteGram M) (finiteGram_unit M)
    (finiteGram_adjoint M g)

end BMSZ.Counting.Hecke
