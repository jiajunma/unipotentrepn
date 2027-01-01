import CombUnipotent.CountingProof.HeckeGram
import CombUnipotent.CountingProof.HOneFPositive

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- Positive definiteness of the averaged matrix. -/
theorem finiteGram_positive [Fintype G] (M : G →* Matrix I I ℂ) :
    (finiteGram M).PosDef := by
  unfold finiteGram
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro g hg
  exact matrix_term_positive M g

end BMSZ.Counting.Hecke
