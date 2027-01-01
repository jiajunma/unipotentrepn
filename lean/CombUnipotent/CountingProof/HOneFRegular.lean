import CombUnipotent.CountingProof.HeckeGram
import CombUnipotent.CountingProof.HOneFSum

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- The averaged form is nonsingular. -/
theorem finiteGram_unit [Fintype G] (M : G →* Matrix I I ℂ) : IsUnit (finiteGram M) := by
  exact (finiteGram_positive M).isUnit

end BMSZ.Counting.Hecke
