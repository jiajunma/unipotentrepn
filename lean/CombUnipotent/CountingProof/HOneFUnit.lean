import CombUnipotent.CountingProof.HeckeGram

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- Each group matrix is a unit. -/
theorem group_matrix_unit (M : G →* Matrix I I ℂ) (g : G) : IsUnit (M g) := by
  exact (Group.isUnit g).map M

end BMSZ.Counting.Hecke
