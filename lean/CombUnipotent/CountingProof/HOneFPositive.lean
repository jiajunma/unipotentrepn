import CombUnipotent.CountingProof.HeckeGram
import CombUnipotent.CountingProof.HOneFUnit

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- Every translated Gram matrix is positive definite. -/
theorem matrix_term_positive (M : G →* Matrix I I ℂ) (g : G) : ((M g)ᴴ * M g).PosDef := by
  apply Matrix.PosDef.conjTranspose_mul_self (M g)
  exact Matrix.mulVec_injective_of_isUnit (group_matrix_unit M g)

end BMSZ.Counting.Hecke
