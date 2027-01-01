import CombUnipotent.CountingProof.HeckeGram

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- Translation of a Gram summand. -/
theorem finiteGram_term (M : G →* Matrix I I ℂ) (h g : G) :
    (M h)ᴴ * ((M g)ᴴ * M g) * M h = (M (g * h))ᴴ * M (g * h) := by
  simp only [map_mul, Matrix.conjTranspose_mul, mul_assoc]

end BMSZ.Counting.Hecke
