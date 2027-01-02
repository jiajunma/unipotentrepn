import CombUnipotent.LeviExtension.InducedHomeLinear
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- A single matrix block depends continuously on the matrix. -/
theorem levi_home_block (l : κ → ℤ) (j : ℤ) : Continuous (leviBlock l j) := by
  obtain ⟨B, hB⟩ := levi_home_linear l j
  have hfun : leviBlock l j = fun p => B p := by
    funext p
    exact (hB p).symm
  rw [hfun]
  exact B.continuous_of_finiteDimensional

end BMSZ.Theory.LeviExtension
