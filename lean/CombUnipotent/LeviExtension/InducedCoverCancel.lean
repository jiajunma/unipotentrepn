import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The half commutator of proportional first entries vanishes. -/
theorem radical_power_proportional (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (x : X) (r t : ℝ) : radicalCorrection X Z hp (r • x) (t • x) = 0 := by
  apply Subtype.ext
  change radicalBracket (r • x.val) (t • x.val) = 0
  have hmul : (r • x.val) * (t • x.val) = (t • x.val) * (r • x.val) := by
    calc
      (r • x.val) * (t • x.val) = r • (t • (x.val * x.val)) := by
        rw [smul_mul_assoc, mul_smul_comm]
      _ = t • (r • (x.val * x.val)) := by
        exact smul_comm r t (x.val * x.val)
      _ = (t • x.val) * (r • x.val) := by
        rw [smul_mul_assoc, mul_smul_comm]
  simp only [radicalBracket, hmul, sub_self, smul_zero]

end BMSZ.Theory.LeviExtension
