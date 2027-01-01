import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The residual bound is a closed condition. -/
theorem compact_residual_closed (p : V → ℝ) (hp : Continuous p) (u : V) (C E : ℝ) : IsClosed (compactResidual p u C E) := by
  rw [compactResidual]
  exact isClosed_le
    (hp.comp (continuous_snd.sub (continuous_fst.smul continuous_const)))
    ((continuous_fst.mul continuous_const).add continuous_const)

end BMSZ.Theory.Paper.JAMS
