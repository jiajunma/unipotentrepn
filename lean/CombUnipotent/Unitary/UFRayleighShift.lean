import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Centering subtracts the scalar multiple of the input. -/
theorem rayleigh_shift (T : V →ₗ[ℝ] V) (β : ℝ) (v : V) :
    (rayleighShift T β) v = T v - β • v := by
  rfl

end BMSZ.Theory.Paper.JAMS
