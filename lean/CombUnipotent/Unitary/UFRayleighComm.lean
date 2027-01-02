import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An old operator applied to the perturbation differs by one commutator. -/
theorem rayleigh_commutator (D : V →ₗ[ℝ] V) (A : V →ₗ[ℝ] V) (t : ℝ) (v : V) :
    A (rayleighStep D t v) = (A v + t • D (A v)) + t • (A (D v) - D (A v)) := by
  simp only [rayleighStep, map_add, map_smul]
  module

end BMSZ.Theory.Paper.JAMS
