import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The fixed space is the intersection of the actual fixed equations. -/
theorem realFixedSpace_mem (U : K →* (V ≃ₗᵢ[ℝ] V)) (z : V) :
    z ∈ realFixedSpace U ↔ ∀ k : K, U k z = z := by
  simp only [realFixedSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h k
    exact h k
  · intro h k
    exact h k

end BMSZ.Theory.Paper.JAMS
