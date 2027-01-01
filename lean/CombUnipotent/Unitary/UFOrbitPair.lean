import CombUnipotent.Unitary.UFOrbitFixed
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pairing with each invariant vector is constant on the orbit. -/
theorem real_orbit_fixed_inner (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) (z : V) (hz : z ∈ realFixedSpace U) (k : K) : inner ℝ (U k x) z = inner ℝ x z := by
  simpa only [(realFixedSpace_mem U z).mp hz k] using (U k).inner_map_map x z

end BMSZ.Theory.Paper.JAMS
