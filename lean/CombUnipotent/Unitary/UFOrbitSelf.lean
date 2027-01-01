import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The given vector belongs to its own orbit hull. -/
theorem realOrbitHull_self (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) : x ∈ realOrbitHull U x := by
  show x ∈ closure (convexHull ℝ (Set.range fun k => U k x))
  apply subset_closure
  apply subset_convexHull
  exact ⟨1, by simp⟩

end BMSZ.Theory.Paper.JAMS
