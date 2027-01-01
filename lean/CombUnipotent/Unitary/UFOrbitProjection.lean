import CombUnipotent.Unitary.UFOrbitMinimum
import CombUnipotent.Unitary.UFOrbitInvariant
import CombUnipotent.Unitary.UFOrbitOrthogonal
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Projection onto all fixed vectors belongs to the closed convex hull of the orbit. -/
theorem realOrbitHull_projection [CompleteSpace V] (U : K →* (V ≃ₗᵢ[ℝ] V)) [CompleteSpace (realFixedSpace U)] (x : V) : (realFixedSpace U).starProjection x ∈ realOrbitHull U x := by
  obtain ⟨v, hv, hmin⟩ := realOrbitHull_minimum U x
  have hvf : v ∈ realFixedSpace U :=
    realOrbitHull_minimum_fixed U x v hv hmin
  have horth : ∀ z ∈ realFixedSpace U, inner ℝ (x - v) z = 0 :=
    fun z hz => realOrbitHull_orthogonal U x v hv z hz
  have hproj : (realFixedSpace U).starProjection x = v :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hvf horth
  rw [hproj]
  exact hv

end BMSZ.Theory.Paper.JAMS
