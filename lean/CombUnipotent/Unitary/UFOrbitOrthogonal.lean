import CombUnipotent.Unitary.UFOrbitPair
import CombUnipotent.Unitary.UFOrbitLevel
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every point of the orbit hull has the same pairing against fixed vectors. -/
theorem realOrbitHull_orthogonal (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) (v : V) (hv : v ∈ realOrbitHull U x) (z : V) (hz : z ∈ realFixedSpace U) : inner ℝ (x - v) z = 0 := by
  have hrange : Set.range (fun k => U k x) ⊆ {v : V | inner ℝ v z = inner ℝ x z} := by
    rintro _ ⟨k, rfl⟩
    exact real_orbit_fixed_inner U x z hz k
  have hconv : convexHull ℝ (Set.range fun k => U k x) ⊆
      {v : V | inner ℝ v z = inner ℝ x z} :=
    convexHull_min hrange (real_inner_level_convex x z)
  have hclosed : IsClosed {v : V | inner ℝ v z = inner ℝ x z} := by
    apply isClosed_eq
    · fun_prop
    · fun_prop
  have hsubset : closure (convexHull ℝ (Set.range fun k => U k x)) ⊆
      {v : V | inner ℝ v z = inner ℝ x z} :=
    closure_minimal hconv hclosed
  change v ∈ closure (convexHull ℝ (Set.range fun k => U k x)) at hv
  have hinner : inner ℝ v z = inner ℝ x z := hsubset hv
  rw [inner_sub_left, hinner, sub_self]

end BMSZ.Theory.Paper.JAMS
