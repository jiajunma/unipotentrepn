import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous linear lower bound passes to a closed convex hull. -/
theorem closed_hull_lower (x : K → V) (z : V) (hz : z ∈ closure (convexHull ℝ (Set.range x))) (L : V →L[ℝ] ℝ) (d : ℝ) (hl : ∀ k, d ≤ L (x k)) : d ≤ L z := by
  have hclosed : IsClosed {y : V | d ≤ L y} :=
    isClosed_le continuous_const L.continuous
  have hconv : Convex ℝ {y : V | d ≤ L y} := by
    rintro a ha b hb s t hs ht hst
    change d ≤ L a at ha
    change d ≤ L b at hb
    change d ≤ L (s • a + t • b)
    simp only [map_add, map_smul, smul_eq_mul]
    have hd : d = s * d + t * d := by
      rw [← add_mul, hst, one_mul]
    rw [hd]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hs)
      (mul_le_mul_of_nonneg_left hb ht)
  have hrange : Set.range x ⊆ {y : V | d ≤ L y} := by
    rintro _ ⟨k, rfl⟩
    exact hl k
  exact closure_minimal (convexHull_min hrange hconv) hclosed hz

end BMSZ.Theory.Paper.JAMS
