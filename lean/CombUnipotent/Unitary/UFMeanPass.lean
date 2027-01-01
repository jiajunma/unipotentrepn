import CombUnipotent.Unitary.UFMeanClosed
import CombUnipotent.Unitary.UFMeanConvex
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A common closed convex bound passes to the simultaneous pair. -/
theorem compact_residual_limit (p : V → ℝ) (hp : Continuous p) (ha : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (u : V) (C E : ℝ) (t : K → ℝ) (x : K → V) (c : ℝ) (y : V) (hm : compactMean t x c y) (h : ∀ k, p (t k • x k - t k • u) ≤ t k * C + E) : p (c • y - c • u) ≤ c*C+E := by
  have hsub : Set.range (fun k => (t k, t k • x k)) ⊆ compactResidual p u C E := by
    rintro _ ⟨k, rfl⟩
    exact h k
  have hconv := convexHull_min hsub (compact_residual_convex p ha hs u C E)
  have hcl := closure_minimal hconv (compact_residual_closed p hp u C E)
  exact hcl hm

end BMSZ.Theory.Paper.JAMS
