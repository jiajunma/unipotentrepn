import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import CombUnipotent.Unitary.UFPowerLower
import CombUnipotent.Unitary.UFPowerLevel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sum of all evaluations bounds the mass times the cover size. -/
theorem compact_peak_total (x : K → V) (z : V) (hz : z ∈ closure (convexHull ℝ (Set.range x))) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (r : ℝ) (hr : 0 ≤ r) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) (m : ℕ) (F : K → V →L[ℝ] ℝ) (c : ℝ) (hf : ∀ h ∈ s, ∀ k, F h (x k) = b (h⁻¹*k) ^ m) (hc : ∀ h ∈ s, F h z = c) : r^m ≤ (s.card : ℝ) * c := by
  classical
  have hsum_apply (t : Finset K) (v : V) :
      (∑ h ∈ t, F h) v = ∑ h ∈ t, F h v := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        change F a v + (∑ h ∈ t, F h) v = F a v + ∑ h ∈ t, F h v
        rw [ih]
  have hl : ∀ k, r ^ m ≤ (∑ h ∈ s, F h) (x k) := by
    intro k
    rw [hsum_apply s (x k)]
    calc
      r ^ m ≤ ∑ h ∈ s, b (h⁻¹ * k) ^ m :=
        compact_peak_sum b h₀ r hr s hcov m k
      _ = ∑ h ∈ s, F h (x k) := by
        apply Finset.sum_congr rfl
        intro h hh
        exact (hf h hh k).symm
  have hlow := closed_hull_lower x z hz (∑ h ∈ s, F h) (r ^ m) hl
  have hval : (∑ h ∈ s, F h) z = (s.card : ℝ) * c := by
    rw [hsum_apply s z]
    calc
      ∑ h ∈ s, F h z = ∑ _h ∈ s, c := by
        apply Finset.sum_congr rfl
        intro h hh
        exact hc h hh
      _ = (s.card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [hval] at hlow
  exact hlow

end BMSZ.Theory.Paper.JAMS
