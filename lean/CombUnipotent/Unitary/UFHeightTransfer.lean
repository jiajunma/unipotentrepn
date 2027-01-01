import CombUnipotent.Unitary.UFHeightBound
import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Return to the original test with the same radius exponent. -/
theorem compactTestNorm_transfer (C : Subgroup G) (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hr : ∀ g k : G, k ∈ C → H (g*k) = H g) (v : V) (A R : ℝ) (N : ℕ) (hA : 0 ≤ A) (hR : 0 ≤ R) (h : ‖v‖ ≤ A * R ^ N * compactTestNorm U P (subgroupTestHeight C H) a v) : ‖v‖ ≤ (A * (H 1) ^ a) * R ^ N * compactTestNorm U P H a v := by
  calc
    ‖v‖ ≤ A * R ^ N * compactTestNorm U P (subgroupTestHeight C H) a v := h
    _ ≤ A * R ^ N * ((H 1) ^ a * compactTestNorm U P H a v) := by
      exact mul_le_mul_of_nonneg_left
        (compactTestNorm_subgroup_le C U P H a hH ha hP hr v)
        (mul_nonneg hA (pow_nonneg hR N))
    _ = (A * (H 1) ^ a) * R ^ N * compactTestNorm U P H a v := by ring

end BMSZ.Theory.Paper.JAMS
