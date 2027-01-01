import CombUnipotent.Unitary.UFMeanPass
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The simultaneous approximation cannot increase a contracted test. -/
theorem compact_mean_test (p : V → ℝ) (hp : Continuous p) (ha : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (w : V) (t : K → ℝ) (x : K → V) (c : ℝ) (y : V) (ht : ∀ k, 0 ≤ t k) (hc : 0 < c) (hm : compactMean t x c y) (hx : ∀ k, p (x k) ≤ p w) : p y ≤ p w := by
  have hgen : ∀ k, p (t k • x k - t k • (0 : V)) ≤ t k * p w + 0 := by
    intro k
    simp only [smul_zero, sub_zero, add_zero]
    rw [hs (t k) (x k) (ht k)]
    exact mul_le_mul_of_nonneg_left (hx k) (ht k)
  have hlim := compact_residual_limit p hp ha hs (0 : V) (p w) 0 t x c y hm hgen
  simp only [smul_zero, sub_zero, add_zero] at hlim
  rw [hs c y hc.le] at hlim
  exact (mul_le_mul_iff_right₀ hc).mp hlim

end BMSZ.Theory.Paper.JAMS
