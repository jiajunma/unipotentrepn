import CombUnipotent.Unitary.UFRayleighTestScale
import CombUnipotent.Unitary.UFRayleighSize
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A controlled operator preserves smallness of the old test. -/
theorem rayleigh_test (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (t : ℝ) (ht : 0 < t) (htC : t * C ≤ 1 / 2) (v : V) (hv : ‖v‖ = 1) (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hS : ∀ (a : ℝ) (x : V), 0 < a → p (a • x) = a * p x) (ha : ∀ x y, p (x + y) ≤ p x + p y) (K : ℝ) (hK : p (D v) ≤ K * p v) : p (rayleighUnit (rayleighStep D t v)) ≤ 2 * ((1 + t * K) * p v) := by
  have hsize := rayleigh_size D C hD t ht htC v hv
  have hscale : p (rayleighUnit (rayleighStep D t v)) ≤
      2 * p (rayleighStep D t v) :=
    rayleigh_test_scale p hp hS (rayleighStep D t v) hsize.1
  have hsum : p (rayleighStep D t v) ≤ p v + p (t • D v) := by
    change p (v + t • D v) ≤ p v + p (t • D v)
    exact ha v (t • D v)
  have hsmul : p (t • D v) = t * p (D v) := hS t (D v) ht
  rw [hsmul] at hsum
  have hmul : t * p (D v) ≤ t * (K * p v) :=
    mul_le_mul_of_nonneg_left hK (le_of_lt ht)
  have hpre : p (rayleighStep D t v) ≤ (1 + t * K) * p v := by
    linarith
  exact hscale.trans
    (mul_le_mul_of_nonneg_left hpre (show (0 : ℝ) ≤ 2 by norm_num))

end BMSZ.Theory.Paper.JAMS
