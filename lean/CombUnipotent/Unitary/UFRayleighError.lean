import CombUnipotent.Unitary.UFRayleighComm
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A bounded commutator controls the old unnormalized residual. -/
theorem rayleigh_error (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (A : V →ₗ[ℝ] V) (t : ℝ) (ht : 0 < t) (v : V) (e : ℝ) (he : ‖A (D v) - D (A v)‖ ≤ e) :
    ‖A (rayleighStep D t v)‖ ≤ (1 + t * C) * ‖A v‖ + t * e := by
  rw [rayleigh_commutator]
  have h1 : ‖A v + t • D (A v)‖ ≤ ‖A v‖ + t * ‖D (A v)‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      norm_add_le (A v) (t • D (A v))
  have h2 : ‖(A v + t • D (A v)) + t • (A (D v) - D (A v))‖ ≤
      ‖A v + t • D (A v)‖ + t * ‖A (D v) - D (A v)‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      norm_add_le (A v + t • D (A v)) (t • (A (D v) - D (A v)))
  have hD' := mul_le_mul_of_nonneg_left (hD (A v)) ht.le
  have he' := mul_le_mul_of_nonneg_left he ht.le
  have h3 : ‖(A v + t • D (A v)) + t • (A (D v) - D (A v))‖ ≤
      (‖A v‖ + t * (C * ‖A v‖)) + t * e := by
    linarith
  calc
    ‖(A v + t • D (A v)) + t • (A (D v) - D (A v))‖ ≤
        (‖A v‖ + t * (C * ‖A v‖)) + t * e := h3
    _ = (1 + t * C) * ‖A v‖ + t * e := by ring

end BMSZ.Theory.Paper.JAMS
