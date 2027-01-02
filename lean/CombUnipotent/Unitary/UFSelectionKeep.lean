import CombUnipotent.Unitary.UFSelectionTest
import CombUnipotent.Unitary.UFRayleighShiftBound
import CombUnipotent.Unitary.UFRayleighShiftTest
import CombUnipotent.Unitary.UFRayleighTest
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The seminorm on the perturbed unit vector is controlled. -/
theorem rayleigh_joint_keep (T : V →ₗ[ℝ] V) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ x, ‖T x‖ ≤ M * ‖x‖) (β t : ℝ) (ht : 0 < t) (htM : t * (M + |β|) ≤ 1 / 2) (v : V) (hv : ‖v‖ = 1) (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (ha : ∀ x y, p (x + y) ≤ p x + p y) (hs : ∀ (s : ℝ) (x : V), p (s • x) = |s| * p x) (K : ℝ) (hK : 0 ≤ K) (hpT : ∀ x, p (T x) ≤ K * p x) (τ δ : ℝ) (hvτ : p v ≤ τ) (hh : 2 * (1 + t * (K + |β|)) * τ ≤ δ) : p (rayleighUnit (rayleighStep (rayleighShift T β) t v)) ≤ δ := by
  have hS : ∀ (a : ℝ) (x : V), 0 < a → p (a • x) = a * p x := by
    intro a x ha
    rw [hs a x, abs_of_pos ha]
  have hD : ∀ x, ‖(rayleighShift T β) x‖ ≤ (M + |β|) * ‖x‖ :=
    fun x => rayleigh_shift_bound T β M hT x
  have hpD : p ((rayleighShift T β) v) ≤ (K + |β|) * p v :=
    rayleigh_shift_test T β p ha hs K hpT v
  exact (rayleigh_test (rayleighShift T β) (M + |β|) hD t ht htM v hv p hp hS ha
    (K + |β|) hpD).trans
    (rayleigh_joint_test (K + |β|) t τ δ (p v)
      (add_nonneg hK (abs_nonneg β)) ht hvτ hh)

end BMSZ.Theory.Paper.JAMS
