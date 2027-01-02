import CombUnipotent.Unitary.UFSelectionError
import CombUnipotent.Unitary.UFRayleighShiftBound
import CombUnipotent.Unitary.UFRayleighOld
import CombUnipotent.Unitary.UFRayleighShift
import CombUnipotent.Unitary.UFRayleighShiftComm
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One old residual on the normalized perturbation is controlled. -/
theorem rayleigh_joint_old (T : V →ₗ[ℝ] V) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ x, ‖T x‖ ≤ M * ‖x‖) (β t : ℝ) (ht : 0 < t) (htM : t * (M + |β|) ≤ 1 / 2) (v : V) (hv : ‖v‖ = 1) (S : V →ₗ[ℝ] V) (α τ δ : ℝ) (ha : ‖S v - α • v‖ ≤ τ) (he : ‖S (T v) - T (S v)‖ ≤ τ) (hh : 2 * (1 + t * (M + |β|) + t) * τ ≤ δ) : ‖S (rayleighUnit (rayleighStep (rayleighShift T β) t v)) - α • (rayleighUnit (rayleighStep (rayleighShift T β) t v))‖ ≤ δ := by
  have hD : ∀ x, ‖(rayleighShift T β) x‖ ≤ (M + |β|) * ‖x‖ :=
    fun x => rayleigh_shift_bound T β M hT x
  have hcomm :
      ‖(rayleighShift S α) ((rayleighShift T β) v) -
        (rayleighShift T β) ((rayleighShift S α) v)‖ ≤ τ := by
    rw [rayleigh_shift_commutator]
    exact he
  have h := rayleigh_old (rayleighShift T β) (M + |β|) hD t ht htM v hv
    (rayleighShift S α) τ hcomm
  calc
    ‖S (rayleighUnit (rayleighStep (rayleighShift T β) t v)) -
      α • (rayleighUnit (rayleighStep (rayleighShift T β) t v))‖ ≤
        2 * ((1 + t * (M + |β|)) * ‖S v - α • v‖ + t * τ) := by
      simpa only [rayleigh_shift] using h
    _ ≤ δ :=
      rayleigh_joint_error (M + |β|) t τ δ _
        (add_nonneg hM (abs_nonneg _)) ht ha hh

end BMSZ.Theory.Paper.JAMS
