import CombUnipotent.Symmetric.MarkedPlaneModel
import CombUnipotent.Symmetric.MarkedMatrixVelocity
import CombUnipotent.Symmetric.MarkedMatrixUnit
import CombUnipotent.Symmetric.MarkedRootVector
import CombUnipotent.Symmetric.MarkedMatrixTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds and identities for the two-plane action -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

theorem unitPair_bounds {a b : ℂ} (h : unitPair a b) :
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 := by
  unfold unitPair at h
  have hre := congrArg Complex.re h
  have hsum : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    simpa only [Complex.add_re, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.one_re] using hre
  constructor
  · nlinarith [sq_nonneg ‖b‖, norm_nonneg a]
  · nlinarith [sq_nonneg ‖a‖, norm_nonneg b]

theorem compact_unitPair_of_bounds (bound : ∀ a b, unitPair a b → ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1) :
    IsCompact {z : ℂ × ℂ | unitPair z.1 z.2} := by
  have hclosed : IsClosed {z : ℂ × ℂ | unitPair z.1 z.2} := by
    change IsClosed {z : ℂ × ℂ | z.1 * conj z.1 + z.2 * conj z.2 = 1}
    apply isClosed_eq _ continuous_const
    exact (continuous_fst.mul (Complex.continuous_conj.comp continuous_fst)).add
      (continuous_snd.mul (Complex.continuous_conj.comp continuous_snd))
  refine ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset hclosed ?_
  intro z hz
  have hb := bound z.1 z.2 hz
  constructor
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hb.1
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hb.2

theorem plane_outside {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (a b : ℂ) :
    planeAct B i j a b (B k) = B k := by
  simp [planeAct, matrixUnit_apply, hi, hi.symm, hj, hj.symm]

theorem plane_cancel_of_mul {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (i j : Fin n) {a b : ℂ} (h : unitPair a b)
    (hm : ∀ r s t w, planeAct B i j r s * planeAct B i j t w = planeAct B i j (r * t - s * conj w) (r * w + s * conj t)) :
    planeAct B i j a b * planeAct B i j (conj a) (-b) = 1 := by
  have h1 : a * conj a - b * conj (-b) = 1 := by
    rw [map_neg, mul_neg, sub_neg_eq_add]
    simpa [unitPair] using h
  have h2 : a * (-b) + b * conj (conj a) = 0 := by
    rw [starRingEnd_self_apply]
    ring
  rw [hm, h1, h2]
  simp [planeAct]

theorem plane_intertwines {V : Type*} [AddCommGroup V] [Module ℂ V] (J : V →ₗ⋆[ℂ] V) (v w : V)
    (h : J v = w) (k : J w = -v) (a b : ℂ) :
    J (a • v - conj b • w) = b • v + conj a • w ∧ J (b • v + conj a • w) = -(a • v - conj b • w) := by
  constructor
  · simp only [map_sub, map_smulₛₗ, h, k, starRingEnd_self_apply, smul_neg]
    abel
  · simp only [map_add, map_smulₛₗ, h, k, starRingEnd_self_apply, smul_neg]
    abel

end BMSZ.Counting.Symmetric.Marked.Cartan
