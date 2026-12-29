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

/-! # Algebra of the two-plane action -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

theorem unitPair_mul {a b c d : ℂ} (h : unitPair a b) (k : unitPair c d) :
    unitPair (a * c - b * conj d) (a * d + b * conj c) := by
  unfold unitPair at h k ⊢
  calc
    _ = (a * conj a + b * conj b) * (c * conj c + d * conj d) := by
      simp only [map_sub, map_add, map_mul, starRingEnd_self_apply]
      ring
    _ = 1 * 1 := by rw [h, k]
    _ = 1 := one_mul 1

theorem unitPair_rotation {u : ℂ} (hu : u * conj u = 1) (t : ℝ) :
    unitPair (Real.cos t : ℂ) (u * (Real.sin t : ℂ)) := by
  unfold unitPair
  simp only [map_mul, Complex.conj_ofReal]
  calc
    (Real.cos t : ℂ) * (Real.cos t : ℂ) + (u * (Real.sin t : ℂ)) * (conj u * (Real.sin t : ℂ)) =
        u * conj u * ((Real.sin t : ℂ) * (Real.sin t : ℂ)) + (Real.cos t : ℂ) * (Real.cos t : ℂ) := by
      ring
    _ = 1 * ((Real.sin t : ℂ) * (Real.sin t : ℂ)) + (Real.cos t : ℂ) * (Real.cos t : ℂ) := by
      rw [hu]
    _ = 1 := by
      rw [← pow_two, ← pow_two, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_add, Real.sin_sq_add_cos_sq, Complex.ofReal_one]

theorem plane_first {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    {i j : Fin n} (h : i ≠ j) (a b : ℂ) :
    planeAct B i j a b (B i) = a • B i - conj b • B j := by
  simp [planeAct, matrixUnit_apply, h, h.symm, sub_smul] <;> abel

theorem plane_mul_of_columns {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) {i j : Fin n}
    (fi : ∀ a b, planeAct B i j a b (B i) = a • B i - conj b • B j)
    (fj : ∀ a b, planeAct B i j a b (B j) = b • B i + conj a • B j)
    (fo : ∀ k, k ≠ i → k ≠ j → ∀ a b, planeAct B i j a b (B k) = B k) (a b c d : ℂ) :
    planeAct B i j a b * planeAct B i j c d = planeAct B i j (a * c - b * conj d) (a * d + b * conj c) := by
  apply B.ext
  intro k
  rw [Module.End.mul_apply]
  by_cases hki : k = i
  · subst k
    simp only [fi, fj, map_sub, map_smul, map_add, map_mul, starRingEnd_self_apply]
    module
  · by_cases hkj : k = j
    · subst k
      simp only [fi, fj, map_sub, map_smul, map_add, map_mul, starRingEnd_self_apply]
      module
    · rw [fo k hki hkj, fo k hki hkj, fo k hki hkj]

end BMSZ.Counting.Symmetric.Marked.Cartan
