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

/-! # Columns and tangent directions of the two-plane action -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

theorem unitPair_inv {a b : ℂ} (h : unitPair a b) :
    unitPair (conj a) (-b) := by
  unfold unitPair at h ⊢
  rw [map_neg, starRingEnd_self_apply, neg_mul_neg, mul_comm (conj a) a]
  exact h

theorem rotation_derivatives (u : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) 0 0 ∧ HasDerivAt (fun t : ℝ ↦ u * (Real.sin t : ℂ)) u 0 := by
  constructor
  · simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  · simpa using ((Real.hasDerivAt_sin 0).ofReal_comp).const_mul u

theorem plane_second {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    {i j : Fin n} (h : i ≠ j) (a b : ℂ) :
    planeAct B i j a b (B j) = b • B i + conj a • B j := by
  simp [planeAct, matrixUnit_apply, Finsupp.single_apply, h, h.symm, sub_smul] <;> abel

theorem plane_continuous {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (i j : Fin n) :
    Continuous fun z : ℂ × ℂ ↦ LinearMap.toMatrix B B (planeAct B i j z.1 z.2) := by
  apply continuous_matrix
  intro k l
  simp only [← entry_matrix B, planeAct, entry_add, entry_sub, entry_smul]
  fun_prop

theorem plane_derivative {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (i j : Fin n) {a b : ℝ → ℂ} {u : ℂ} (ha : HasDerivAt a 0 0)
    (hb : HasDerivAt b u 0) (v : V) (ℓ : Dual ℂ V) :
    HasDerivAt (fun t ↦ ℓ (planeAct B i j (a t) (b t) v)) (ℓ (planeDir B i j u v)) 0 := by
  simp only [planeAct, planeDir, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_add, map_sub, map_smul,
    smul_eq_mul]
  have h0 := hasDerivAt_const (0 : ℝ) (ℓ v)
  have h1 := h0.add ((ha.sub_const 1).mul_const (ℓ (matrixUnit B i i v)))
  have h2 := h1.add (hb.mul_const (ℓ (matrixUnit B i j v)))
  have h3 := h2.sub (hb.star.mul_const (ℓ (matrixUnit B j i v)))
  have h4 := h3.add ((ha.star.sub_const 1).mul_const (ℓ (matrixUnit B j j v)))
  simp only [star_zero, zero_mul, zero_add, add_zero] at h4
  exact h4

theorem plane_span {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    (i j : Fin n) (W : Submodule ℂ (End ℂ V)) (hr : planeDir B i j 1 ∈ W)
    (hi : planeDir B i j Complex.I ∈ W) :
    matrixUnit B i j ∈ W ∧ matrixUnit B j i ∈ W := by
  simp only [planeDir, map_one, one_smul] at hr
  simp only [planeDir, Complex.conj_I, neg_smul, sub_neg_eq_add] at hi
  have hs := W.smul_mem (-Complex.I) hi
  simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hs
  have half (X : End ℂ V) (hx : X + X ∈ W) : X ∈ W := by
    rw [← two_smul ℂ X] at hx
    have h := W.smul_mem (2 : ℂ)⁻¹ hx
    rw [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h
    exact h
  constructor
  · apply half
    have h := W.add_mem hs hr
    rw [show matrixUnit B i j + matrixUnit B j i +
        (matrixUnit B i j - matrixUnit B j i) =
        matrixUnit B i j + matrixUnit B i j by abel] at h
    exact h
  · apply half
    have h := W.sub_mem hs hr
    rw [show matrixUnit B i j + matrixUnit B j i -
        (matrixUnit B i j - matrixUnit B j i) =
        matrixUnit B j i + matrixUnit B j i by abel] at h
    exact h

theorem root_mem_of_scale {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (C : Basis (Fin n) ℂ V) {i j : Fin n} (hij : i ≠ j) (t : Fin n → ℂˣ)
    (ht : ∀ k, C k = (t k : ℂ) • B k) (W : Submodule ℂ (End ℂ V)) (h : matrixUnit C i j ∈ W)
    {f : End ℂ V} (hf : RootVector B (root B i j) f) :
    f ∈ W := by
  obtain ⟨c, _, rfl⟩ := (root_vector_iff B hij f).mp hf
  apply W.smul_mem
  have he : matrixUnit B i j = ((t j : ℂ) / (t i : ℂ)) • matrixUnit C i j := by
    apply C.ext
    intro k
    rw [LinearMap.smul_apply]
    by_cases hk : k = j
    · subst k
      rw [matrixUnit_self C, ht j, map_smul, matrixUnit_self B, ht i,
        smul_smul, div_mul_cancel₀ _ (t i).ne_zero]
    · conv_lhs => rw [ht k, map_smul]
      simp [matrixUnit_apply, Finsupp.single_apply, hk, Ne.symm hk]
  rw [he]
  exact W.smul_mem _ h

theorem plane_isometry {V : Type*} [AddCommGroup V] [Module ℂ V] (Q : Orbit.Hermitian V)
    (v w : V) (ho : Q.B v w = 0) (he : Q.B w w = Q.B v v) {a b : ℂ} (h : unitPair a b) :
    Q.B (a • v - conj b • w) (a • v - conj b • w) = Q.B v v ∧
      Q.B (a • v - conj b • w) (b • v + conj a • w) = 0 ∧
      Q.B (b • v + conj a • w) (b • v + conj a • w) = Q.B v v := by
  have how : Q.B w v = 0 := Q.swap_zero ho
  unfold unitPair at h
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (a * conj a + b * conj b) * Q.B v v := by
        simp only [sub_eq_add_neg, ← neg_smul, Q.add, Q.add_right, Q.smul,
          Q.smul_right, ho, how, he, map_neg, starRingEnd_self_apply,
          mul_zero, add_zero, zero_add]
        ring
      _ = Q.B v v := by rw [h, one_mul]
  · simp only [sub_eq_add_neg, ← neg_smul, Q.add, Q.add_right, Q.smul,
      Q.smul_right, ho, how, he, starRingEnd_self_apply, mul_zero,
      add_zero, zero_add]
    ring
  · calc
      _ = (a * conj a + b * conj b) * Q.B v v := by
        simp only [Q.add, Q.add_right, Q.smul, Q.smul_right, ho, how, he,
          starRingEnd_self_apply, mul_zero, add_zero, zero_add]
        ring
      _ = Q.B v v := by rw [h, one_mul]

theorem plane_orthogonal {V : Type*} [AddCommGroup V] [Module ℂ V] (Q : Orbit.Hermitian V)
    (v w x : V) (hv : Q.B v x = 0) (hw : Q.B w x = 0) (a b : ℂ) :
    Q.B (a • v - conj b • w) x = 0 ∧ Q.B (b • v + conj a • w) x = 0 := by
  change Q.left x v = 0 at hv
  change Q.left x w = 0 at hw
  change Q.left x (a • v - conj b • w) = 0 ∧
    Q.left x (b • v + conj a • w) = 0
  constructor
  · rw [map_sub, map_smul, map_smul, hv, hw, smul_zero, smul_zero, sub_zero]
  · rw [map_add, map_smul, map_smul, hv, hw, smul_zero, smul_zero, zero_add]

end BMSZ.Counting.Symmetric.Marked.Cartan
