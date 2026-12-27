import CombUnipotent.Fock.CovariantInvolution

/-! # Conjugation inverts the phase of the unitary determinant cover -/

noncomputable section

namespace BMSZ.UnitaryFock.Opposition
open Module LinearMap BMSZ.Theory BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate

open Matrix

variable {g : GroupLabel}

def metric (g : GroupLabel) : Sq g := Matrix.diagonal sign

theorem metric_ne_zero (g : GroupLabel) : (metric g).det ≠ 0 := by
  rw [metric,Matrix.det_diagonal,Finset.prod_ne_zero_iff]
  rintro (i|i) _
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

theorem metric_entry (g : GroupLabel) (i j : Axis g) :
    Q g (Pi.single j 1) (Pi.single i 1) = metric g i j := by
  unfold Q
  rw [Fintype.sum_eq_single i]
  · by_cases h : i = j <;> simp [metric,h]
  · intro k h
    simp [h]

theorem metric_eq {A : Sq g} (h : Signature.Unitary g A) :
    (A.map (starRingEnd ℂ))ᵀ * (metric g * A) = metric g := by
  ext i j
  have he := h (Pi.single j 1) (Pi.single i 1)
  rw [metric_entry,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
  rw [← he]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,Matrix.map_apply,Q,Matrix.col_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [metric,Matrix.diagonal_mul,mul_comm]

theorem unitary_det {A : Sq g} (h : Signature.Unitary g A) : A.det * conj A.det = 1 := by
  have he := congrArg Matrix.det (metric_eq h)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_mul] at he
  apply mul_left_cancel₀ (metric_ne_zero g)
  rw [mul_one]
  refine Eq.trans ?_ he
  have hc : conj A.det = (A.map (starRingEnd ℂ)).det := (starRingEnd ℂ).map_det A
  rw [hc]
  ring

theorem scalar_unit (x : group g) : scalar g x * conj (scalar g x) = 1 := by
  have hs := phase_eq x
  unfold Phase at hs
  split at hs
  · have he := unitary_det (form_preserved x)
    rw [← hs,map_pow,← mul_pow,sq_eq_one_iff] at he
    refine he.resolve_right ?_
    rw [Complex.mul_conj]
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [Complex.normSq_nonneg (scalar g x)]
  · rw [hs,map_one,one_mul]

theorem inverse_phase (x : group g) :
    scalar g (involution g x) = (scalar g x)⁻¹ := by
  apply mul_left_cancel₀ (scalar_ne_zero x)
  rw [mul_inv_cancel₀ (scalar_ne_zero x)]
  exact scalar_unit x

end BMSZ.UnitaryFock.Opposition
