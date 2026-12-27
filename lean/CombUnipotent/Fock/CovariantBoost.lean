import CombUnipotent.Fock.CovariantCircle

/-! # The two real noncompact directions in the determinant cover -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open scoped ComplexConjugate

def hyperbolic (z : ℂ) (t : ℝ) : Mat :=
  !![Complex.cosh t,z * Complex.sinh t;conj z * Complex.sinh t,Complex.cosh t]

theorem boost_det {z : ℂ} (hz : z * conj z = 1) (t : ℝ) :
    (hyperbolic z t).det = 1 := by
  simp [Matrix.det_fin_two,hyperbolic]
  linear_combination Complex.cosh_sq_sub_sinh_sq (t : ℂ) - Complex.sinh t ^ 2 * hz

theorem boost_preserves {z : ℂ} (hz : z * conj z = 1) (t : ℝ) : Preserves (hyperbolic z t) := by
  apply preserves_of_columns <;>
    simp [hyperbolic,← Complex.cosh_conj,← Complex.sinh_conj]
  · linear_combination Complex.cosh_sq_sub_sinh_sq (t : ℂ) - Complex.sinh t ^ 2 * hz
  · linear_combination Complex.sinh t ^ 2 * hz - Complex.cosh_sq_sub_sinh_sq (t : ℂ)
  · ring

def boostCurve (z : ℂ) (hz : z * conj z = 1) (t : ℝ) : cover :=
  sheet (hyperbolic z t) 1 (boost_preserves hz t) one_ne_zero (by rw [boost_det hz,one_pow])

theorem cosh_derivative : HasDerivAt (fun t : ℝ ↦ Complex.cosh t) 0 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have h := (hd.cexp.add hd.neg.cexp).div_const 2
  simp at h
  exact h

theorem sinh_derivative (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ z * Complex.sinh t) z 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have h := ((hd.cexp.sub hd.neg.cexp).div_const 2).const_mul z
  norm_num at h
  exact h

theorem boost_curve (z : ℂ) (hz : z * conj z = 1) : Curve (boostCurve z hz) (boost z) := by
  refine ⟨cover_ext ?_ ?_,?_,?_⟩
  · change hyperbolic z 0 = matrix 1
    rw [map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hyperbolic]
  · rw [map_one]
    rfl
  · intro i j
    change HasDerivAt (fun t ↦ hyperbolic z t i j) _ _
    fin_cases i <;> fin_cases j <;>
      first | exact cosh_derivative | exact sinh_derivative _
  · change HasDerivAt (fun _ ↦ (1 : ℂ)) _ _
    simp [boost,Matrix.trace,Fin.sum_univ_two]
    exact hasDerivAt_const _ _

end BMSZ.UnitaryFock.Covariant
