import CombUnipotent.Fock.CovariantCover

/-! # The two lifted rotations and their real derivatives -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open scoped ComplexConjugate

/-- Both coordinates of the actual cover are specified in the real
tangent test at the identity. -/
def Curve (γ : ℝ → cover) (X : Mat) : Prop :=
  γ 0 = 1 ∧
  (∀ i j, HasDerivAt (fun t ↦ matrix (γ t) i j) (X i j) 0) ∧
  HasDerivAt (fun t ↦ phase (γ t)) (X.trace / 2) 0

theorem preserves_of_columns (g : Mat)
    (h₁ : g 0 0 * conj (g 0 0) - g 1 0 * conj (g 1 0) = 1)
    (h₂ : g 0 1 * conj (g 0 1) - g 1 1 * conj (g 1 1) = -1)
    (h₃ : g 0 0 * conj (g 0 1) - g 1 0 * conj (g 1 1) = 0) : Preserves g := by
  intro v w
  have h₄ := congrArg (starRingEnd ℂ) h₃
  simp only [map_zero,map_sub,map_mul,starRingEnd_self_apply] at h₄
  simp only [act,form,pair,bar,map_add,map_mul]
  linear_combination (v.1 * conj w.1) * h₁ + (v.2 * conj w.2) * h₂ +
    (v.1 * conj w.2) * h₃ + (v.2 * conj w.1) * h₄

def signedI (e : Bool) : ℂ := if e then -Complex.I else Complex.I

def character (a : ℂ) (t : ℝ) : ℂ := Complex.exp (a * t)

theorem character_derivative (a : ℂ) : HasDerivAt (character a) a 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul a).cexp
  simp at h
  exact h

theorem character_half (a : ℂ) (t : ℝ) : character (a/2) t ^ 2 = character a t := by
  unfold character
  rw [pow_two,← Complex.exp_add]
  congr 1
  ring

theorem circle_unit (e : Bool) (t : ℝ) :
    character (signedI e) t * conj (character (signedI e) t) = 1 := by
  unfold character
  rw [← Complex.exp_conj,← Complex.exp_add]
  cases e <;> simp [signedI]

def turn (e : Bool) (t : ℝ) : Mat :=
  if e then !![1,0;0,character (signedI e) t] else !![character (signedI e) t,0;0,1]

theorem turn_preserves (e : Bool) (t : ℝ) : Preserves (turn e t) := by
  apply preserves_of_columns <;> cases e <;> simp [turn,circle_unit]

theorem turn_det (e : Bool) (t : ℝ) : character (signedI e / 2) t ^ 2 = (turn e t).det := by
  rw [character_half]
  cases e <;> simp [turn,Matrix.det_fin_two]

def circleCurve (e : Bool) (t : ℝ) : cover :=
  sheet (turn e t) (character (signedI e / 2) t) (turn_preserves e t)
    (Complex.exp_ne_zero _) (turn_det e t)

theorem circle_curve (e : Bool) : Curve (circleCurve e) (Complex.I • diagonal e) := by
  refine ⟨cover_ext ?_ ?_,?_,?_⟩
  · change turn e 0 = matrix 1
    rw [map_one]
    ext i j
    cases e <;> fin_cases i <;> fin_cases j <;> simp [turn,character]
  · simp [circleCurve,phase_sheet,character]
  · intro i j
    cases e <;> fin_cases i <;> fin_cases j <;>
      simp [circleCurve,matrix_sheet,turn,diagonal,signedI] <;>
      first | exact character_derivative _ | exact hasDerivAt_const _ _
  · change HasDerivAt (character (signedI e / 2)) _ _
    convert character_derivative (signedI e / 2) using 1
    cases e <;> simp [signedI,diagonal,Matrix.trace,Fin.sum_univ_two]

end BMSZ.UnitaryFock.Covariant
