import CombUnipotent.Orbit.Eigenflag.EvaluateVector
import CombUnipotent.Orbit.Eigenflag.RegularDeterminant

/-! # Regular matrix entries and the inverse via adjugates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

variable {F : E → V} {G : E → W} {x : V} {y : W}

variable {H : E → V} {z : V}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℂ}

theorem regular_vector.matrix (h : ∀ i j, regular e (fun y ↦ M y i j)) :
    regular_vector e M := by
  intro l
  have he (y : E) : l (M y) = ∑ i, ∑ j, M y i j * l (Matrix.single i j 1) := by
    have hu : M y = ∑ i, ∑ j, M y i j • Matrix.single i j 1 := by
      ext i j
      simp [Matrix.sum_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel]
    exact (congrArg l hu).trans (by simp only [map_sum,map_smul,smul_eq_mul])
  simp only [he]
  exact regular.sum fun i ↦ regular.sum fun j ↦
    (h i j).mul (regular.constant e (l (Matrix.single i j 1)))

theorem regular.adjugate (h : ∀ i j, regular e (fun y ↦ M y i j)) (i j : ι) :
    regular e (fun y ↦ (M y).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply regular.det
  intro k m
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact regular.constant e _
  · simp only [Matrix.updateRow_ne hk]
    exact h k m

/-- The adjugate formula is valid also for the empty index type. -/
theorem regular_vector.matrix_inverse (h : ∀ i j, regular e (fun y ↦ M y i j))
    (h₀ : (M 0).det ≠ 0) : regular_vector e (fun y ↦ (M y)⁻¹) := by
  apply regular_vector.matrix
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((regular.det h).inv h₀).mul (regular.adjugate h i j)

end BMSZ.Orbit.Eigenflag
