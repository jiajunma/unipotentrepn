import CombUnipotent.Analysis.OpenCellRallisFactors
import CombUnipotent.Theory.MixedParameterScalarSlots

/-! # Reflections on the real Siegel block -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Matrix

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- A scalar on a single real axis. -/
def axis (i : ι) : ℝˣ →* GL ι ℝ :=
  GeneralLinearGroup.diagonal.comp (MonoidHom.mulSingle (fun _ : ι ↦ ℝˣ) i)

theorem axis_det (i : ι) (x : ℝˣ) : (axis i x).val.det = (x : ℝ) := by
  change (diagonal fun j ↦ ((Pi.mulSingle (M := fun _ : ι ↦ ℝˣ) i x j) : ℝ)).det = _
  rw [det_diagonal,Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.mulSingle_eq_of_ne h]
  · simp

theorem sign_axis (i : ι) : GLUnitary.signDet ι (axis i (-1)) = -1 := by
  simp [GLUnitary.signDet_apply,axis_det]

private def swapBlock (i j : ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ if Equiv.swap i j a = b then 1 else 0

private theorem swap_squared (i j : ι) : swapBlock i j * swapBlock i j = 1 := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (Equiv.swap i j a)]
  · simp [swapBlock,Matrix.one_apply]
  · intro c _ h
    simp [swapBlock,Ne.symm h]
  · simp

private def swapUnit (i j : ι) : GL ι ℝ :=
  ⟨swapBlock i j,swapBlock i j,swap_squared i j,swap_squared i j⟩

private theorem swap_axis (i j : ι) (x : ℝˣ) :
    swapUnit i j * axis j x = axis i x * swapUnit i j := by
  apply Units.ext
  change swapBlock i j * diagonal _ = diagonal _ * swapBlock i j
  ext a b
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases e : Equiv.swap i j a = b
  · subst b
    by_cases h : a = i
    · subst a
      simp [swapBlock]
    · have hm : Equiv.swap i j a ≠ j :=
        fun e ↦ h ((Equiv.swap i j).injective (e.trans (Equiv.swap_apply_left _ _).symm))
      simp [swapBlock,Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne hm]
  · simp [swapBlock,e]

theorem axis_equal (χ : GL ι ℝ →* ℂ) (i j : ι) (x : ℝˣ) :
    χ (axis i x) = χ (axis j x) := by
  have h := congrArg χ (swap_axis i j x)
  rw [map_mul,map_mul,mul_comm] at h
  exact mul_right_cancel₀ ((Group.isUnit _).map χ).ne_zero h.symm

end BMSZ.Theory.SiegelCharacter
