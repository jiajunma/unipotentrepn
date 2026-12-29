import CombUnipotent.Theory.JAMSElimination
import CombUnipotent.Theory.JAMSZeroDirection
import CombUnipotent.Theory.JAMSPolar

/-! # One-parameter subgroups for the two matrix division rings -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Elimination

open Matrix Analysis

section Nilpotent

variable {A : Type} [Ring A] [Algebra ℝ A]

theorem scaled_square {x : A} (hx : x * x = 0) (s t : ℝ) :
    (s • x) * (t • x) = 0 := by
  rw [smul_mul_assoc, mul_smul_comm, hx, smul_zero, smul_zero]

def shearPath (x : A) (hx : x * x = 0) (t : ℝ) : Aˣ :=
  unipotent (t • x) (scaled_square hx t t)

theorem shear_direction [TopologicalSpace A] [ContinuousAdd A] [ContinuousNeg A]
    [ContinuousSMul ℝ A] (x : A) (hx : x * x = 0) :
    OpenCell.Compact.Direction (shearPath x hx) := by
  constructor
  · have hc : Continuous (fun t : ℝ ↦ t • x) := continuous_id.smul continuous_const
    exact Units.continuous_iff.mpr ⟨continuous_const.add hc, continuous_const.add hc.neg⟩
  · apply Units.ext
    change (1 : A) + (0 : ℝ) • x = 1
    rw [zero_smul, add_zero]
  · intro s t
    apply Units.ext
    change 1 + (s + t) • x = (1 + s • x) * (1 + t • x)
    rw [square_zero_add _ _ (scaled_square hx s t), add_smul]

theorem shear_time_one (x : A) (hx : x * x = 0) :
    shearPath x hx 1 = unipotent x hx := by
  apply Units.ext
  change 1 + (1 : ℝ) • x = 1 + x
  rw [one_smul]

end Nilpotent

section Diagonal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each diagonal entry moves along its own positive real subgroup. -/
def diagonalPath (R : Type) [Ring R] [Algebra ℝ R] (r : ι → ℝ) (t : ℝ) : GL ι R :=
  Matrix.GeneralLinearGroup.diagonal fun i ↦
    Units.map (algebraMap ℝ R).toMonoidHom
      (Units.mk0 (Real.exp (t * r i)) (Real.exp_pos _).ne')

theorem diagonalPath_val (R : Type) [Ring R] [Algebra ℝ R] (r : ι → ℝ) (t : ℝ) :
    (diagonalPath R r t).val =
      Matrix.diagonal fun i ↦ algebraMap ℝ R (Real.exp (t * r i)) := rfl

theorem diagonal_direction (R : Type) [Ring R] [Algebra ℝ R] [TopologicalSpace R]
    [ContinuousSMul ℝ R] (r : ι → ℝ) :
    OpenCell.Compact.Direction (diagonalPath R r) := by
  constructor
  · have ha := continuous_algebraMap ℝ R
    have he (i : ι) : Continuous (fun t : ℝ ↦ Real.exp (t * r i)) :=
      (continuous_id.mul continuous_const).rexp
    apply Units.continuous_iff.mpr
    exact ⟨(continuous_pi fun i ↦ ha.comp (he i)).matrix_diagonal,
      (continuous_pi fun i ↦ ha.comp ((he i).inv₀ fun t ↦ (Real.exp_pos _).ne')).matrix_diagonal⟩
  · apply Units.ext
    rw [diagonalPath_val, Units.val_one]
    simp
  · intro s t
    apply Units.ext
    simp only [Units.val_mul, diagonalPath_val, Matrix.diagonal_mul_diagonal,
      add_mul, Real.exp_add, map_mul]

/-- The compact group of unit scalars on the separate axes. -/
def diagonalPhase (R : Type) [Ring R] [StarRing R] :
    (ι → _root_.unitary R) →* GL ι R where
  toFun u := Matrix.GeneralLinearGroup.diagonal (fun i ↦ _root_.Unitary.toUnits (u i))
  map_one' := by
    have he : (fun _ : ι ↦ _root_.Unitary.toUnits (1 : _root_.unitary R)) = (1 : ι → Rˣ) :=
      funext fun _ ↦ map_one _
    rw [show (fun i ↦ _root_.Unitary.toUnits ((1 : ι → _root_.unitary R) i)) = 1 from he, map_one]
  map_mul' u v := by
    rw [← map_mul]
    congr 1
    exact funext fun i ↦ map_mul _ (u i) (v i)

theorem phase_continuous (R : Type) [Ring R] [StarRing R] [TopologicalSpace R]
    [ContinuousStar R] : Continuous (diagonalPhase (ι := ι) R) := by
  have h (i : ι) : Continuous (fun u : ι → _root_.unitary R ↦ (u i : R)) :=
    continuous_subtypeVal.comp (continuous_apply i)
  exact Units.continuous_iff.mpr ⟨(continuous_pi h).matrix_diagonal,
    (continuous_pi fun i ↦ (h i).star).matrix_diagonal⟩

end Diagonal

end BMSZ.Theory.Paper.JAMS.Elimination
