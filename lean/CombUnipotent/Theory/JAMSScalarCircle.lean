import CombUnipotent.Theory.JAMSUnitaryLines
import CombUnipotent.Theory.JAMSCircleWinding
import CombUnipotent.Theory.JAMSCircleWindingProofs
import CombUnipotent.Theory.JAMSCircleWindingIdentities
import CombUnipotent.Theory.JAMSCircleMatrix
import CombUnipotent.Theory.JAMSCircleMatrixProofs
import CombUnipotent.Theory.JAMSCircleMatrixIdentities

/-! # The central one-parameter subgroup in both unitary rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.ScalarCircle

open Analysis UnitaryFock UnitaryFock.Covariant
open scoped ComplexConjugate Real

/-- The matrix winds twice and the phase winds once per coordinate
on the cover. On the ordinary group the phase is constant. -/
def wind (n : ℕ) (t : ℝ) : ℂ := Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I))

def windUnit (n : ℕ) (t : ℝ) : ℂˣ := Units.mk0 (wind n t) (Complex.exp_ne_zero _)

theorem wind_continuous (n : ℕ) : Continuous (wind n) := by
  unfold wind
  fun_prop

theorem wind_two (t : ℝ) : wind 2 t = Complex.exp (2 * ((t : ℂ) * Complex.I)) := by
  simp [wind]

theorem wind_zero (t : ℝ) : wind 0 t = 1 := by simp [wind]

theorem wind_det (n : ℕ) (t : ℝ) : wind n t ^ 2 = wind 2 t ^ n := by
  rw [wind_two]
  exact winding_square n t

theorem wind_derivative : HasDerivAt (wind 2) (2 * Complex.I) 0 := by
  simpa [wind] using! winding_derivative

theorem wind_direction (n : ℕ) : OpenCell.Compact.Direction (windUnit n) := by
  refine ⟨Units.continuous_iff.mpr ⟨wind_continuous n,
    (wind_continuous n).inv₀ fun _ ↦ Complex.exp_ne_zero _⟩, ?_, ?_⟩
  · apply Units.ext
    change wind n 0 = 1
    simp [wind]
  · intro s t
    apply Units.ext
    change wind n (s + t) = wind n s * wind n t
    simpa only [wind, Complex.ofReal_add] using winding_add n s t

def scalarPath (g : GroupLabel) (t : ℝ) : (Signature.Sq g)ˣ :=
  Matrix.GeneralLinearGroup.scalar (Signature.Axis g) (windUnit 2 t)

theorem scalarPath_val (g : GroupLabel) (t : ℝ) :
    (scalarPath g t).val = Matrix.scalar (Signature.Axis g) (wind 2 t) := rfl

theorem scalarPath_direction (g : GroupLabel) :
    OpenCell.Compact.Direction (scalarPath g) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := circle_matrix_continuous (ι := Signature.Axis g)
    exact Units.continuous_iff.mpr ⟨h.comp (wind_continuous 2),
      h.comp ((wind_continuous 2).inv₀ fun _ ↦ Complex.exp_ne_zero _)⟩
  · rw [scalarPath, (wind_direction 2).zero, map_one]
  · intro s t
    rw [scalarPath, (wind_direction 2).add, map_mul]
    rfl

theorem scalar_det (g : GroupLabel) (t : ℝ) :
    (Matrix.scalar (Signature.Axis g) (wind 2 t)).det = wind 2 t ^ (g.2.1 + g.2.2) := by
  rw [scalar_determinant]
  simp [Signature.Axis]

/-- The two coordinates use the same real parameter. This also covers
the empty signature and its two-element cover. -/
theorem lifted_circle (g : GroupLabel) :
    ∃ c : ℝ → ↥(Signature.group g), OpenCell.Compact.Direction c ∧
      (∀ t, Signature.projection g (c t) = Matrix.scalar (Signature.Axis g) (wind 2 t)) ∧
      ∀ t, Signature.scalar g (c t) = wind (if g.1 then g.2.1 + g.2.2 else 0) t := by
  refine Family.lift_unitary_path (scalarPath_direction g)
    (wind_direction (if g.1 then g.2.1 + g.2.2 else 0)) ?_ ?_
  · intro t
    apply Family.unitary_of_metric
    rw [scalarPath_val, scalar_as_smul]
    exact scalar_preserves _ _ (winding_unit 2 t)
  · intro t
    change Signature.Phase g (Matrix.scalar _ (wind 2 t))
      (wind (if g.1 then g.2.1 + g.2.2 else 0) t)
    rw [Signature.Phase, scalar_det]
    split_ifs
    · exact wind_det _ t
    · exact wind_zero t

end BMSZ.Theory.Paper.JAMS.ScalarCircle
