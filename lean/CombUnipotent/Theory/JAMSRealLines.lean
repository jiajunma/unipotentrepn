import CombUnipotent.Theory.JAMSRealExponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Continuous one-parameter subgroups in real algebras and their tangent vectors -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem real_exp_continuous {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    Continuous (realUnitExp : R → Rˣ) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  apply Units.continuous_iff.mpr
  constructor
  · exact NormedSpace.exp_continuous
  · exact (NormedSpace.exp_continuous : Continuous (NormedSpace.exp : R → R)).comp continuous_neg

theorem real_exp_zero {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    realUnitExp (0 : R) = 1 := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  apply Units.ext
  change NormedSpace.exp (0 : R) = 1
  exact NormedSpace.exp_zero

theorem real_exp_add {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (x : R) (s t :
    ℝ) :
    realUnitExp ((s+t) • x) = realUnitExp (s • x) * realUnitExp (t • x) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  rw [add_smul]
  apply Units.ext
  exact NormedSpace.exp_add_of_commute (((Commute.refl x).smul_left s).smul_right t)

theorem real_exp_deriv {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (x : R) :
    HasDerivAt (fun t : ℝ ↦ (realUnitExp (t • x)).val) x 0 := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  have h : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ R) ((0 : ℝ) • x) := by
    rw [zero_smul]
    exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := R)
  change HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • x)) x 0
  simpa only [Function.comp_def, one_smul, ContinuousLinearMap.id_apply] using
    h.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const x)

theorem direction_coordinate {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {p : ℝ
    → R} {x : R} (h : HasDerivAt p x 0) (L : R →L[ℝ] ℂ) :
    HasDerivAt (fun t ↦ L (p t)) (L x) 0 := by
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

end BMSZ.Theory.Paper.JAMS.Family
