import CombUnipotent.LeviExtension.LineEvaluation
import CombUnipotent.LeviExtension.AxisRetraction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-! # Detection on the localized line -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module MvPolynomial

/-- A homogeneous polynomial is determined by its chart at the filtration parameter one. -/
theorem fibre_homogeneous_zero (p : Plane) (n : ℕ) (hp : p.IsHomogeneous n)
    (h : atFibre p = 0) :
  p = 0 := by
  apply mul_left_cancel₀ inducing_coordinates.nonzero
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_mul, map_zero]
  by_cases hx : x 0 = 0
  · simp [Columns.t, hx]
  · let z := x 1 / x 0
    have e : x 0 • (![1, z] : Fin 2 → ℂ) = x := by
      funext i
      fin_cases i
      · simp
      · change x 0 * z = x 1
        rw [mul_comm]
        exact div_mul_cancel₀ _ hx
    have hz : MvPolynomial.eval ![1, z] p = 0 := by
      rw [← Columns.eval_fibre p z, h]
      simp
    have hz' := hp.eval_smul (x 0) (![1, z] : Fin 2 → ℂ)
    rw [e, hz, mul_zero] at hz'
    rw [hz']

end BMSZ.Theory.LeviExtension.CompactLift
