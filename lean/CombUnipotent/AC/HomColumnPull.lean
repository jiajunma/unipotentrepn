import CombUnipotent.AC.HomPoints
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomAxes
import CombUnipotent.Theory.GoodIntegralOscillatorMotionEvaluate

/-! # The inverse action on equal signs and the null product -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Analysis.SectionTen.Moment
open MvPolynomial

/-- On polynomial points the equal-sign summation uses the inverse matrix. -/
theorem column_pull {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (h : blocks t) (i : Fin N) (a : Fin n) :
  Motion.substitute (cols s t h) z (i,a) =
        if sameSign s t (i,a) then ∑ b, direct t h⁻¹ a b * z (i,b)
        else ∑ b, direct t h b a * z (i,b) := by
  change (∑ u, (if sameSign s t (i,a) then
      along (Equiv.refl (Fin N × Fin n)) (contragredient t h) u (i,a)
    else along (Equiv.refl (Fin N × Fin n)) (direct t h) u (i,a)) * z u) = _
  by_cases hs : sameSign s t (i,a) = true
  · simp only [if_pos hs]
    exact along_apply (Equiv.refl (Fin N × Fin n)) (contragredient t h) i a z
  · simp only [if_neg hs]
    exact along_apply (Equiv.refl (Fin N × Fin n)) (direct t h) i a z

/-- The vanishing of the large moment tests implies AB is zero. -/
theorem zero_product {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ)
    (hz : ∀ u : Coordinate (AxisSpace N),
      eval z (quadratic (toSmall s t) (toLarge s t) u) = 0) :
  pointA s t z * pointB s t z = 0 := by
  apply Matrix.toLin'.injective
  rw [map_zero, Matrix.toLin'_mul]
  change (toLarge s t z).comp (toSmall s t z) = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro u
  rw [← quadratic_eval (toSmall s t) (toLarge s t) u z, MvPolynomial.aeval_eq_eval]
  exact hz u

end BMSZ.AC.TypeA.HomNull
