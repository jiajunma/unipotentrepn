import CombUnipotent.AC.HomPoints
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomAxes
import CombUnipotent.Theory.GoodIntegralOscillatorMotionEvaluate

/-! # Source substitutions in the two signature blocks -/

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

/-- At an equal-sign site the substituted value uses the B matrix. -/
theorem equal_column {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (h : blocks t) (i : Fin N) (a : Fin n) (he : s i = t a) :
  (direct t h * pointB s t z) a i = ∑ b, direct t h a b * z (i,b) := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro b _
  by_cases hba : t b = t a
  · have hs : s i = t b := he.trans hba.symm
    have hpoint : pointB s t z b i = z (i, b) := by
      simp [pointB, sameSign, hs]
    rw [hpoint]
  · have hne : t a ≠ t b := fun hab => hba hab.symm
    have hzero : direct t h a b = 0 := (direct_blocks h) a b hne
    simp [hzero]

/-- At an unequal-sign site the substituted value uses the A matrix. -/
theorem unequal_column {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (h : blocks t) (i : Fin N) (a : Fin n) (he : s i ≠ t a) :
  (pointA s t z * direct t h) i a = ∑ b, direct t h b a * z (i,b) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hba : t b = t a
  · have hne : s i ≠ t b := fun hsi => he (hsi.trans hba)
    have hA : pointA s t z i b = z (i, b) := by
      show ((if sameSign s t (i, b) then 0 else LinearMap.proj (i, b)) : (Sites N n → ℂ) →ₗ[ℂ] ℂ) z = z (i, b)
      simp [sameSign, hne]
    rw [hA]
    exact mul_comm _ _
  · have h0 : direct t h b a = 0 := direct_blocks h b a hba
    rw [h0]
    simp

end BMSZ.AC.TypeA.HomNull
