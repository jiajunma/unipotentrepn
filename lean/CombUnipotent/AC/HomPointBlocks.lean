import CombUnipotent.AC.HomPoints
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomAxes
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Analysis.IntegralFockRotate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The projection onto positive axes and the point from the large space -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000

/-- Equal-sign entries intertwine the two positive-axis projectors. -/
theorem point_intertwines {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) :
  (diagonal fun a ↦ if t a then (1 : ℂ) else 0) * pointB s t z =
        pointB s t z * (diagonal fun i ↦ if s i then (1 : ℂ) else 0) := by
  ext a i
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : s i = t a
  · have hD : (if t a then (1 : ℂ) else 0) = (if s i then (1 : ℂ) else 0) := by
      rw [h]
    rw [hD]
    exact mul_comm _ _
  · have hB : pointB s t z a i = 0 := by
      change (if sameSign s t (i, a) then LinearMap.proj (i, a) else 0) z = 0
      simp [sameSign, h]
    rw [hB]
    simp

/-- Commuting with the positive-axis projector forces both off-diagonal blocks to vanish. -/
theorem commutes_blocks {n : ℕ} (t : Fin n → Bool) {P : Matrix (Fin n) (Fin n) ℂ} (h : (diagonal fun a ↦ if t a then (1 : ℂ) else 0) * P = P * (diagonal fun a ↦ if t a then (1 : ℂ) else 0)) :
  Respects t P := by
  intro i j hij
  have h' : (if t i then (1 : ℂ) else 0) * P i j =
      P i j * (if t j then (1 : ℂ) else 0) := by
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
  cases hi : t i with
  | false =>
    cases hj : t j with
    | false => simp_all
    | true => simpa [hi, hj] using h'.symm
  | true =>
    cases hj : t j with
    | false => simpa [hi, hj] using h'
    | true => simp_all

end BMSZ.AC.TypeA.HomNull
