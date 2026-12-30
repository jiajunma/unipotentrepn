import CombUnipotent.AC.HomPoints
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomAxes
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Analysis.IntegralFockRotate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Image idempotence and the signature metric -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000

/-- The image projector fixes its own image. -/
theorem range_idempotent {n N : ℕ} {B : Matrix (Fin n) (Fin N) ℂ} {P : Matrix (Fin n) (Fin n) ℂ} (hp : P * B = B)
    (hk : ∀ (m : ℕ) (C : Matrix (Fin m) (Fin n) ℂ), C * B = 0 → C * P = 0) :
  P * P = P := by
  have h := hk n (P - 1) (by rw [Matrix.sub_mul, hp, Matrix.one_mul, sub_self])
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h

/-- A block unitary preserves the signed Hermitian form. -/
theorem block_metric {g : GroupLabel} {M : Sq g} (hb : Respects (positive g) M) (hu : Mᴴ * M = 1) :
  Signature.Unitary g M := by
  apply BMSZ.Theory.Paper.JAMS.Family.unitary_of_metric
  have hc : Opposition.metric g * M = M * Opposition.metric g := by
    ext i j
    unfold Opposition.metric
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : positive g i = positive g j
    · have he : Covariant.sign i = Covariant.sign j := by
        cases i <;> cases j <;> simp [positive, Covariant.sign] at h ⊢
      rw [he, mul_comm]
    · rw [hb i j h, mul_zero, zero_mul]
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

end BMSZ.AC.TypeA.HomNull
