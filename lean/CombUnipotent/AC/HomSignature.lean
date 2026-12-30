import CombUnipotent.Fock.OppositionPhase
import CombUnipotent.AC.HomContragredient

/-! # The matrix derivative of AH7 on both actual signature groups -/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature BMSZ.UnitaryFock.Opposition
open scoped ComplexConjugate

variable {g : GroupLabel}

theorem sign_square (i : Axis g) : sign i * sign i = 1 := by
  cases i <;> simp [sign]

theorem opposition_entry (x : group g) (i j : Axis g) :
    projection g (involution g x) i j =
      sign i * sign j * projection g x⁻¹ j i := by
  have h := congrArg (fun B : Sq g ↦ B * projection g x⁻¹)
    (metric_eq (form_preserved x))
  rw [mul_assoc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] at h
  have e := congrArg (fun B : Sq g ↦ B j i) h
  rw [metric,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply] at e
  change (projection g x).map (starRingEnd ℂ) i j = _
  rw [mul_assoc,← e,mul_left_comm,sign_square, mul_one]

def signatureLie (B : Sq g) : Sq g :=
  Matrix.of fun i j ↦ -(sign i * sign j * B j i)

theorem opposition_derivative (p : ℝ → group g) (hi : ∀ t, p (-t) = (p t)⁻¹)
    (B : Sq g) (hp : ∀ i j, HasDerivAt (fun t ↦ projection g (p t) i j) (B i j) 0)
    (i j : Axis g) :
    HasDerivAt (fun t ↦ projection g (involution g (p t)) i j) (signatureLie B i j) 0 := by
  have h := (hp j i).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  simp only [Function.comp_def,Pi.neg_apply,neg_one_smul,hi] at h
  simp only [opposition_entry,signatureLie,Matrix.of_apply]
  simpa only [mul_neg] using h.const_mul (sign i * sign j)

end BMSZ.AC.TypeA
