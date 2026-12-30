import CombUnipotent.AC.HomSignature

/-! # The enveloping map of the signature involution in matrix coordinates -/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Theory.Paper.JAMS.Family Module
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature

variable {g : GroupLabel} {n : ℕ}

theorem letter_sum (x : Family.linear.Lie n) :
    ι ℂ x = ∑ i, ∑ j, x.val i j • generator i j := by
  have e := congrArg (ι ℂ : Family.linear.Lie n →ₗ⁅ℂ⁆ Family.linear.U n) (lie_expansion x)
  simp only [map_sum,map_smul] at e
  exact e.symm

theorem negative_letter (x : Family.linear.Lie n) :
    negativeTranspose n (ι ℂ x) = ι ℂ (Quadratic.matrixLie n (-x.val.transpose)) := by
  rw [letter_sum,letter_sum]
  simp only [map_sum,map_smul,negative_generator,smul_neg]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (neg_smul (x.val j i) (generator i j)).symm

variable (e : Fin n ≃ Axis g)

def signMatrix : Mat n := Matrix.diagonal (fun i ↦ sign (e i))

theorem signMatrix_square : signMatrix e * signMatrix e = 1 := by
  rw [signMatrix,Matrix.diagonal_mul_diagonal]
  simp only [sign_square,Matrix.diagonal_one]

def signBasis : Family.linear.fullGroup n :=
  ⟨⟨signMatrix e,signMatrix e,signMatrix_square e,signMatrix_square e⟩,linear_full_group _⟩

def sourceChange : Family.linear.U n →ₐ[ℂ] Family.linear.U n :=
  (Family.linear.fullAction n (signBasis e)).toAlgHom.comp (negativeTranspose n)

def sourceLie (x : Family.linear.Lie n) : Family.linear.Lie n :=
  Quadratic.matrixLie n (Matrix.of fun i j ↦ -(sign (e i) * sign (e j) * x.val j i))

theorem sourceLie_twice (x : Family.linear.Lie n) : sourceLie e (sourceLie e x) = x := by
  apply Subtype.ext
  ext i j
  change -(sign (e i) * sign (e j) * -(sign (e j) * sign (e i) * x.val i j)) = _
  rw [mul_neg,neg_neg,← mul_assoc,← mul_assoc,mul_assoc (sign (e i)) (sign (e j)),
    sign_square,mul_one,sign_square,one_mul]

theorem sourceChange_letter (x : Family.linear.Lie n) :
    sourceChange e (ι ℂ x) = ι ℂ (sourceLie e x) := by
  change Family.linear.fullAction n (signBasis e) (negativeTranspose n (ι ℂ x)) = _
  rw [negative_letter,fullAction_gen]
  apply congrArg
  apply Subtype.ext
  change signMatrix e * -x.val.transpose * signMatrix e = _
  ext i j
  rw [signMatrix,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply,Matrix.transpose_apply]
  change _ = -(sign (e i) * sign (e j) * x.val j i)
  ring

/-- Transport the entrywise curve derivative through the chosen basis. -/
theorem sourceChange_derivative (p : ℝ → group g) (hi : ∀ t, p (-t) = (p t)⁻¹)
    (x : Family.linear.Lie n)
    (hp : ∀ i j, HasDerivAt (fun t ↦ projection g (p t) (e i) (e j)) (x.val i j) 0)
    (i j : Fin n) :
    HasDerivAt (fun t ↦ projection g (involution g (p t)) (e i) (e j))
      ((sourceLie e x).val i j) 0 := by
  let B : Sq g := Matrix.of fun u v ↦ x.val (e.symm u) (e.symm v)
  have hb (u v) : HasDerivAt (fun t ↦ projection g (p t) u v) (B u v) 0 := by
    simpa only [Equiv.apply_symm_apply,B,Matrix.of_apply] using hp (e.symm u) (e.symm v)
  have h := opposition_derivative p hi B hb (e i) (e j)
  simp only [signatureLie,Matrix.of_apply,B,Equiv.symm_apply_apply] at h
  exact h

end BMSZ.AC.TypeA
