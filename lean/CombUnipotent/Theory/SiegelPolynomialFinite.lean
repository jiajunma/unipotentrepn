import CombUnipotent.Theory.SiegelPolynomialAlgebra

/-! # Finite translates and conjugates of matrix entries -/

noncomputable section

namespace BMSZ.Theory.SiegelPolynomial
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open GoodIntegral.OscillatorChoice.Rallis.Tube

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

theorem entry (i j : Fin m) : FiniteFunction (fun Y : H Q ↦ Y.val i j) := by
  let l : (Fin m → ℂ) →ₗ[ℂ] (H Q → ℂ) :=
    { toFun := fun v Y ↦ (Y.val *ᵥ v) i
      map_add' := fun v w ↦ by ext Y; rw [Matrix.mulVec_add,Pi.add_apply]; rfl
      map_smul' := fun c v ↦ by ext Y; rw [Matrix.mulVec_smul,Pi.smul_apply]; rfl }
  have ht : Continuous (fun Y : H Q ↦ Y.val i j) :=
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.continuous.comp continuous_subtypeVal
  refine ⟨ht,LinearMap.range l,inferInstance,fun k ↦ ⟨k.val.col j,?_⟩⟩
  ext Y
  change (Y.val *ᵥ k.val.col j) i = (Y.val * k.val) i j
  rw [Matrix.mul_apply]
  rfl

namespace Expression

theorem finite (h : Expression f) : FiniteFunction f := by
  induction h with
  | const c => exact FiniteFunction.constant c
  | entry i j => exact SiegelPolynomial.entry i j
  | add _ _ hu hv => exact hu.add hv
  | mul _ _ hu hv => exact hu.mul hv

theorem conjugate (h : Expression f) : Expression (fun Y ↦ conj (f Y)) := by
  induction h with
  | const c => exact const _
  | entry i j =>
    have e (Y : H Q) : conj (Y.val i j) = Q.sharp Y.val j i := by rw [Y.prop.1.compatible]; rfl
    simp only [e,Q.value,Matrix.mul_apply,Matrix.transpose_apply]
    exact sum _ _ fun r ↦ (sum _ _ fun t ↦ (const (Q.T j t)).mul (entry r t)).mul (const _)
  | add _ _ hu hv => simp only [map_add]; exact hu.add hv
  | mul _ _ hu hv => simp only [map_mul]; exact hu.mul hv

end Expression

end BMSZ.Theory.SiegelPolynomial
