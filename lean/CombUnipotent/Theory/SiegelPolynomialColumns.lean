import CombUnipotent.Theory.SiegelPolynomialRecover

/-! # Polynomiality of the one-sided minor spaces -/

noncomputable section

namespace BMSZ.Theory.SiegelPolynomial
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open GoodIntegral.OscillatorChoice.Rallis.Tube

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

open SiegelColumns

theorem determinant {k : ℕ} (A : H Q → Mat k)
    (h : ∀ i j, Expression (fun Y ↦ A Y i j)) : Expression (fun Y ↦ (A Y).det) := by
  simp_rw [Matrix.det_apply']
  apply Expression.sum
  intro σ
  exact (Expression.const _).mul (Expression.prod _ _ (fun i ↦ h (σ i) i))

theorem coefficient (x : Fin n → ℕ) (N : ℕ) (r : Rows m) :
    Expression (SiegelColumns.coefficient Q x N r) := by
  unfold SiegelColumns.coefficient SiegelMinor.word SiegelMinor.minor
  apply Expression.prod
  intro j
  apply determinant
  intro i k
  change Expression (fun Y : H Q ↦ if h : k.val < m then Y.val (r j i.val) ⟨k.val,h⟩ else 0)
  by_cases hk : k.val < m
  · simp only [dite_eq_left hk]
    exact Expression.entry _ _
  simp only [dite_eq_right hk]
  exact Expression.const _

theorem column (x : Dominant n) (hf : f ∈ space Q x) : Expression f := by
  have he : space Q x ≤ (algebra Q).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact coefficient _ _ _
  exact he hf

end BMSZ.Theory.SiegelPolynomial
