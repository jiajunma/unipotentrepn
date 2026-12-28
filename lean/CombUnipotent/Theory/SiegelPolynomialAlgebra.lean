import CombUnipotent.Theory.SiegelBasisRows
import CombUnipotent.Theory.GoodIntegralOscillatorTubeRecover

/-! # The matrix-entry algebra on a defining compact group -/

noncomputable section

namespace BMSZ.Theory.SiegelPolynomial
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open GoodIntegral.OscillatorChoice.Rallis.Tube

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

inductive Expression {m : ℕ} {b : Bool} {Q : Form (Fin m) b} : (H Q → ℂ) → Prop
  | const (c : ℂ) : Expression (fun _ ↦ c)
  | entry (i j : Fin m) : Expression (fun Y ↦ Y.val i j)
  | add {f g : H Q → ℂ} : Expression f → Expression g → Expression (fun Y ↦ f Y + g Y)
  | mul {f g : H Q → ℂ} : Expression f → Expression g → Expression (fun Y ↦ f Y * g Y)

def algebra (Q : Form (Fin m) b) : Subalgebra ℂ (H Q → ℂ) where
  carrier := {f | Expression f}
  algebraMap_mem' c := Expression.const c
  add_mem' := Expression.add
  mul_mem' := Expression.mul
  zero_mem' := Expression.const _
  one_mem' := Expression.const _

namespace Expression

theorem sum {ι : Type} (s : Finset ι) (f : ι → H Q → ℂ) (h : ∀ i, Expression (f i)) :
    Expression (fun Y ↦ ∑ i ∈ s, f i Y) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod {ι : Type} (s : Finset ι) (f : ι → H Q → ℂ) (h : ∀ i, Expression (f i)) :
    Expression (fun Y ↦ ∏ i ∈ s, f i Y) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem sub (hf : Expression f) (hg : Expression g) :
    Expression (fun Y ↦ f Y - g Y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem translate (hf : Expression f) (k : H Q) : Expression (fun Y ↦ f (Y*k)) := by
  induction hf with
  | const c => exact const c
  | entry i j =>
    simp only [SiegelProper.mul_val,Matrix.mul_apply]
    exact sum _ _ fun r ↦ (entry i r).mul (const (k.val r j))
  | add _ _ hu hv => exact hu.add hv
  | mul _ _ hu hv => exact hu.mul hv

end Expression

end BMSZ.Theory.SiegelPolynomial
