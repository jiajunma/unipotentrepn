import CombUnipotent.Theory.GoodIntegralIsometry

/-! # A scalar change of oscillator map gives the same scalar on the quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

open IntegralChange

variable {S A : Stage} {n : ℕ} {X : Smooth A} {t q : Theta S X n}
  {i : Model t.l ≃L[ℂ] Model q.l}

theorem rescale_intertwines (h : Intertwines t q i) (c : ℂ) (hc : c ≠ 0) :
    Intertwines t q (rescale c hc i) := by
  intro g a y
  rw [rescale_apply,rescale_apply,map_smul,h]

theorem rescale_tensor (c : ℂ) (hc : c ≠ 0) (i : Model t.l ≃L[ℂ] Model q.l)
    (x : CompletedTensor X.E (Model t.l)) :
    onTensor t q (rescale c hc i) x = c • onTensor t q i x := by
  refine CompletedTensor.induct
    (P := fun x ↦ onTensor t q (rescale c hc i) x = c • onTensor t q i x) x ?_ ?_ ?_
  · exact isClosed_eq (onTensor t q _).continuous
      ((continuous_const_smul c).comp (onTensor t q i).continuous)
  · intro a b
    rw [onTensor,onTensor,CompletedTensor.congr_pure,CompletedTensor.congr_pure,rescale_apply]
    exact map_smul (CompletedTensor.pure a) c (i b)
  · intro x y hx hy
    rw [map_add,map_add,smul_add,hx,hy]

end BMSZ.Theory.GoodIntegral
