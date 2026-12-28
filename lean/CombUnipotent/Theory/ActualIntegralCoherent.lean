import CombUnipotent.Theory.ActualIntegralClassification
import CombUnipotent.Theory.GoodSiegelUnitarity

/-! # The conjugate source pairing on completed tensors and quotients -/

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

open Construction Orbit.MYD
open IntegralChange
variable {S A : Stage} {x : ℕ} {X : Smooth A} {t q : Theta S X x}
  {w : Witness X} {v : Witness t.rep} {P : Program S A}

private theorem quotient_eq {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {N M : Submodule ℂ V} (h : N = M) :
    ∃ i : (V ⧸ N) ≃L[ℂ] (V ⧸ M), ∀ z, i (N.mkQ z) = M.mkQ z := by
  subst M
  exact ⟨ContinuousLinearEquiv.refl ℂ _,fun z ↦ rfl⟩

theorem identifies_of_kernel (J : q.Integral w)
    (h : J.matrix.form.ker = differences q.Ω q.input) : q.Identifies J := by
  obtain ⟨i,hi⟩ := quotient_eq h.symm
  refine ⟨i,hi,fun g z ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (differences q.Ω q.input).mkQ_surjective z
  erw [hi x]
  change i (q.after.val g • (differences q.Ω q.input).mkQ
      ((Symplectic.target q.Ω).onTensor X.E g x)) =
    q.after.val g • J.matrix.form.ker.mkQ ((Symplectic.target q.Ω).onTensor X.E g x)
  rw [map_smul,hi]

namespace Aligned

variable (a : Aligned t q w v P)

theorem conjugate_integral (h : Nonempty (q.Integral w)) (J : q.Integral (Bar.witness w)) :
    q.Identifies J ∧ Descends J a.w := by
  obtain ⟨I⟩ := h
  obtain ⟨hi,_,hd⟩ := a.selected I
  exact ⟨identifies_of_kernel J ((agrees I J).radical.symm.trans (kernel hi)),
    (bar_descends I J a.w).mp hd⟩

variable (I : t.Integral w) (J : q.Integral (Bar.witness w))

/-- The same intertwiner works on the quotient representatives and on the
original and conjugate matrix integrals of completed tensors. -/
structure Compares : Prop where
  identifies : q.Identifies J
  descends : Descends J a.w
  quotient : IntegralMatches a.F.i I J
  form : ∀ x y : CompletedTensor X.E (Model t.l),
    J.matrix.form (onTensor t q a.F.i y)
      (conjMap (Bar.witness w).conjugation conjugation (onTensor t q a.F.i x)) =
        I.matrix.form y (conjMap w.conjugation conjugation x)

theorem compares (h : Nonempty (q.Integral w)) : a.Compares I J := by
  obtain ⟨hj,hd⟩ := a.conjugate_integral h J
  exact ⟨hj,hd,a.F.integral_matches (a.original I).1 hj,
    a.F.completed (a.original I).2 hd⟩

end Aligned

end BMSZ.Theory.GoodIntegral
