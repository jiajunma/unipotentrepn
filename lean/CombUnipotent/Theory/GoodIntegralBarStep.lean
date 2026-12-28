import CombUnipotent.Theory.GoodIntegralBarKernel

/-! # The induction step for a prescribed metric without a comparison of arbitrary metrics -/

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

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}
  {b : Witness X} {I : T.Integral b}

variable {P : Program S A}

/-- The exact assignment from a family computation using the conjugate
smooth dual to the current row of the metric recursion. -/
structure Agrees (I : T.Integral b) (J : T.Integral (Bar.witness b)) : Prop where
  pointwise : ∀ g, J.matrix.integrand g =
    (I.matrix.integrand g).compl₂ (barMap b T.l).toLinearMap
  integrated : ∀ x y, J.matrix.form x y = I.matrix.form x (barMap b T.l y)
  same : realize I.matrix.form (conjMap b.conjugation conjugation) =
    realize J.matrix.form (conjMap (Bar.witness b).conjugation conjugation)
  radical : I.matrix.form.ker = J.matrix.form.ker
  growth : GoodAbsolute.Moments S A n 0 I.matrix.integrand
  growthDual : GoodAbsolute.Moments S A n 0 J.matrix.integrand

theorem agrees (I : T.Integral b) (J : T.Integral (Bar.witness b)) : Agrees I J :=
  ⟨bar_integrand I J,bar_form I J,bar_hermitian I J,bar_kernel I J,
    GoodAbsolute.selected T _ I,GoodAbsolute.selected T _ J⟩

theorem bar_step (D : T.Theory) (c : T.Twists P) (hp : Predecessor A)
    (r : Result X) (a : T.Ambient P (Bar.witness b)) :
    Result T.rep ∧ Nonempty (T.Integral b) ∧
      ∃ w : Witness T.rep, ∀ I : T.Integral b,
        T.Identifies I ∧ Agrees I a.matrix ∧ Descends I w ∧ Descends a.matrix w := by
  obtain ⟨I⟩ := T.integral_exists b hp
  have h (L : T.Integral b) := T.induction_step D hp r (bar_matching L c a)
  obtain ⟨w,hw⟩ := descends hp (h I).2
  exact ⟨(h I).1,⟨I⟩,w,fun L ↦ ⟨(h L).2,agrees _ _,hw.change L,
    (bar_descends I a.matrix w).mp hw⟩⟩

end BMSZ.Theory.GoodIntegral
