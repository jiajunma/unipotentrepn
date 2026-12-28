import CombUnipotent.Theory.GoodIntegralIsometryIntegral

/-! # One normalization identifies the integrals on completed tensors and all translates -/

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
  {b : Witness X} {v : Witness t.rep} {P : Program S A}

structure Aligned (t q : Theta S X n) (b : Witness X)
    (v : Witness t.rep) (P : Program S A) where
  z : q.Ambient P (Bar.witness b)
  w : Witness q.rep
  F : Isometric t q v w
  after_eq : t.after.val = q.after.val
  original : ∀ I : t.Integral b, t.Identifies I ∧ Descends I v
  selected : ∀ J : q.Integral b, q.Identifies J ∧ Agrees J z.matrix ∧ Descends J w
  conjugate : Descends z.matrix w

namespace Aligned

variable (a : Aligned t q b v P)

theorem completed (I : t.Integral b) (x y : CompletedTensor X.E (Model t.l)) :
    a.z.matrix.matrix.form (onTensor t q a.F.i y)
      (conjMap (Bar.witness b).conjugation conjugation (onTensor t q a.F.i x)) =
        I.matrix.form y (conjMap b.conjugation conjugation x) :=
  a.F.completed (a.original I).2 a.conjugate x y

theorem integral_matches (I : t.Integral b) (J : q.Integral b) :
    IntegralMatches a.F.i I J :=
  a.F.integral_matches (a.original I).1 (a.selected J).1

include a in
theorem translated (I : t.Integral b) (h : S.G) (x : X.E) (y : Model t.l)
    (u : X.E) (z : Model t.l) :
    Integrable (integrand t b h x y u z) A.dg ∧
    Integrable (integrand q (Bar.witness b) h x (a.F.i y) u (a.F.i z)) A.dg ∧
    (∫ g, integrand q (Bar.witness b) h x (a.F.i y) u (a.F.i z) g ∂A.dg) =
      ∫ g, integrand t b h x y u z g ∂A.dg :=
  a.F.absolute_integral (a.original I).2 a.conjugate a.after_eq h x y u z

end Aligned

end BMSZ.Theory.GoodIntegral
