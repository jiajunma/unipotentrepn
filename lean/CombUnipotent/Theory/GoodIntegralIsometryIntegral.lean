import CombUnipotent.Theory.GoodIntegralIsometryLift

/-! # Haar integral identities for a normalized change of model -/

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

namespace Isometric

variable {v : Witness t.rep} {w : Witness q.rep} (F : Isometric t q v w)
  {b d : Witness X} {I : t.Integral b} {J : q.Integral d}

theorem completed (D : Descends I v) (E : Descends J w)
    (x y : CompletedTensor X.E (Model t.l)) :
    J.matrix.form (onTensor t q F.i y)
      (conjMap d.conjugation conjugation (onTensor t q F.i x)) =
        I.matrix.form y (conjMap b.conjugation conjugation x) := by
  rw [← D,← E,← F.vectors,← F.vectors,F.inner]

theorem absolute_integral (D : Descends I v) (E : Descends J w)
    (ha : t.after.val = q.after.val) (h : S.G) (x : X.E) (y : Model t.l)
    (u : X.E) (z : Model t.l) :
    Integrable (integrand t b h x y u z) A.dg ∧
    Integrable (integrand q d h x (F.i y) u (F.i z)) A.dg ∧
    (∫ g, integrand q d h x (F.i y) u (F.i z) g ∂A.dg) =
      ∫ g, integrand t b h x y u z g ∂A.dg := by
  have eq := F.coefficient_eq h (vector t x y) (vector t u z)
  rw [F.apply_vector,F.apply_vector,D.matrix,E.matrix,ha] at eq
  exact ⟨absolute I _ _ _ _ _,absolute J _ _ _ _ _,
    mul_left_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit h).map q.after.val)) eq⟩

theorem integral_matches (hI : t.Identifies I) (hJ : q.Identifies J) :
    IntegralMatches F.i I J :=
  F.matching.integral hI hJ

end Isometric

end BMSZ.Theory.GoodIntegral
