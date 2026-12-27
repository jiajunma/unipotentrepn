import CombUnipotent.Analysis.IntegralTenRealForms

/-! # The induction step using closed images at the level of compact finite vectors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
theorem Construction.unique (h : Construction X) (r : Result X) : UniqueMetric X := by
  cases h with
  | start B => exact B.line.unique
  | step _ d => exact d.unique r

namespace Theta
variable (T : Theta S X x)

open ClassicalGroup

variable (P : Program S A)

/-- Both ways to control the residual term use the same selected family.
The filtered constructor only needs the closure on compact finite vectors. -/
theorem graded_matching (h : T.RealForms P) (c : T.Twists P)
    (hp : Predecessor A) (r : Result X) (hu : UniqueMetric X) :
    ∀ b : Witness X, ∀ L : T.Integral b, Nonempty (T.Matching b L) := by
  obtain ⟨a⟩ := r.unitary
  obtain ⟨_,⟨m⟩⟩ := T.comparison P h ⟨a,T.source_data P a c hp r⟩
  exact fun _ L ↦ ⟨m.change hu c L⟩

theorem graded_extend (d : T.Theory) (c : T.Twists P)
    (h : T.RealForms P) (previous : Construction X) :
    Construction T.rep ∧ ∀ b : Witness X,
      Nonempty (T.Integral b) ∧ ∀ I : T.Integral b, T.Identifies I := by
  obtain ⟨hp,r⟩ := previous.induction
  have hm := T.graded_matching P h c hp r (previous.unique r)
  refine ⟨Construction.step T d hm previous, fun b ↦ ⟨T.integral_exists b hp,fun I ↦ ?_⟩⟩
  obtain ⟨m⟩ := hm b I
  exact (T.induction_step d hp r m).2

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
