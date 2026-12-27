import CombUnipotent.Analysis.IntegralTenSelected

/-! # Using principal series data and geometric upper bounds along the induction -/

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
namespace Theta
variable (T : Theta S X x)

open ClassicalGroup

variable (P : Program S A)

/-- A family realizing the chosen summand, with full-lift bounds and
the Siegel principal series data. No cycle of an integral lift is specified. -/
def RealForms : Prop :=
  (∃ b : Witness X, T.Source P b) →
  ∃ (b : Witness X) (U R : ClassicalGroup)
    (F : Family A.toClassicalGroup U R S.sig.kind P.orbit A.signs),
      T.Source P b ∧ T.Selected P F ∧ F.UpperBounds X.π b.pair A.order A.cycle ∧
      F.PrincipalData X.π b.pair A.cycle

theorem comparison (h : T.RealForms P) : T.ComparisonData P := by
  intro hr
  obtain ⟨b,U,R,F,hb,he,hg,hp⟩ := h hr
  exact ⟨b,T.selected_ambient P F he hb hg hp⟩

theorem of_real_forms (d : T.Theory) (c : T.Twists P)
    (h : T.RealForms P) (hp : Predecessor A) (r : Result X) (hu : UniqueMetric X) :
    Result T.rep ∧ ∀ (b : Witness X) (I : T.Integral b), T.Identifies I :=
  T.comparison_step P d c (T.comparison P h) hp r hu

variable {xs : DualPart} {p : Paint (x :: xs)} (s : p.Realizes S)
  (a : p.tail.Realizes A)

theorem row (hc : T.Characters p)
    (hs : S.sig.dim ≤ 1 → A.linear ∧ S.linear ∧ Nonempty (Origin S))
    (hl : ∀ hn : 2 ≤ S.sig.dim, CharacterLaw A ∧ CharacterLaw S ∧ Nonempty T.Theory ∧
      T.RealForms (p.program s a hn)) :
    T.RowData s a := by
  refine ⟨hc,hs,fun hn ↦ ?_⟩
  obtain ⟨ha,hc,hd,hf⟩ := hl hn
  exact ⟨ha,hc,hd,T.comparison _ hf⟩

theorem extend_series (hc : T.Characters p)
    (hs : S.sig.dim ≤ 1 → A.linear ∧ S.linear ∧ Nonempty (Origin S))
    (hl : ∀ hn : 2 ≤ S.sig.dim, CharacterLaw A ∧ CharacterLaw S ∧ Nonempty T.Theory ∧
      T.RealForms (p.program s a hn))
    (previous : Series p.tail X) :
    Series p T.rep ∧ ∀ b : Witness X,
      Nonempty (T.Integral b) ∧ ∀ I : T.Integral b, T.Identifies I := by
  have hr := T.row s a hc hs hl
  exact ⟨Series.next s a T hr previous,Series.full_integral T hr previous⟩

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
