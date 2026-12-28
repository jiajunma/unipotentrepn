import CombUnipotent.Theory.GoodIntegralOscillatorCWTraceExact

/-! # The actual finite-rank character space is additive -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

theorem trace_zero (a : Object R A) (h : Subsingleton A.V) : trace a = 0 := by
  apply LinearMap.ext
  intro φ
  let t := (evaluation a φ).op.toLinearMap
  have : FiniteDimensional ℂ t.range := (evaluation a φ).finite
  have he : (0 : ℂ) • t = t := Subsingleton.elim _ _
  have u := FiniteTrace.smul 0 t
  rw [he,zero_mul] at u
  exact u

theorem trace_short {C : Theory.Action R.G} (a : Object R A) (b : Object R B)
    (c : Object R C) (s : UnitaryLift.ShortExact A B C) :
    trace b = trace a + trace c := by
  apply LinearMap.ext
  intro φ
  let U := evaluation a φ
  let V := evaluation b φ
  let W := evaluation c φ
  have := V.finite
  exact FiniteTrace.exact_trace s U.op.toLinearMap V.op.toLinearMap W.op.toLinearMap
    (U.intertwines V b s.i s.inc) (V.intertwines W c s.q s.proj)

theorem automatic_additive (R : ClassicalGroup) : (characters R).Additive := by
  constructor
  · intro A a h
    rw [trace_of a]
    exact trace_zero a h
  intro A a B b C c s
  rw [trace_of a,trace_of b,trace_of c]
  exact trace_short a b c s

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
