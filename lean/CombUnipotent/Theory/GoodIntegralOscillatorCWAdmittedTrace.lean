import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedTests

/-! # Evaluation, finite-rank traces and additivity for the common tests -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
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
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

def trace (a : Admitted R A) : tests R →ₗ[ℂ] ℂ where
  toFun φ := FiniteTrace.tr (evaluation a φ).op.toLinearMap
  map_add' φ ψ := by
    let T := evaluation a φ
    let U := evaluation a ψ
    have := T.finite
    have := U.finite
    rw [Operator.unique (evaluation a (φ+ψ)) (T.add U) a.1]
    exact FiniteTrace.add T.op.toLinearMap U.op.toLinearMap
  map_smul' z φ := by
    let T := evaluation a φ
    have := T.finite
    rw [Operator.unique (evaluation a (z • φ)) (Operator.scale z T) a.1]
    exact FiniteTrace.smul z T.op.toLinearMap

def characters (R : ClassicalGroup) : CharacterSpace R.G where
  test := tests R
  cw := {A | Admitted R A}
  trace A := if h : Admitted R A then trace h else 0

theorem trace_of (a : Admitted R A) : (characters R).trace A = trace a :=
  dite_eq_left a

theorem trace_match (a : Admitted R A) (b : Admitted R B)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)
    (hi : Function.Injective f) (hd : DenseRange f) :
    (characters R).trace A = (characters R).trace B := by
  rw [trace_of a,trace_of b]
  apply LinearMap.ext
  intro φ
  let T := evaluation a φ
  let U := evaluation b φ
  have := T.finite
  exact FiniteTrace.dense T.op U.op f hi hd (T.intertwines U b.1 f e)

theorem trace_zero (a : Admitted R A) (h : Subsingleton A.V) : trace a = 0 := by
  apply LinearMap.ext
  intro φ
  let t := (evaluation a φ).op.toLinearMap
  have : FiniteDimensional ℂ t.range := (evaluation a φ).finite
  have he : (0 : ℂ) • t = t := Subsingleton.elim _ _
  have u := FiniteTrace.smul 0 t
  rw [he,zero_mul] at u
  exact u

theorem trace_short {C : Theory.Action R.G} (a : Admitted R A) (b : Admitted R B)
    (c : Admitted R C) (s : UnitaryLift.ShortExact A B C) :
    trace b = trace a + trace c := by
  apply LinearMap.ext
  intro φ
  let U := evaluation a φ
  let V := evaluation b φ
  let W := evaluation c φ
  have := V.finite
  exact FiniteTrace.exact_trace s U.op.toLinearMap V.op.toLinearMap W.op.toLinearMap
    (U.intertwines V b.1 s.i s.inc) (V.intertwines W c.1 s.q s.proj)

theorem automatic_additive (R : ClassicalGroup) : (characters R).Additive := by
  constructor
  · intro A a h
    rw [trace_of a]
    exact trace_zero a h
  intro A a B b C c s
  rw [trace_of a,trace_of b,trace_of c]
  exact trace_short a b c s

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
