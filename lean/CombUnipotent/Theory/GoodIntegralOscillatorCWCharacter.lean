import CombUnipotent.Theory.GoodIntegralOscillatorCWConvolution
import CombUnipotent.Theory.DistributionSimple

/-! # The actual distribution trace identifies a simple dense image -/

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

def evaluation (a : Object R A) (φ : tests R) : Operator A φ.val :=
  (φ.prop.2 A a).some

def trace (a : Object R A) : tests R →ₗ[ℂ] ℂ where
  toFun φ := FiniteTrace.tr (evaluation a φ).op.toLinearMap
  map_add' φ ψ := by
    let T := evaluation a φ
    let U := evaluation a ψ
    have := T.finite
    have := U.finite
    rw [Operator.unique (evaluation a (φ+ψ)) (T.add U) a]
    exact FiniteTrace.add T.op.toLinearMap U.op.toLinearMap
  map_smul' z φ := by
    let T := evaluation a φ
    have := T.finite
    rw [Operator.unique (evaluation a (z • φ)) (Operator.scale z T) a]
    exact FiniteTrace.smul z T.op.toLinearMap

def characters (R : ClassicalGroup) : CharacterSpace R.G where
  test := tests R
  cw := {A | Object R A}
  trace A := if h : Object R A then trace h else 0

theorem trace_of (a : Object R A) : (characters R).trace A = trace a :=
  dite_eq_left a

theorem trace_match (a : Object R A) (b : Object R B)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)
    (hi : Function.Injective f) (hd : DenseRange f) :
    (characters R).trace A = (characters R).trace B := by
  rw [trace_of a,trace_of b]
  apply LinearMap.ext
  intro φ
  let T := evaluation a φ
  let U := evaluation b φ
  have := T.finite
  exact FiniteTrace.dense T.op U.op f hi hd (T.intertwines U b f e)

theorem scalar_onto (a : Object R A) (m : LiftMultiplicity R) (sa : A.Simple)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (hi : Function.Injective f)
    (u : Theory.Action.Match A B) : Function.Surjective f := by
  let v := GoodTower.equivalence u
  let t := v.symm.toContinuousLinearMap.comp f
  have ht : A.Intertwines A t := by
    intro g x
    apply v.injective
    change v (v.symm (f (A.act g x))) = v (A.act g (v.symm (f x)))
    rw [v.apply_symm_apply,e]
    exact (GoodTower.intertwines u g _).trans
      (congrArg (B.act g) (v.apply_symm_apply (f x))) |>.symm
  obtain ⟨z,hz⟩ := schur a m sa t ht
  have hn : z ≠ 0 := by
    have := sa.1
    obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
    intro he
    apply hx ((v.symm.injective.comp hi) ?_)
    exact (hz x).trans (by rw [he,zero_smul,Function.comp_apply,map_zero,map_zero])
  intro y
  refine ⟨z⁻¹ • v.symm y,v.symm.injective ?_⟩
  exact (hz _).trans (smul_inv_smul₀ hn _)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
