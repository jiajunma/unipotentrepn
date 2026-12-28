import CombUnipotent.Theory.GoodIntegralOscillatorCWUpperTest

/-! # Simultaneous injectivity for the actual upper row -/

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
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Exact
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

variable (e : ∀ i, Copy P.factors i) (i : Cases P.s P.xs)

theorem off_diagonal {j : Cases P.s P.xs} (hij : i ≠ j) (l : Characters P.s)
    (x : P.family.space j) : test P.factors i l ((e j).map x) = 0 := by
  obtain ⟨y,hy,hv⟩ := projected P.factors i (e j) x
  have hz : y = 0 := by
    obtain ⟨z,⟨q,hq⟩,hn,ht⟩ := (e i).occurs
    have he (a : P.R.native.K) : act P.factors a.val ((e j).map y) =
        weight P.family i a • (e j).map y := by
      rw [← (e j).equivariant,hy,map_smul]
    obtain ⟨c,hc⟩ := SiegelTypes.multiple P.factors ht he hn
    change (e i).map q = z at hq
    apply disjoint P e hij.symm (y := c • q)
    rw [map_smul,hq,hc]
  let φ := (ContinuousMap.evalCLM ℂ (M := ℂ) 1).comp ((value P.factors l).comp (e j).map)
  have he := hv φ
  simp only [φ,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,
    (e j).equivariant,translate] at he
  rw [test_apply,← he,hz,map_zero,map_zero]
  rfl

theorem joint_injective :
    Function.Injective (SiegelFrobenius.joint P.factors e) := by
  apply (LinearMap.ker_eq_bot (f := (SiegelFrobenius.joint P.factors e).toLinearMap)).mp
  apply le_bot_iff.mp
  intro x hx
  change SiegelFrobenius.joint P.factors e x = 0 at hx
  change x = 0
  funext r
  apply detected P.factors r e (x r)
  intro g
  have ht := congrArg (fun y ↦ test P.factors r (e r).j (act P.factors g y)) hx
  simp only [SiegelFrobenius.joint_apply,map_sum,map_zero] at ht
  rw [Finset.sum_eq_single r] at ht
  · exact ht
  · intro j _ h
    rw [← (e j).equivariant]
    exact off_diagonal P e r h.symm _ _
  exact fun hr ↦ (hr (Finset.mem_univ r)).elim

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
