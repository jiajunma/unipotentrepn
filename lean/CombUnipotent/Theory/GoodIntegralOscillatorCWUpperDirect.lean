import CombUnipotent.Theory.GoodIntegralOscillatorCWUpperProduct

/-! # The direct series on compact-finite vectors and exact individual lengths -/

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

open SiegelLength

theorem finite_onto (hs : P.s ≠ .Cstar) (e : ∀ i, Copy P.factors i)
    (y : SiegelFrobenius.Space P.factors)
    (hy : FiniteOrbit P.R.native.K.subtype (act P.factors) y) :
    ∃! x, SiegelFrobenius.joint P.factors e x = y := by
  have he := dense P hs e
  have hz : y ∈ (SiegelFrobenius.joint P.factors e).range.topologicalClosure :=
    he.symm ▸ Submodule.mem_top
  obtain ⟨x,hx⟩ := finite_lift (upper_module P.family) (series_module P.factors)
    (scalar_sum_rank P) (SiegelFrobenius.joint P.factors e)
    (SiegelFrobenius.compatible P.factors e) y hz hy
  exact ⟨x,hx,fun _ h ↦ joint_injective P e (h.trans hx.symm)⟩

theorem direct (hs : P.s ≠ .Cstar) (e : ∀ i, Copy P.factors i)
    (hc : IsClosed (Set.range (SiegelFrobenius.joint P.factors e))) : P.Rallis := by
  have h : (SiegelFrobenius.joint P.factors e).range = ⊤ := by
    rw [← dense P hs e]
    exact le_antisymm (Submodule.le_topologicalClosure _)
      (Submodule.topologicalClosure_minimal _ le_rfl hc)
  exact .direct hs (SiegelFrobenius.joint P.factors e)
    ⟨joint_injective P e,LinearMap.range_eq_top.mp h⟩ (SiegelFrobenius.compatible P.factors e)

theorem attained (hs : P.s ≠ .Cstar) :
    Chain (act P.factors) ⊥ ⊤ (SiegelCriterion.length P.s P.xs.sum) := by
  let e := fun i ↦ Classical.choice (copy P.factors i (SiegelBoundary.upper P))
  have ht := full_upper P e
  rwa [dense P hs e,SiegelCriterion.count hs] at ht

theorem direct_length (hs : P.s ≠ .Cstar) (l : Characters P.s) (n : ℕ) :
    AtMost (P.factors.series l).τ n ↔ width P.s P.xs.sum (P.factors.ψ l) ≤ n := by
  refine ⟨fun g ↦ ?_,fun h _ c ↦ (bounds_all P l _ c).trans h⟩
  by_cases h : P.s = .B ∨ P.s = .D
  · obtain ⟨i,j,hij,hij'⟩ := SiegelBarrier.sum P h
    have full : Chain (act P.factors) ⊥ ⊤ (P.xs.sum+1) := by
      rcases h with e|e <;> simpa only [e,SiegelCriterion.length] using attained P hs
    obtain ⟨r,t,hr,ht,hle⟩ := coordinates P h i j hij full
    have hi := bounds_all P i _ hr
    have hj := bounds_all P j _ ht
    rcases SiegelBarrier.covers P h i j hij l with rfl|rfl
    · exact le_trans (by omega) (g _ hr)
    exact le_trans (by omega) (g _ ht)
  have he : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar := by
    cases e : P.s <;> simp_all
  have hb := SiegelLength.one P.factors l h g _ (attained P hs)
  rcases he with z|z|z <;> simpa only [z,SiegelLength.width,SiegelCriterion.length] using hb

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
